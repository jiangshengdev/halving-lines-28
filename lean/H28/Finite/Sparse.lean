module

public import H28.Finite.Weight

@[expose] public section

/-!
Inductive invariant for every prefix. Either its score plus the checked
suffix potential falls short of the threshold, or every occupied cell
of the prefix is represented in the sparse table. Neither optimality nor
exhaustiveness of an external dynamic program is used.
-/
set_option autoImplicit false
namespace H28.Finite.Profile
open Rank

structure Row where
  r : Nat
  seen : Bool
  w : Nat
  tags : List Nat

/-- An untrusted binary index. Successful lookups return actual rows.
Ordering and uniqueness are unnecessary for soundness. -/
inductive Index where
  | nil
  | node (e : Row) (left right : Index)

def Index.list : Index → List Row
  | .nil => []
  | .node e l r => e :: (l.list ++ r.list)

def rowKey (r : Nat) (s : Bool) (w : Nat) := r*128 + s.toNat*64 + w

def Index.lookup (key : Nat) (f : Row → Bool) : Index → Bool
  | .nil => false
  | .node e l r =>
    let x := rowKey e.r e.seen e.w
    if key < x then l.lookup key f
    else if x < key then r.lookup key f
    else f e

theorem Index.lookup_mem {key f t} (h : Index.lookup key f t = true) :
    ∃ e ∈ t.list, f e = true := by
  induction t with
  | nil => contradiction
  | node e l r ihl ihr =>
    rw [Index.lookup] at h
    dsimp only at h
    simp only [Index.list,List.mem_cons,List.mem_append]
    split at h
    next =>
      obtain ⟨x,hx,ok⟩ := ihl h
      exact ⟨x,.inr (.inl hx),ok⟩
    next =>
      split at h
      next =>
        obtain ⟨x,hx,ok⟩ := ihr h
        exact ⟨x,.inr (.inr hx),ok⟩
      next => exact ⟨e,.inl rfl,h⟩

structure Page where
  price : Price
  rows : Index

structure Band where
  w : Nat
  tags : List Nat

def Row.matches (e : Row) (r : Nat) (s : Bool) (w : Nat) : Bool :=
  e.r == r && e.seen == s && e.w == w

def Listed (p : Page) (r : Nat) (s : Bool) (w m : Nat) : Prop :=
  ∃ e ∈ p.rows.list, e.r = r ∧ e.seen = s ∧ e.w = w ∧ m ∈ e.tags

def Safe (T : Nat) (p : Page) (r : Nat) (s : Bool) (w m : Nat) : Prop :=
  w + p.price.get s r < T ∨ Listed p r s w m

/-- Linear inclusion check with a shared OR mask. A single greedy scan often
suffices. For a changing bit, split the source according to whether that bit
was already set. Each part can be checked in one pass over the target list.
Soundness only needs the matched subsequence, regardless of list order. -/
def scan (flag : Nat) : List Nat → List Nat → Bool
  | [], _ => true
  | _::_, [] => false
  | x::xs, y::ys =>
    if x ||| flag == y then scan flag xs ys else scan flag (x::xs) ys

theorem scan_mem {flag : Nat} {xs ys : List Nat} (ok : scan flag xs ys = true)
    {m : Nat} (hm : m ∈ xs) : m ||| flag ∈ ys := by
  induction ys generalizing xs with
  | nil =>
    cases xs with
    | nil => contradiction
    | cons => contradiction
  | cons y ys ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      rw [scan] at ok
      split at ok
      next h =>
        rcases List.mem_cons.mp hm with rfl|mem
        · exact List.mem_cons.mpr (.inl (eq_of_beq h))
        · exact List.mem_cons_of_mem _ (ih ok mem)
      next => exact List.mem_cons_of_mem _ (ih ok hm)

def covers (flag : Nat) (xs ys : List Nat) : Bool :=
  scan flag xs ys ||
    (scan flag (xs.filter (fun m => m &&& flag == 0)) ys &&
     scan flag (xs.filter (fun m => m &&& flag != 0)) ys)

theorem covers_mem {flag : Nat} {xs ys : List Nat} (ok : covers flag xs ys = true)
    {m : Nat} (hm : m ∈ xs) : m ||| flag ∈ ys := by
  rcases Bool.or_eq_true_iff.mp ok with h|h
  · exact scan_mem h hm
  obtain ⟨z,nz⟩ := Bool.and_eq_true_iff.mp h
  by_cases k : m &&& flag = 0
  · exact scan_mem z (List.mem_filter.mpr ⟨hm,by simp [k]⟩)
  · exact scan_mem nz (List.mem_filter.mpr ⟨hm,by simp [k]⟩)

def push (T : Nat) (p : Page) (r : Nat) (s : Bool) (w flag : Nat) (tags : List Nat) : Bool :=
  decide (w + p.price.get s r < T) ||
  p.rows.lookup (rowKey r s w) fun e => e.matches r s w && covers flag tags e.tags

def checkRow (k T : Nat) (c : Col) (p q : Page) (e : Row) : Bool :=
  push T q e.r false e.w 0 e.tags &&
  (List.range k).all fun i =>
    let t := k-i
    let h := c.event i
    !c.allows i || !openAt t e.r ||
      push T p (e.r + jump t (gap t e.r)) (seenAfter e.seen h)
        (e.w + gain e.seen h) h.flag e.tags

def sparse (k T : Nat) (c : Col) (p q : Page) : Bool :=
  p.rows.list.all (checkRow k T c p q)

theorem push_sound {T p r s w flag tags m}
    (ok : push T p r s w flag tags = true) (hm : m ∈ tags) :
    Safe T p r s w (m ||| flag) := by
  rcases Bool.or_eq_true_iff.mp ok with lo | here
  · exact .inl (of_decide_eq_true lo)
  obtain ⟨e,he,hit⟩ := Index.lookup_mem here
  obtain ⟨eq,valid⟩ := Bool.and_eq_true_iff.mp hit
  simp only [Row.matches, Bool.and_eq_true, beq_iff_eq] at eq
  exact .inr ⟨e,he,eq.1.1,eq.1.2,eq.2,covers_mem valid hm⟩

inductive Chain (k T : Nat) : List Col → Page → Page → Prop where
  | done (p : Page) : Chain k T [] p p
  | step {cs c p q z}
      (d : dense k c p.price q.price = true)
      (s : sparse k T c p q = true)
      (tail : Chain k T cs q z) : Chain k T (c::cs) p z

private theorem safe_leave {k T c p q r s w m}
    (d : dense k c p.price q.price = true) (sp : sparse k T c p q = true)
    (hr : r < fact k) (h : Safe T p r s w m) : Safe T q r false w m := by
  rcases h with low | ⟨e,he,rfl,rfl,rfl,hm⟩
  · left
    have := dense_leave d hr s
    omega
  · have ok := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp sp e he)).1
    simpa using push_sound ok hm

private theorem safe_take {k T c p q s w m v u i}
    (d : dense k c p.price q.price = true) (sp : sparse k T c p q = true)
    (h : Safe T p (rank v) s w m) (hk : v.length = k)
    (swap : Asc v i u) (legal : c.allows i = true) :
    Safe T p (rank u) (seenAfter s (c.event i))
      (w + gain s (c.event i)) (m ||| (c.event i).flag) := by
  rcases h with low | ⟨e,he,er,rfl,rfl,hm⟩
  · left
    have := dense_take d swap hk legal s
    omega
  · have ok := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp sp e he)).2
    have hi : i < k := hk ▸ swap.range.2
    have go := List.all_eq_true.mp ok i (List.mem_range.mpr hi)
    obtain ⟨ho,_,_,hu⟩ := move swap hk
    simp only [er,legal,ho,Bool.not_true,Bool.false_or] at go
    rw [hu]
    exact push_sound go hm

theorem propagate {k T cs v u hs z} (path : Walk cs v u hs)
    (small : k ≤ 9) (hk : v.length = k) (sched : Scheduled cs)
    {p s w m} (chain : Chain k T cs p z) (init : Safe T p (rank v) s w m)
    (cold : cs = [] → s = false) :
    Safe T z (rank u) false (w + credit cs s hs) (m ||| mask hs) := by
  induction path generalizing p s w m with
  | stop v =>
    cases chain
    rw [cold rfl] at init
    have h : credit [] s [] = 0 := rfl
    simpa [h,mask] using init
  | @skip cs c v u hs next ih =>
    cases chain with
    | @step _ _ _ q _ d sp tail =>
      have hr : rank v < fact k := hk ▸ rank_lt v
      have sc : Scheduled cs := (List.nodup_cons.mp (show (key c :: cs.map key).Nodup from sched)).2
      rw [credit_skip sched s next]
      exact ih hk sc tail (safe_leave d sp hr init) (fun _ => rfl)
  | @take cs c v b u hs i swap legal next ih =>
    have hi := swap.range
    have hb : b.length = k := swap.perm.length_eq.symm.trans hk
    have hs' : Safe T p (rank b) (seenAfter s (c.event i))
        (w + gain s (c.event i)) (m ||| (c.event i).flag) := by
      cases chain with
      | step d sp _ => exact safe_take d sp init hk swap legal
    rw [credit_take _ _ _ _ (show 0 < i ∧ i ≤ 8 by omega),← Nat.add_assoc,mask,
      ← Nat.or_assoc]
    exact ih hb sched chain hs' (by simp)

def startOK (k : Nat) (p : Page) : Bool :=
  p.rows.list.any fun e => e.matches (rank (List.range k)) false 0 && e.tags.contains 0

def finishOK (k : Nat) (p : Page) (bands : List Band) : Bool :=
  p.rows.list.all fun e => e.r != rank (List.range k).reverse || e.seen ||
    bands.any (fun b => b.w == e.w && b.tags == e.tags)

def Included (k a b T : Nat) (bands : List Band) : Prop :=
  ∀ hs, Projection k a b none 0 hs → T ≤ weight hs →
    ∃ u ∈ bands, weight hs = u.w ∧ mask hs ∈ u.tags

theorem include_bands {k a b T p q bands} (small : k ≤ 9)
    (sched : Scheduled (columns k a b none 0))
    (chain : Chain k T (columns k a b none 0) p q)
    (start : startOK k p = true) (finish : finishOK k q bands = true) :
    Included k a b T bands := by
  intro hs path high
  obtain ⟨e,he,ok⟩ := List.any_eq_true.mp start
  simp only [Row.matches,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem] at ok
  have init : Safe T p (rank (List.range k)) false 0 0 :=
    .inr ⟨e,he,ok.1.1.1,ok.1.1.2,ok.1.2,ok.2⟩
  have valid := propagate path small List.length_range sched chain init (fun _ => rfl)
  rw [credit_cold,Nat.zero_add,Nat.zero_or] at valid
  rcases valid with low | ⟨f,hf,hr,hc,hw,hm⟩
  · omega
  have out := List.all_eq_true.mp finish f hf
  simp only [hr,hc,bne_self_eq_false,Bool.false_or] at out
  obtain ⟨b,hb,eq⟩ := List.any_eq_true.mp out
  simp only [Bool.and_eq_true,beq_iff_eq] at eq
  exact ⟨b,hb,hw.symm.trans eq.1.symm,eq.2.symm ▸ hm⟩

end H28.Finite.Profile
