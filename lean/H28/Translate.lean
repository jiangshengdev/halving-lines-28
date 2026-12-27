module

public import H28.Commute
public import H28.Finite.Model

@[expose] public section

/-! Relate sorted local exchanges to the finite two-sided projection.
Empty columns above shift 14 may be skipped between the two active sides. -/
namespace H28.Transfer
open H28.Finite

def key (h : Hit) := if h.second then 29 - (h.g-h.i) else h.g-h.i

def Legal (a b : Nat) (h : Hit) :=
  h.i ≤ h.g ∧ (if h.second then b else a) ≤ h.g-h.i ∧ h.g-h.i ≤ 14

/-- The actual column order includes all shifts through 25-k. -/
def columnKey (c : Col) := if c.second then 51-c.shift else c.shift

def cell (k : Nat) (h : Hit) : Col := ⟨h.second, h.g-h.i, k, 0⟩

variable {k a b i : Nat} {x y : Hit} {p q : Nat → Nat}
  {hs : List Hit} {cs : List Col}

private theorem side_spec (s : Bool) (c : Col) :
    c ∈ side k a k 0 s ↔ c.second = s ∧ a ≤ c.shift ∧ c.shift + k < 26 ∧
      c.cap = k ∧ c.low = 0 := by
  simp only [side, List.mem_map, List.mem_range, ite_self]
  constructor
  · rintro ⟨e,he,rfl⟩
    exact ⟨rfl,by simp,by simp only; omega,rfl,rfl⟩
  · cases c with
    | mk snd shift cap low =>
      simp only
      rintro ⟨rfl,lo,hi,rfl,rfl⟩
      exact ⟨shift-a,by omega,by rw [Nat.add_sub_of_le lo]⟩

private theorem columns_spec (c : Col) :
    c ∈ columns k a b none 0 ↔ (if c.second then b else a) ≤ c.shift ∧
      c.shift + k < 26 ∧ c.cap = k ∧ c.low = 0 := by
  change c ∈ side k a k 0 false ++ (side k b k 0 true).reverse ↔ _
  rw [List.mem_append, List.mem_reverse, side_spec, side_spec]
  cases h : c.second <;> simp

/-- The whole column list, including skipped columns, has strictly increasing keys. -/
theorem columns_strict (k a b : Nat) :
    (columns k a b none 0).Pairwise (fun c d => columnKey c < columnKey d) := by
  change (side k a k 0 false ++ (side k b k 0 true).reverse).Pairwise _
  refine List.pairwise_append.mpr ⟨?_, List.pairwise_reverse.mpr ?_, ?_⟩
  · unfold side
    apply List.pairwise_map.mpr
    exact List.pairwise_lt_range.imp (fun h => Nat.add_lt_add_left h a)
  · unfold side
    apply List.pairwise_map.mpr
    refine List.pairwise_lt_range.imp_of_mem ?_
    intro i j hi hj lt
    rw [List.mem_range] at hj
    change 51-(b+j) < 51-(b+i)
    omega
  · intro c hc d hd
    obtain ⟨first,_,bound,_,_⟩ := (side_spec _ _).mp hc
    obtain ⟨second,_,bound',_,_⟩ := (side_spec _ _).mp (List.mem_reverse.mp hd)
    simp only [columnKey, first, second, Bool.false_eq_true, if_false, if_true]
    omega

/-- Every legal event comes from exactly its specified column. -/
theorem origin (hk : k ≤ 11) (h : Legal a b x) :
    cell k x ∈ columns k a b none 0 ∧ (cell k x).event x.i = x ∧
      ∀ c ∈ columns k a b none 0, c.event x.i = x → c = cell k x := by
  refine ⟨(columns_spec _).mpr ⟨h.2.1,?_,rfl,rfl⟩, ?_, ?_⟩
  · change x.g-x.i + k < 26
    have := h.2.2
    omega
  · simp only [cell, Col.event, Nat.sub_add_cancel h.1]
  · intro c hc eq
    obtain ⟨_,_,cap,low⟩ := (columns_spec _).mp hc
    have side_eq := congrArg Hit.second eq
    have gate_eq := congrArg Hit.g eq
    change c.second = x.second at side_eq
    change c.shift + x.i = x.g at gate_eq
    have shift_eq : c.shift = x.g - x.i := by omega
    unfold cell
    rw [← side_eq, ← shift_eq, ← cap, ← low]

/-- On active columns the shorter key and the full column order agree. -/
theorem key_iff (k : Nat) (hx : Legal a b x) (hy : Legal a b y) :
    key x ≤ key y ↔ columnKey (cell k x) ≤ columnKey (cell k y) := by
  have := hx.2.2
  have := hy.2.2
  cases sx : x.second <;> cases sy : y.second <;>
    simp only [key, columnKey, cell, sx, sy, Bool.false_eq_true, if_false, if_true] <;> omega

private def state (k : Nat) (p : Nat → Nat) := (List.range k).map p

private theorem ascend (lo : 1 ≤ i) (hi : i < k) (rise : p (i-1) < p i) :
    Asc (state k p) i (state k (Commute.swap i p)) := by
  cases i with
  | zero => omega
  | succ n =>
    let r := (List.range (k-(n+2))).map (fun z => n+2+z)
    have split : List.range k = List.range n ++ n :: (n+1) :: r := by
      calc
        _ = List.range (n+2 + (k-(n+2))) := congrArg List.range (by omega)
        _ = _ := by
          rw [List.range_add, List.range_succ, List.range_succ,
            List.append_assoc, List.append_assoc]
          rfl
    have left : (List.range n).map (Commute.swap (n+1) p) = (List.range n).map p := by
      apply List.map_congr_left
      intro z hz
      rw [List.mem_range] at hz
      simp only [Commute.swap, if_neg (show z ≠ n+1-1 by omega),
        if_neg (show z ≠ n+1 by omega)]
    have right : r.map (Commute.swap (n+1) p) = r.map p := by
      apply List.map_congr_left
      intro z hz
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hz
      simp only [Commute.swap, if_neg (show n+2+u ≠ n+1-1 by omega),
        if_neg (show n+2+u ≠ n+1 by omega)]
    have step := Asc.mk ((List.range n).map p) (r.map p) rise
    rw [List.length_map, List.length_range] at step
    simp only [state, split, List.map_append, List.map_cons, left, right]
    simpa [Commute.swap] using step

private theorem skipMany (pre : List Col) {v w : List Nat} (h : Walk cs v w hs) :
    Walk (pre ++ cs) v w hs := by
  induction pre with
  | nil => exact h
  | cons _ _ ih => exact .skip ih

/-- Consume a sorted exchange list. At every step only columns strictly
earlier than the next exchange are skipped. The next exchange itself leaves
its column available, so any number of equal keys is allowed. -/
private theorem lift_walk (path : Commute.Walk k Hit.i p hs q)
    (order : hs.Pairwise (fun x y => columnKey (cell k x) ≤ columnKey (cell k y)))
    (cols : cs.Pairwise (fun c d => columnKey c < columnKey d))
    (cells : ∀ h ∈ hs, cell k h ∈ cs ∧ (cell k h).event h.i = h) :
    Walk cs (state k p) (state k q) hs := by
  induction path generalizing cs with
  | nil => simpa using skipMany cs (Walk.stop _)
  | @cons p q x hs lo hi rise _ ih =>
    obtain ⟨mem,evt⟩ := cells x List.mem_cons_self
    obtain ⟨pre,post,rfl⟩ := List.append_of_mem mem
    obtain ⟨_,tail,lt⟩ := List.pairwise_append.mp cols
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp order
    have later : ∀ h ∈ hs, cell k h ∈ cell k x :: post ∧ (cell k h).event h.i = h := by
      intro h hh
      obtain ⟨in_all,eq⟩ := cells h (List.mem_cons_of_mem _ hh)
      refine ⟨(List.mem_append.mp in_all).resolve_left ?_,eq⟩
      intro early
      exact (Nat.not_lt_of_ge (first h hh)) (lt _ early _ List.mem_cons_self)
    have allowed : (cell k x).allows x.i = true := by
      unfold Col.allows
      apply decide_eq_true
      exact ⟨lo, hi, Nat.lt_of_lt_of_le lo (Nat.le_add_left _ _)⟩
    have take := Walk.take (ascend lo hi rise) allowed (ih rest tail later)
    rw [evt] at take
    exact skipMany pre take

theorem project (hk : k ≤ 11)
    (start : ∀ i, i < k → p i = i) (finish : ∀ i, i < k → q i = k-1-i)
    (path : Commute.Walk k Hit.i p hs q)
    (sort : hs.Pairwise (fun x y => key x ≤ key y))
    (legal : ∀ h ∈ hs, Legal a b h) : Finite.Projection k a b none 0 hs := by
  have order := sort.imp_of_mem (fun {_ _} hx hy =>
    (key_iff k (legal _ hx) (legal _ hy)).mp)
  have walk := lift_walk path order (columns_strict k a b) (fun h hh =>
    ⟨(origin hk (legal h hh)).1, (origin hk (legal h hh)).2.1⟩)
  have left : state k p = List.range k := by
    apply List.ext_getElem (by simp [state])
    intro i _ hi
    simp only [state, List.getElem_map, List.getElem_range]
    exact start i (by simpa using hi)
  have right : state k q = (List.range k).reverse := by
    apply List.ext_getElem (by simp [state])
    intro i _ hi
    simp only [state, List.getElem_reverse, List.getElem_map, List.getElem_range,
      List.length_range]
    exact finish i (by simpa using hi)
  rw [left,right] at walk
  exact walk

end H28.Transfer
