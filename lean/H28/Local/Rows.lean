module

public import H28.Local.Column

@[expose] public section

/-! Passing from explicit rows to the functional states used by the
stable sort, and back. A projection starts in the order of its first seam. -/
namespace H28.Local
open List Finite
noncomputable section
open scoped Classical

variable {α : Type} {s U : Finset α} {A B C : Leg s}
  {X : Arc A} {Y : Arc B} {Z : Arc C}
  {l r : List α} {x y : α} {e : Move α} {es : List (Move α)}
  {i k : Nat} {v w : List Nat} {j : Bool} {lab : α → Nat}

/-- A zero outside the row is never read by a legal swap. -/
def enc (v : List Nat) (i : Nat) : Nat := v[i]?.getD 0

theorem enc_at (h : i < v.length) : enc v i = v[i] := by
  rw [enc,getElem?_eq_getElem h];rfl

theorem enc_left (v w : List Nat) (x y : Nat) :
    enc (v ++ x :: y :: w) v.length = x := by
  simp only [enc,getElem?_append_right le_rfl,Nat.sub_self];rfl

theorem enc_right (v w : List Nat) (x y : Nat) :
    enc (v ++ x :: y :: w) (v.length+1) = y := by
  rw [enc,getElem?_append_right (by omega),Nat.add_sub_cancel_left];rfl

theorem enc_ext (sz : v.length = w.length) (eq : enc v = enc w) : v = w := by
  apply ext_getElem sz
  intro i hi hj
  rw [← enc_at hi,← enc_at hj,eq]

theorem asc_enc (a : Asc v i w) :
    enc v (i-1) < enc v i ∧ enc w = Commute.swap i (enc v) := by
  cases a with
  | @mk l r x y lt =>
    constructor
    · rw [Nat.add_sub_cancel,enc_left,enc_right]
      exact lt
    · funext j
      simp only [Commute.swap,Nat.add_sub_cancel]
      by_cases h : j = l.length
      · rw [if_pos h,h,enc_left,enc_right]
      rw [if_neg h]
      by_cases g : j = l.length + 1
      · rw [if_pos g,g,enc_right,enc_left]
      rw [if_neg g]
      by_cases u : j < l.length
      · rw [enc,enc,getElem?_append_left u,getElem?_append_left u]
      · have a : l.length ≤ j := by omega
        have b : j - l.length = (j-l.length-2) + 2 := by omega
        rw [enc,enc,getElem?_append_right a,getElem?_append_right a,b]
        rfl

theorem enc_asc (lo : 1 ≤ i) (hi : i < v.length) (rise : enc v (i-1) < enc v i) :
    ∃ w, Asc v i w ∧ enc w = Commute.swap i (enc v) := by
  cases i with
  | zero => omega
  | succ n =>
    have hn : n < v.length := by omega
    rw [Nat.add_sub_cancel,enc_at hn,enc_at hi] at rise
    have a := Asc.mk (v.take n) (v.drop (n+2)) rise
    rw [length_take,min_eq_left hn.le,getElem_cons_drop hi,getElem_cons_drop hn,
      take_append_drop] at a
    exact ⟨_,a,(asc_enc a).2⟩

theorem Pre.filtered (p : Pre l x y) (hx : x ∈ U) (hy : y ∈ U) :
    Pre (restrict U l) x y := by
  have s : restrict U [x,y] <+ restrict U l := Sublist.filter _ p
  rw [restrict_all (by simp [hx,hy])] at s
  exact s

theorem Pre.idx (p : Pre l x y) (nd : l.Nodup) : l.idxOf x < l.idxOf y := by
  have ord : l.Pairwise (fun a b => l.idxOf a < l.idxOf b) := by
    apply pairwise_iff_getElem.mpr
    intro i j hi hj lt
    rwa [Nodup.idxOf_getElem nd,Nodup.idxOf_getElem nd]
  exact pairwise_iff_forall_sublist.mp ord p

theorem idx_start (n : l.Nodup) :
    l.map (fun x => l.idxOf x) = List.range l.length := by
  apply ext_getElem (by simp)
  intro i hi hj
  rw [getElem_map,getElem_range,Nodup.idxOf_getElem n]

theorem Move.exchange (m : e.inner U) (rise : lab e.x < lab e.y) :
    Asc ((restrict U e.src).map lab) (e.index U) ((restrict U e.dst).map lab) := by
  simp only [Move.src,Move.dst,Move.index,restrict_append,restrict_cons,if_pos m.1,if_pos m.2,
    map_append,map_cons]
  simpa only [length_map] using Asc.mk ((restrict U e.l).map lab) ((restrict U e.r).map lab) rise

theorem Move.silent (m : ¬ e.inner U) :
    restrict U e.src = restrict U e.dst := by
  by_cases a : e.x ∈ U
  · have b : e.y ∉ U := fun b => m ⟨a,b⟩
    simp [Move.src,Move.dst,a,b]
  · simp only [Move.src,Move.dst,restrict_append,restrict_cons,if_neg a]

theorem Run.scan (path : Run l es r)
    (sz : (restrict U l).length = k)
    (ord : ∀ e ∈ es, e.inner U → lab e.x < lab e.y) :
    Commute.Walk k Hit.i (enc ((restrict U l).map lab)) (marks U j es)
      (enc ((restrict U r).map lab)) := by
  induction path with
  | nil => exact .nil
  | @cons e tail dest path ih =>
    have next := ih (((e.perm.filter _).length_eq.symm).trans sz)
      (fun d h => ord d (mem_cons_of_mem e h))
    by_cases m : e.inner U
    · rw [marks_keep m]
      have a := Move.exchange m (ord e mem_cons_self m)
      obtain ⟨lo,hi⟩ := a.range
      rw [length_map,sz] at hi
      obtain ⟨lt,eq⟩ := asc_enc a
      rw [eq] at next
      exact .cons lo hi lt next
    · rw [marks_skip m,e.silent m]
      exact next

theorem Arc.group_order (D : Arc A) (f : D.team <+: l) (n : l.Nodup) :
    restrict A.team l = D.team := by
  have d : restrict A.team D.team = D.team := restrict_all fun x h => (D.members x).mp h
  have g : restrict A.team D.team <+ restrict A.team l := Sublist.filter _ f.sublist
  rw [d] at g
  exact (g.eq_of_length (D.team_size.trans (restrict_size n (fun x h =>
    f.subset ((D.members _).mpr h))).symm)).symm

def log (X : Arc A) (Z : Arc C) (U : Finset α) :=
  marks U false X.events ++ marks U true Z.events

namespace Cycle
variable (K : Cycle X Y Z)
include K

theorem through : restrict B.team X.finish = restrict B.team Z.start := by
  have a := Y.group_order Y.front Y.nd
  have b := Y.group_order Y.back Y.nd_end
  rw [← K.ab,restrict_reverse] at a
  rw [← K.bc,restrict_reverse,b,← a,reverse_reverse]

theorem scan :
    Commute.Walk B.team.card Hit.i (enc (List.range B.team.card)) (log X Z B.team)
      (enc (List.range B.team.card).reverse) := by
  let u := restrict B.team X.start
  let lab := fun x => u.idxOf x
  have n : u.Nodup := X.nd.sublist (restrict_sub _ _)
  have k : u.length = B.team.card := K.first_side.group
  have id : u.map lab = List.range B.team.card := (idx_start n).trans (congrArg List.range k)
  have first := X.run.scan (j:=false) (lab:=lab) k (fun e h m =>
    ((K.directed h).1.filtered m.1 m.2).idx n)
  have last := Z.run.scan (j:=true) (lab:=lab)
    (restrict_size Z.nd (fun x h => Z.mem.mpr (B.team_sub h))) (fun e h m => by
      have start : Pre X.start e.x e.y := by
        rw [← K.ca,Pre.reverse]
        exact (K.rot.rot.directed h).2
      exact (start.filtered m.1 m.2).idx n)
  rw [K.through] at first
  have done := first.append last
  have rev : restrict B.team Z.finish = u.reverse := by
    rw [show u = restrict B.team X.start from rfl,← K.ca,restrict_reverse,reverse_reverse]
  rw [rev,map_reverse,id] at done
  exact done

end Cycle
end
end H28.Local
