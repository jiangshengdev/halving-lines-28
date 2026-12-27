module

public import H28.Local.NormalizedLeg

@[expose] public section

/-! At a seam the two independent 11-slot sorts can exchange their order:
the other sort occupies the last 11 slots. The three middle slots stay
unchanged. The new endpoints share an exact reversed seam and each moved
block has physical gates at least 15. -/
namespace H28.Local
open List
noncomputable section
open scoped Classical

variable {α : Type} {s : Finset α} {A B C : Leg s} {es : List (Move α)}
  {x y : α} {u v p : List α}

def relocate (p : List α) (es : List (Move α)) :=
  (es.map Move.mirror).map (fun e => e.frame p [])

theorem Run.relocate (r : Run u es v) (p : List α) :
    Run (p ++ u.reverse) (relocate p es) (p ++ v.reverse) := by
  simpa [Local.relocate] using r.mirror.frame p []

theorem uses_relocate (x y : α) : uses x y (relocate p es) = uses x y es := by
  rw [relocate,uses_frame,uses_mirror]

theorem relocated {e : Move α} (m : e ∈ relocate p es) :
    p <+: e.l ∧ p.length < e.gate := by
  obtain ⟨d,_,rfl⟩ := mem_map.mp m
  exact ⟨prefix_append _ _,by simp only [Move.gate,Move.frame,length_append]; omega⟩

structure Arc (A : Leg s) where
  start : List α
  finish : List α
  team : List α
  events : List (Move α)
  run : Run start events finish
  source : start ~ row A 0
  members : ∀ x, x ∈ team ↔ x ∈ A.team
  front : team <+: start
  back : team <+: finish
  keep : ∀ e ∈ events, team <+: e.l
  band_eq : ∀ F : α → α → Nat → Prop, (∀ x y g, F x y g → 11 ≤ g ∧ g ≤ 14) →
    tally F events = A.mass F
  small : ∀ e ∈ events, e.gate ≤ 11 →
    (∃ t y, A.step t e.x y ∧ A.rank t y = 11) ∧
    (∃ t x, A.step t x e.y ∧ A.rank t e.y = 11)

structure Cycle (X : Arc A) (Y : Arc B) (Z : Arc C) : Prop where
  chain : Chain A B C
  size : s.card = 25
  ab : X.finish.reverse = Y.start
  bc : Y.finish.reverse = Z.start
  ca : Z.finish.reverse = X.start
  once : ∀ x y, uses x y X.events + uses x y Y.events + uses x y Z.events ≤ 1

namespace Normalized
variable (X : Normalized A) (Y : Normalized B) (Z : Normalized C)

def gap := X.N.b.take 3

theorem gap_len (size : s.card = 25) : X.gap.length = 3 := by simp [gap,X.b_len size]

theorem suture (size : s.card = 25) (h : Seam A B) :
    X.N.q ++ X.gap = Y.N.a.reverse ∧ X.gap ++ Y.N.p.reverse = X.N.b := by
  have eq : X.N.q ++ X.N.b = Y.N.a.reverse ++ Y.N.p.reverse := by
    rw [X.N.dst,← reverse_append,Y.N.src]
    exact (List.reverse_reverse _).symm.trans (congrArg _ (reverse_seam A h))
  have qk := X.N.qk
  have al : Y.N.a.reverse.length = 14 := by rw [length_reverse,Y.a_len size]
  rcases append_eq_append_iff.mp eq with ⟨d,r,l⟩|⟨d,r,l⟩
  · have len : d.length = 3 := by rw [r,length_append] at al;omega
    have gap' : X.gap = d := by
      unfold gap
      rw [l,← len,take_append_length]
    exact ⟨gap' ▸ r.symm,gap' ▸ l.symm⟩
  · rw [r,length_append] at qk
    omega

def joint := X.N.tail ++ X.gap ++ Y.N.lead.reverse

def headBlock := relocate (X.N.lead ++ Z.gap.reverse) Z.N.last
def footBlock := relocate (X.N.tail ++ X.gap) Y.N.init

theorem head_run (size : s.card = 25) (h : Seam C A) :
    Run (Z.joint X).reverse (X.headBlock Z) (X.N.lead ++ X.N.a) := by
  have g := (Z.suture X size h).1
  have eq : Z.gap.reverse ++ Z.N.q.reverse = X.N.a := by
    rw [← reverse_append,g,reverse_reverse]
  have r := Z.N.final.relocate (X.N.lead ++ Z.gap.reverse)
  simpa only [headBlock,joint,reverse_append,reverse_reverse,append_assoc,eq] using r

theorem foot_run (size : s.card = 25) (h : Seam A B) :
    Run (X.N.tail ++ X.N.b) (X.footBlock Y) (X.joint Y) := by
  have eq := (X.suture Y size h).2
  have r := Y.N.first.relocate (X.N.tail ++ X.gap)
  simpa only [footBlock,joint,append_assoc,eq] using r

def stitch := X.headBlock Z ++ X.N.body ++ X.footBlock Y

theorem stitch_uses (x y : α) : uses x y (X.stitch Y Z) =
    uses x y Z.N.last + uses x y X.N.body + uses x y Y.N.init := by
  simp only [stitch,uses_add,headBlock,footBlock,uses_relocate]

theorem classify (size : s.card = 25) {e : Move α} (he : e ∈ X.stitch Y Z) :
    e ∈ X.N.body ∨ X.team <+: e.l ∧ 14 < e.gate := by
  rcases mem_append.mp he with he|he
  · rcases mem_append.mp he with he|he
    · obtain ⟨l,r⟩ := relocated he
      rw [length_append,X.lead_len,length_reverse,Z.gap_len size] at r
      exact .inr ⟨X.N.front.trans ((prefix_append _ _).trans l),r⟩
    · exact .inl he
  · obtain ⟨l,r⟩ := relocated he
    rw [length_append,X.tail_len,X.gap_len size] at r
    exact .inr ⟨X.N.back.trans ((prefix_append _ _).trans l),r⟩

def arc (P : Chain A B C) (n : s.card = 25) : Arc A where
  start := (Z.joint X).reverse
  finish := X.joint Y
  team := X.team
  events := X.stitch Y Z
  run := ((X.head_run Z n P.ca).trans X.N.middle).trans (X.foot_run Y n P.ab)
  source := (X.head_run Z n P.ca).perm.trans
    ((X.N.first.perm.symm.append_right X.N.a).trans (by rw [X.N.src]))
  members _ := X.mem_team
  front := by
    simp only [joint,reverse_append,reverse_reverse]
    exact X.N.front.trans (prefix_append _ _)
  back := X.N.back.trans ((prefix_append _ _).trans (prefix_append _ _))
  keep e he := (X.classify Y Z n he).elim (X.N.keep e) And.left
  band_eq F h := by
    have pre : tally F (X.headBlock Z) = 0 := by
      refine tally_zero.mpr fun e he he' => ?_
      have g := (relocated he).2
      rw [length_append,X.lead_len,length_reverse,Z.gap_len n] at g
      exact (Nat.not_le_of_lt g) (h _ _ _ he').2
    have post : tally F (X.footBlock Y) = 0 := by
      refine tally_zero.mpr fun e he he' => ?_
      have g := (relocated he).2
      rw [length_append,X.tail_len,X.gap_len n] at g
      exact (Nat.not_le_of_lt g) (h _ _ _ he').2
    rw [stitch,tally_add,tally_add,pre,post,Nat.add_zero,Nat.zero_add]
    exact X.body_tally (fun m => (h _ _ _ m).1)
  small e he lo := X.body_small ((X.classify Y Z n he).resolve_right
    (fun h => by omega)) lo

theorem cycle (P : Chain A B C) (n : s.card = 25) :
    Cycle (X.arc Y Z P n) (Y.arc Z X P.rot n) (Z.arc X Y P.rot.rot n) := by
  refine ⟨P,n,rfl,rfl,rfl,?_⟩
  intro x y
  change uses x y (X.stitch Y Z) + uses x y (Y.stitch Z X) + uses x y (Z.stitch X Y) ≤ 1
  rw [stitch_uses,stitch_uses,stitch_uses]
  have := X.pair_cost x y
  have := Y.pair_cost x y
  have := Z.pair_cost x y
  have := P.once x y
  omega

end Normalized

theorem realize (P : Chain A B C) (n : s.card = 25) : ∃ (X : Arc A) (Y : Arc B) (Z : Arc C), Cycle X Y Z := by
  obtain ⟨X⟩ := normalize_leg n A
  obtain ⟨Y⟩ := normalize_leg n B
  obtain ⟨Z⟩ := normalize_leg n C
  exact ⟨_,_,_,X.cycle Y Z P n⟩

end
end H28.Local
