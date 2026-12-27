module

public import H28.Local.Occupy

@[expose] public section

/-! The joint no-spare cover. Each choice can be relaxed at all small
gates without changing a single hit. -/
namespace H28.Local
open List Finite
noncomputable section
open scoped Classical

variable {α : Type} {s U : Finset α} {A B C : Leg s}
  {X : Arc A} {Y : Arc B} {Z : Arc C}
  {a b c k lo : Nat} {cs : List Col} {v w : List Nat} {hs : List Hit} {p : Option Nat}

def openLow (c : Col) : Col := {c with low := 0}

theorem open_walk (path : Finite.Walk cs v w hs) :
    Finite.Walk (cs.map openLow) v w hs := by
  induction path with
  | stop => exact .stop _
  | skip _ ih => exact .skip ih
  | @take cs c v u w hs i asc legal _ ih =>
    have ok : (openLow c).allows i = true := by
      unfold Col.allows at *
      obtain ⟨l,r,h⟩ := of_decide_eq_true legal
      exact decide_eq_true ⟨l,r,lt_of_le_of_lt (Nat.zero_le _) h⟩
    exact .take asc ok ih

theorem open_projection (path : Finite.Projection k a b p lo hs) :
    Finite.Projection k a b p 0 hs := by
  have eq : (columns k a b p lo).map openLow = columns k a b p 0 := by
    simp [columns,side,map_reverse,map_map,Function.comp_def,openLow]
  unfold Finite.Projection
  rw [← eq]
  exact open_walk path

theorem Cycle.choose_track (K : Cycle X Y Z) :
    ∃ hs, Track X Z B.team none 0 hs ∧
      (X.Small B.team ∧ Z.Small B.team → Track X Z B.team none 11 hs) := by
  by_cases small : X.Small B.team ∧ Z.Small B.team
  · obtain ⟨hs,t⟩ := K.restricted small
    exact ⟨hs,⟨open_projection t.path,t.perm,t.stable⟩,fun _ => t⟩
  · obtain ⟨hs,t⟩ := K.unrestricted
    exact ⟨hs,t,fun h => (small h).elim⟩

/-- The same three ordered logs witness every field. In particular the
high-scoring logs cannot be chosen separately for the small-gate and
cell constraints. -/
structure FullCover (a b c : Nat) (p q r : List Hit) : Prop where
  first : Finite.Projection a c b none 0 p
  second : Finite.Projection b a c none 0 q
  third : Finite.Projection c b a none 0 r
  small :
    (Finite.Projection b a c none 11 q ∧ Finite.Projection c b a none 11 r) ∨
    (Finite.Projection c b a none 11 r ∧ Finite.Projection a c b none 11 p) ∨
    (Finite.Projection a c b none 11 p ∧ Finite.Projection b a c none 11 q)
  band : 77 ≤ three p + three q + three r
  middle : mid p + mid q + mid r = 47
  cellA : Avoid a q r
  cellB : Avoid b r p
  cellC : Avoid c p q

theorem Cycle.full_cover (K : Cycle X Y Z) (P : Full A B C) :
    ∃ p q r, FullCover A.team.card B.team.card C.team.card p q r := by
  obtain ⟨p,hp,ep⟩ := K.rot.rot.choose_track
  obtain ⟨q,hq,eq⟩ := K.choose_track
  obtain ⟨r,hr,er⟩ := K.rot.choose_track
  refine ⟨p,q,r,hp.path,hq.path,hr.path,?_,?_,?_,K.avoid P.cover hq hr,
    K.rot.avoid P.rot.cover hr hp,K.rot.rot.avoid P.rot.rot.cover hp hq⟩
  · rcases K.full_small P with ⟨b,c⟩|⟨c,a⟩|⟨a,b⟩
    · exact .inl ⟨(eq b).path,(er c).path⟩
    · exact .inr (.inl ⟨(er c).path,(ep a).path⟩)
    · exact .inr (.inr ⟨(ep a).path,(eq b).path⟩)
  · rw [hp.score,hq.score,hr.score]
    have := P.tri_total
    omega
  · rw [hp.center,hq.center,hr.center]
    have := P.middle_total
    omega

theorem full_projections (P : Full A B C) :
    ∃ p q r, FullCover A.team.card B.team.card C.team.card p q r := by
  obtain ⟨X,Y,Z,K⟩ := realize P.toChain P.size
  exact K.full_cover P

end
end H28.Local
