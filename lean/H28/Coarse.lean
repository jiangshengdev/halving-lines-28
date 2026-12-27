module

public import H28.FreeMixed
public import H28.Lengths

@[expose] public section

/-! The coarse reduction separates the per-group estimates from the cyclic
bookkeeping. Rotation and reversal allow the three lengths to be sorted. -/

namespace H28
open Finset
noncomputable section
open scoped Classical
variable {α : Type} {s : Finset α}

def FreeLimit (A B C : Leg s) (z : α) :=
  A.tri B.team + C.tri B.team + min (A.prior B.team 0 z) (14-A.team.card) +
    min (C.prior B.team C.len z) (14-C.team.card) ≤
    Lengths.cap 1 B.team.card A.team.card C.team.card 0 0 + B.team.card

def FullLimit (A B C : Leg s) :=
  A.tri B.team + C.tri B.team ≤ Lengths.cap 0 B.team.card A.team.card C.team.card
    (A.inside B.team 11) (C.inside B.team 11)

variable {A B C : Leg s}

private theorem sorted_legs (P : Packed A B C) :
    ∃ X Y Z : Leg s, Packed X Y Z ∧ X.team.card ≤ Y.team.card ∧ Y.team.card ≤ Z.team.card := by
  rcases le_total A.team.card B.team.card with ab|ba
  · rcases le_total B.team.card C.team.card with bc|cb
    · exact ⟨_,_,_,P,ab,bc⟩
    rcases le_total A.team.card C.team.card with ac|ca
    · exact ⟨_,_,_,P.dual,ac,cb⟩
    · exact ⟨_,_,_,P.rot.rot,ca,ab⟩
  · rcases le_total A.team.card C.team.card with ac|ca
    · exact ⟨_,_,_,P.rot.dual,ba,ac⟩
    rcases le_total B.team.card C.team.card with bc|cb
    · exact ⟨_,_,_,P.rot,bc,ca⟩
    · exact ⟨_,_,_,P.rot.rot.dual,cb,ba⟩

private theorem free_impossible {z : α} (P : Free A B C z)
    (ab : A.team.card ≤ B.team.card) (bc : B.team.card ≤ C.team.card)
    (b : FreeLimit A B C z) (c : FreeLimit B C A z) (a : FreeLimit C A B z) : False := by
  have size := P.total
  have hi := P.rot.rot.toPacked.cap
  have constant : (2*(13-A.team.card)-1) + (2*(13-B.team.card)-1) +
      (2*(13-C.team.card)-1) = 27 := by omega
  have cap := Lengths.free ab bc hi size
  have many := P.many
  have first := P.mixed
  have second := P.rot.mixed
  have third := P.rot.rot.mixed
  unfold Leg.load at first second third
  unfold FreeLimit at a b c
  omega -splitMinMax -splitNatSub

private theorem full_lengths (P : Full A B C)
    (ab : A.team.card ≤ B.team.card) (bc : B.team.card ≤ C.team.card)
    (b : FullLimit A B C) (c : FullLimit B C A) (a : FullLimit C A B) :
    (A.team.card=7 ∧ B.team.card=9 ∧ C.team.card=9) ∨
    (A.team.card=8 ∧ B.team.card=8 ∧ C.team.card=9) := by
  apply Lengths.full ab bc P.rot.rot.toPacked.cap P.total
    (d:=C.inside A.team 11) (e:=B.inside A.team 11)
    (f:=A.inside B.team 11) (p:=C.inside B.team 11)
    (q:=B.inside C.team 11) (r:=A.inside C.team 11)
  · have := P.small_total
    omega
  · have := P.tri_total
    unfold FullLimit at a b c
    omega -splitMinMax -splitNatSub

theorem coarse (P : Packed A B C)
    (fr : ∀ {D E F : Leg s} {z}, Free D E F z → FreeLimit D E F z)
    (fl : ∀ {D E F : Leg s}, Full D E F → FullLimit D E F) :
    ∃ X Y Z : Leg s, Full X Y Z ∧
      ((X.team.card=7 ∧ Y.team.card=9 ∧ Z.team.card=9) ∨
       (X.team.card=8 ∧ Y.team.card=8 ∧ Z.team.card=9)) := by
  obtain ⟨X,Y,Z,Q,xy,yz⟩ := sorted_legs P
  rcases Q.cases with h|⟨z,h⟩
  · exact ⟨X,Y,Z,h,full_lengths h xy yz (fl h) (fl h.rot) (fl h.rot.rot)⟩
  · exact (free_impossible h xy yz (fr h) (fr h.rot) (fr h.rot.rot)).elim

end
end H28
