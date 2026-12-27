module

public import H28.Trace
public import H28.Offsets
public import H28.Translate
public import H28.Cells

@[expose] public section

/-!
Keep true local gates, clamping the physical offset below by the permanent
population and above by 14. In the middle leg the group itself is permanent,
so its internal swaps can all go in a single unscored column at offset 14.
-/

namespace H28
open Finite Transfer
noncomputable section
open scoped Classical
variable {α : Type} {s : Finset α} {A B C D : Leg s} {U : Finset α}
variable {t u g : Nat} {x y v z : α} {h j : Hit}

def independent (h j : Hit) := key j < key h → h.i+1 < j.i ∨ j.i+1 < h.i

namespace Leg
variable (D : Leg s)

def clip (U : Finset α) (t : Nat) (y : α) :=
  max D.team.card (min 14 (D.offset U t y))

def emit (U : Finset α) (side : Bool) (t : Nat) (y : α) : Hit :=
  ⟨side,D.clip U t y + D.prior U t y,D.prior U t y⟩

def silent (U : Finset α) (t : Nat) (y : α) : Hit :=
  ⟨false,14 + D.prior U t y,D.prior U t y⟩

theorem first_key : key (D.emit U false t y) = D.clip U t y := by
  simp [key,emit]

theorem last_key : key (D.emit U true t y) = 29-D.clip U t y := by
  simp [key,emit]

theorem silent_key : key (D.silent U t y) = 14 := by simp [key,silent]

theorem silent_zero (U : Finset α) : span 0 D.len (D.tally U (D.silent U)) = 0 := by
  apply span.zero (Nat.zero_le _)
  intro t _ _
  apply hit_no
  rintro ⟨x,y,_,_,_,eq⟩
  change 14 + D.prior U t y = 13 at eq
  omega

theorem first_order (sub : U ⊆ s) (o : Outward D U)
    (e : D.step t x y) (hx : x ∈ U) (hy : y ∈ U)
    (f : D.step u v z) (hv : v ∈ U) (hz : z ∈ U) (tu : t < u) :
    independent (D.emit U false t y) (D.emit U false u z) := by
  intro inv
  rw [D.first_key,D.first_key] at inv
  unfold clip at inv
  exact D.offset_separated o sub e hx hy f hv hz tu (by omega)

theorem last_order (sub : U ⊆ s) (o : Outward D.rev U)
    (e : D.step t x y) (hx : x ∈ U) (hy : y ∈ U)
    (f : D.step u v z) (hv : v ∈ U) (hz : z ∈ U) (tu : t < u) :
    independent (D.emit U true t y) (D.emit U true u z) := by
  intro inv
  rw [D.last_key,D.last_key] at inv
  unfold clip at inv
  have ut := f.1
  have flip := D.rev.offset_separated o sub (D.back_step f) hz hv (D.back_step e) hy hx
    (by omega) (by rw [(D.rev_offset e hx hy).1,(D.rev_offset f hv hz).1];omega)
  rw [(D.rev_offset e hx hy).2,(D.rev_offset f hv hz).2] at flip
  exact flip.symm

theorem silent_order : independent (D.silent U t y) (D.silent U u z) := by
  intro inv
  rw [D.silent_key,D.silent_key] at inv
  omega

theorem rev_emit (e : D.step t x y) (hx : x ∈ U) (hy : y ∈ U) (side : Bool) :
    D.rev.emit U side (D.len-1-t) x = D.emit U side t y := by
  obtain ⟨ofst,p⟩ := D.rev_offset e hx hy
  unfold emit clip
  rw [ofst,p,D.rev_team]

end Leg

namespace Packed
variable (P : Packed A B C)
include P

theorem last_agree (e : C.step t x y) (hx : x ∈ B.team) (hy : y ∈ B.team)
    (lo : 12 ≤ g) (hi : g ≤ 14) :
    C.rank t y = g ↔ (C.emit B.team true t y).g = g := by
  have m := P.rot.rot.dual.offset_range (C.back_step e) hy hx g lo hi
  change C.rev.rank (C.len-1-t) x = g ↔ (C.rev.emit B.team true (C.len-1-t) x).g = g at m
  rwa [C.same_gate e,C.rev_emit e hx hy] at m

theorem f_tally : span 0 A.len (A.tally B.team (A.emit B.team false)) = A.inside B.team 13 :=
  A.tally_eq _ _ (fun e hx hy => (P.offset_range e hx hy 13 (by decide) (by decide)).symm)

theorem r_tally : span 0 C.len (C.tally B.team (C.emit B.team true)) = C.inside B.team 13 :=
  C.tally_eq _ _ (fun e hx hy => (P.last_agree e hx hy (by decide) (by decide)).symm)

theorem origin_left (src : A.produced B.team (A.emit B.team false) h) :
    (Legal A.team.card C.team.card h ∧ key h ≤ 14) ∧ h.second = false ∧
      (band h.g → A.cell B.team h.g h.i) := by
  obtain ⟨t,x,y,e,hx,hy,rfl⟩ := src
  have cap := P.cap
  refine ⟨⟨?_,?_⟩,rfl,?_⟩
  · simp only [Legal,Leg.emit,Leg.clip,Bool.false_eq_true,if_false]
    omega
  · rw [A.first_key]
    unfold Leg.clip
    omega
  · intro b
    exact ⟨t,x,y,e,hx,hy,(P.offset_range e hx hy _ b.1 b.2).mpr rfl,rfl⟩

theorem origin_right (src : C.produced B.team (C.emit B.team true) h) :
    (Legal A.team.card C.team.card h ∧ 14 < key h) ∧ h.second = true ∧
      (band h.g → C.cell B.team h.g h.i) := by
  obtain ⟨t,x,y,e,hx,hy,rfl⟩ := src
  have cap := P.rot.rot.cap
  refine ⟨⟨?_,?_⟩,rfl,?_⟩
  · simp only [Legal,Leg.emit,Leg.clip,if_true]
    omega
  · rw [C.last_key]
    unfold Leg.clip
    omega
  · intro b
    exact ⟨t,x,y,e,hx,hy,(P.last_agree e hx hy b.1 b.2).mpr rfl,rfl⟩

theorem origin_mid (src : B.mirror.produced B.team (B.mirror.silent B.team) h) :
    (Legal A.team.card C.team.card h ∧ key h = 14) ∧ ¬band h.g := by
  obtain ⟨t,x,y,e,hx,hy,rfl⟩ := src
  have cap := P.cap
  have lt := B.mirror.prior_lt hx e.2.1
  refine ⟨⟨?_,B.mirror.silent_key⟩,?_⟩
  · simp only [Legal,Leg.silent,Bool.false_eq_true,if_false]
    omega
  · simp only [band,Leg.silent]
    omega

end Packed
end
end H28
