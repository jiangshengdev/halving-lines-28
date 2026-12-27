module

public import H28.Profiles
public import H28.Ordinal
public import H28.Bounds

@[expose] public section

/-!
Exact boundary between the general argument and the remaining finite proof.
The finite proposition talks only about lists of natural labels and swaps.
Neither a real configuration nor a reversal word occurs in its statement.
-/

namespace H28
open Finite

/-- The full finite obligation. No input tables or assumptions on how the paths
are generated are built into this statement. -/
def FiniteExclusion : Prop :=
  ∀ (a b c : Nat) (p q r : List Hit),
    ((a=7 ∧ b=9 ∧ c=9) ∨ (a=8 ∧ b=8 ∧ c=9)) →
    Finite.Projection a c b none 0 p →
    Finite.Projection b a c none 0 q →
    Finite.Projection c b a none 0 r →
    mid p + mid q + mid r = 47 →
    Avoid a q r → Avoid b r p → Avoid c p q → False

theorem reduce_critical {α : Type} {s : Finset α} {w : Sweep s} {W : Window w.L}
    (bad : Critical w W) :
    ∃ (a b c : Nat) (p q r : List Hit),
      ((a=7 ∧ b=9 ∧ c=9) ∨ (a=8 ∧ b=8 ∧ c=9)) ∧
      Finite.Projection a c b none 0 p ∧
      Finite.Projection b a c none 0 q ∧
      Finite.Projection c b a none 0 r ∧
      mid p + mid q + mid r = 47 ∧
      Avoid a q r ∧ Avoid b r p ∧ Avoid c p q := by
  obtain ⟨A,B,C,P,size⟩ := final_lengths (w.pack W bad)
  obtain ⟨p,hp⟩ := P.rot.rot.toPacked.representation
  obtain ⟨q,hq⟩ := P.toPacked.representation
  obtain ⟨r,hr⟩ := P.rot.toPacked.representation
  refine ⟨A.team.card,B.team.card,C.team.card,p,q,r,size,hp.path,hq.path,hr.path,?_,
    P.avoid hq hr,P.rot.avoid hr hp,P.rot.rot.avoid hp hq⟩
  rw [hp.center,hq.center,hr.center]
  have := P.middle_total
  omega

theorem no_critical_of_finite (exclusion : FiniteExclusion) {α : Type}
    {s : Finset α} (w : Sweep s) (W : Window w.L) : ¬Critical w W := by
  intro c
  obtain ⟨a,b,d,p,q,r,n,f,g,h,m,i,j,k⟩ := reduce_critical c
  exact exclusion a b d p q r n f g h m i j k

theorem word_upper_of_finite (exclusion : FiniteExclusion) {α : Type}
    {s : Finset α} (w : Sweep s) (n : s.card = 28) : w.count (fun g => g=14) ≤ 63 := by
  by_contra! big
  obtain ⟨_,T,bad⟩ := critical_of_large w n (by omega)
  exact no_critical_of_finite exclusion T.inner T.W bad

theorem target_of_finite (exclusion : FiniteExclusion) : IsGreatest Possible 63 :=
  target_of_no_critical (no_critical_of_finite exclusion)

end H28
