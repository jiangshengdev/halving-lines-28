module

public import H28.Geometry
public import H28.Lower
public import H28.Deep

@[expose] public section

namespace H28

/-- The closed part of the upper bound before the three arc projections. -/
theorem upper64 (s : Finset Point) (n : s.card = 28) (gp : GeneralPosition s) :
    halvingCount s ≤ 64 := by
  obtain ⟨w,eq⟩ := real_to_word s n gp
  exact eq.trans_le (word_upper64 w n)

/-- A sufficient reduction with an explicit universal quantifier over words and cuts. -/
theorem target_of_no_critical
    (exclude : ∀ {s : Finset Point} (w : Sweep s) (W : Window w.L), ¬Critical w W) :
    Target := by
  refine target_iff.mpr ⟨lower, ?_⟩
  intro s n gp
  obtain ⟨w,eq⟩ := real_to_word s n gp
  by_contra! h
  obtain ⟨_,T,C⟩ := critical_of_large w n (by omega)
  exact exclude T.inner T.W C

end H28
