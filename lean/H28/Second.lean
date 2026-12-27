module

public import H28.Join.Bridge
public import H28.Local.Reduction

@[expose] public section

/-! A cross-check of the main proof. Normalize and splice the three
physical arcs, keep the actual column numbers, and reject the Cartesian
products using the independent packed join. This proof shares the
geometry, deletion, ordinal bounds and single-group inclusion lemmas with
`H28.h28`. It uses neither `H28.Finite.terminal` nor `H28.reduce_critical`. -/

namespace H28

theorem h28_via_normalized : IsGreatest Possible 63 :=
  Local.normalized_target (Join.exclusion Join.coverage)

end H28
