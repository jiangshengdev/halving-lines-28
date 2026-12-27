module

public import H28.Finite.Attainment

@[expose] public section

/-! Exact records for all nine oriented score bands, and the symmetry that
reduces the display to six bands. No symmetry was assumed in the exclusion. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option Elab.async false
namespace H28.Finite.Realize
open Profile

def turn (m : Nat) : Nat := (m % 16777216) * 16777216 + m / 16777216

def Matches (xs ys : List Nat) : Prop := ∀ m, m ∈ xs ↔ m ∈ ys.map turn

private theorem matches_of {xs ys : List Nat}
    (h : xs.all (ys.map turn).contains = true)
    (g : (ys.map turn).all xs.contains = true) : Matches xs ys := by
  intro m
  exact ⟨fun x => List.contains_iff_mem.mp (List.all_eq_true.mp h m x),
         fun y => List.contains_iff_mem.mp (List.all_eq_true.mp g m y)⟩

theorem match979 : Matches P979.band29 P997.band29 :=
  matches_of (by decide +kernel) (by decide +kernel)

theorem match889_23 : Matches P889.band23 P898.band23 :=
  matches_of (by decide +kernel) (by decide +kernel)

theorem match889_24 : Matches P889.band24 P898.band24 :=
  matches_of (by decide +kernel) (by decide +kernel)

theorem sizes :
    [P799.band19.length, P979.band29.length, P889.band24.length,
      P889.band23.length, P988.band30.length, P988.band29.length] =
    [10,8,16,222,4,176] := by decide +kernel

theorem occupancy :
    (Exact 7 9 9 19 P799.bands ∧ Exact 9 7 9 29 P979.bands ∧ Exact 9 9 7 29 P997.bands ∧
      Exact 8 8 9 23 P889.bands ∧ Exact 8 9 8 23 P898.bands ∧ Exact 9 8 8 29 P988.bands) ∧
    Matches P979.band29 P997.band29 ∧ Matches P889.band23 P898.band23 ∧
    Matches P889.band24 P898.band24 ∧
    P799.band19.length + P979.band29.length + P889.band24.length + P889.band23.length +
      P988.band30.length + P988.band29.length = 436 :=
  ⟨oriented_exact,match979,match889_23,match889_24,normalized_size⟩

end H28.Finite.Realize
