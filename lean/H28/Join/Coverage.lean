module

public import H28.Join.Tables

@[expose] public section

/-!
Precisely what the remaining single-group calculation must certify. Each
theorem must cover every path, including the non-optimal prefixes. No
reachability assertion in the other direction is required for the upper bound.
-/

namespace H28.Join
open H28.Finite H28.Occupancy

def Top (k a b score : Nat) (xs : List Row) : Prop :=
  ∀ hs, Projection k a b none 0 hs →
    2 * mid hs ≤ score + width (mask hs) ∧
    (2 * mid hs = score + width (mask hs) → Uses xs hs)

def Near (k a b score : Nat) (xs ys : List Row) : Prop :=
  ∀ hs, Projection k a b none 0 hs →
    2 * mid hs ≤ score + width (mask hs) ∧
    (2 * mid hs = score + width (mask hs) → Uses xs hs) ∧
    (2 * mid hs + 1 = score + width (mask hs) → Uses ys hs)

structure Coverage : Prop where
  k799 : Top 7 9 9 19 t799
  k979 : Top 9 7 9 29 t979
  k997 : Top 9 9 7 29 t997
  k898 : Near 8 9 8 24 t898 u898
  k889 : Near 8 8 9 24 t889 u889
  k988 : Near 9 8 8 30 t988 u988

end H28.Join
