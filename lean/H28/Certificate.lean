module

public import Std

@[expose] public section

namespace H28

abbrev ZPoint := Int × Int

def detZ (a b c : ZPoint) : Int :=
  (b.1-a.1)*(c.2-a.2) - (b.2-a.2)*(c.1-a.1)

def pointsZ : List ZPoint :=
  [(-4, 6), (-12, 7), (-21, 9), (-34, 12),
   (-38, 13), (-31, 11), (-18, 7), (-11, 4),
   (-6, -10), (-7, -19), (-9, -30), (-12, -46),
   (-13, -51), (-11, -42), (-7, -25), (-4, -15),
   (10, 4), (19, 12), (30, 21), (46, 34),
   (51, 38), (42, 31), (25, 18), (15, 11),
   (0, 0), (-16, -65), (65, 49), (-49, 16)]

def testZ (a b : ZPoint) : Nat × Nat :=
  ((pointsZ.filter fun c => decide (detZ a b c > 0)).length,
   (pointsZ.filter fun c => decide (detZ a b c < 0)).length)

def orderedOK (a b : ZPoint) : Bool :=
  (a == b) || pointsZ.all (fun c => (a == c) || (b == c) || detZ a b c != 0)

def row (a : ZPoint) : Bool × Nat :=
  (pointsZ.all (orderedOK a), (pointsZ.filter fun b => testZ a b == (13,13)).length)

theorem distinct : pointsZ.Nodup ∧ pointsZ.length = 28 := by decide +kernel

set_option maxHeartbeats 0
private theorem row0 : row (-4, 6) = (true, 7) := by decide +kernel
private theorem row1 : row (-12, 7) = (true, 5) := by decide +kernel
private theorem row2 : row (-21, 9) = (true, 5) := by decide +kernel
private theorem row3 : row (-34, 12) = (true, 3) := by decide +kernel
private theorem row4 : row (-38, 13) = (true, 3) := by decide +kernel
private theorem row5 : row (-31, 11) = (true, 5) := by decide +kernel
private theorem row6 : row (-18, 7) = (true, 5) := by decide +kernel
private theorem row7 : row (-11, 4) = (true, 7) := by decide +kernel
private theorem row8 : row (-6, -10) = (true, 7) := by decide +kernel
private theorem row9 : row (-7, -19) = (true, 5) := by decide +kernel
private theorem row10 : row (-9, -30) = (true, 5) := by decide +kernel
private theorem row11 : row (-12, -46) = (true, 3) := by decide +kernel
private theorem row12 : row (-13, -51) = (true, 3) := by decide +kernel
private theorem row13 : row (-11, -42) = (true, 5) := by decide +kernel
private theorem row14 : row (-7, -25) = (true, 5) := by decide +kernel
private theorem row15 : row (-4, -15) = (true, 7) := by decide +kernel
private theorem row16 : row (10, 4) = (true, 7) := by decide +kernel
private theorem row17 : row (19, 12) = (true, 5) := by decide +kernel
private theorem row18 : row (30, 21) = (true, 5) := by decide +kernel
private theorem row19 : row (46, 34) = (true, 3) := by decide +kernel
private theorem row20 : row (51, 38) = (true, 3) := by decide +kernel
private theorem row21 : row (42, 31) = (true, 5) := by decide +kernel
private theorem row22 : row (25, 18) = (true, 5) := by decide +kernel
private theorem row23 : row (15, 11) = (true, 7) := by decide +kernel
private theorem row24 : row (0, 0) = (true, 3) := by decide +kernel
private theorem row25 : row (-16, -65) = (true, 1) := by decide +kernel
private theorem row26 : row (65, 49) = (true, 1) := by decide +kernel
private theorem row27 : row (-49, 16) = (true, 1) := by decide +kernel
theorem certified :
    (pointsZ.map row).all Prod.fst = true ∧ ((pointsZ.map row).map Prod.snd).sum = 126 := by
  have rows : pointsZ.map row =
      [(true, 7), (true, 5), (true, 5), (true, 3), (true, 3), (true, 5), (true, 5), (true, 7), (true, 7), (true, 5), (true, 5), (true, 3), (true, 3), (true, 5), (true, 5), (true, 7), (true, 7), (true, 5), (true, 5), (true, 3), (true, 3), (true, 5), (true, 5), (true, 7), (true, 3), (true, 1), (true, 1), (true, 1)] := by
    unfold pointsZ
    simp only [List.map_cons, List.map_nil, row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15, row16, row17, row18, row19, row20, row21, row22, row23, row24, row25, row26, row27]
  rw [rows]
  decide +kernel

end H28
