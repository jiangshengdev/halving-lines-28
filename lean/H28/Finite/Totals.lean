module

public import H28.Finite.Tally
public import H28.Finite.P799
public import H28.Finite.P979
public import H28.Finite.P997
public import H28.Finite.P889
public import H28.Finite.P898
public import H28.Finite.P988

@[expose] public section

/-! Counts per admissible deficit. The order of the three bands is the
order of the three groups, with each profile in its actual orientation. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option Elab.async false
namespace H28.Finite.Profile

theorem row799 : tally 7 9 9 77 P799.band19 P979.band29 P997.band29 =
  report 512 128 0 0 := by decide +kernel

theorem row889_000 : tally 8 8 9 78 P898.band24 P889.band24 P988.band30 =
  report 640 378 6 0 := by decide +kernel

theorem row889_001 : tally 8 8 9 77 P898.band24 P889.band24 P988.band29 =
  report 24704 20318 34 0 := by decide +kernel

theorem row889_010 : tally 8 8 9 77 P898.band24 P889.band23 P988.band30 =
  report 5792 8399 15 2 := by decide +kernel

theorem row889_100 : tally 8 8 9 77 P898.band23 P889.band24 P988.band30 =
  report 5792 8399 15 2 := by decide +kernel

theorem first_rejections :
    tally 7 9 9 77 P799.band19 P979.band29 P997.band29 +
    tally 8 8 9 78 P898.band24 P889.band24 P988.band30 +
    tally 8 8 9 77 P898.band24 P889.band24 P988.band29 +
    tally 8 8 9 77 P898.band24 P889.band23 P988.band30 +
    tally 8 8 9 77 P898.band23 P889.band24 P988.band30 =
    report 37440 37622 70 4 := by
  rw [row799,row889_000,row889_001,row889_010,row889_100]
  decide

theorem allocation_count :
    P799.band19.length*P979.band29.length*P997.band29.length +
    P898.band24.length*P889.band24.length*P988.band30.length +
    P898.band24.length*P889.band24.length*P988.band29.length +
    P898.band24.length*P889.band23.length*P988.band30.length +
    P898.band23.length*P889.band24.length*P988.band30.length = 75136 := by decide +kernel

end H28.Finite.Profile
