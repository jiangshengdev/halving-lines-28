module

public import H28.Geometry
public import H28.Lower

@[expose] public section

/-! Independent interface checks. These are consequences of the definitions
used by the lead's geometry modules and are not assumptions in the upper bound. -/
namespace H28.Local
open Finset
noncomputable section
open scoped Classical

variable {s : Finset Point} (f : Shear s) (gp : GeneralPosition s)
  {a b c d : Point}

/-- Choose a unique orientation for each unordered bisecting pair. -/
def pairs : Finset (Point × Point) :=
  (s ×ˢ s).filter fun p => f.Base p.1 p.2 ∧ Bisects s p.1 p.2

theorem mem_pairs :
    (a,b) ∈ pairs f ↔ a ∈ s ∧ b ∈ s ∧ f.X a < f.X b ∧
      positive s a b = 13 ∧ negative s a b = 13 := by
  simp [pairs,Shear.Base,Bisects,and_assoc,and_left_comm,and_comm]

theorem pair_unique (ha : a ∈ s) (hb : b ∈ s) (d : a ≠ b) (sep : Bisects s a b) :
    ((a,b) ∈ pairs f ∧ (b,a) ∉ pairs f) ∨ ((b,a) ∈ pairs f ∧ (a,b) ∉ pairs f) := by
  rcases f.total ha hb d with l|r
  · exact .inl ⟨(mem_pairs f).mpr ⟨ha,hb,l.2.2,sep⟩,
      fun m => lt_asymm l.2.2 ((mem_pairs f).mp m).2.2.1⟩
  · exact .inr ⟨(mem_pairs f).mpr ⟨hb,ha,r.2.2,(bisects_symm s a b).mp sep⟩,
      fun m => lt_asymm r.2.2 ((mem_pairs f).mp m).2.2.1⟩

include gp in
theorem pairs_count : (pairs f).card = halvingCount s := by
  let D := f.schedule gp
  have same : pairs f = D.word.forwardPairs (Bisects s) := by
    ext p
    obtain ⟨a,b⟩ := p
    rw [mem_pairs,D.word.mem_forward]
    change _ ↔ D.R 0 a b ∧ Bisects s a b
    rw [D.first_half (Nat.zero_le _)]
    simp [Schedule.F,D,Shear.schedule,Shear.Base,Bisects,and_assoc]
  have h := D.word.double_forward (Bisects s) (bisects_symm s)
  rw [ordered_bisectors,← same] at h
  unfold halvingCount
  rw [h,Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

def offset (m : ℝ) (x : Point) := x.2 - m * f.X x

theorem on_line (ab : f.Base a b) :
    offset f (f.slope a b) a = offset f (f.slope a b) b := by
  have h : f.slope a b * (f.X b - f.X a) = b.2 - a.2 :=
    div_mul_cancel₀ _ (sub_pos.mpr ab.2.2).ne'
  unfold offset
  calc
    a.2 - f.slope a b * f.X a =
      b.2 - f.slope a b * f.X b +
      (f.slope a b * (f.X b - f.X a) - (b.2 - a.2)) := by ring
    _ = _ := by rw [h,sub_self,add_zero]

include gp in
theorem only_endpoints (ab : f.Base a b) (hc : c ∈ s)
    (line : offset f (f.slope a b) a = offset f (f.slope a b) c) :
    c = a ∨ c = b := by
  by_contra! d
  apply gp a ab.1 b ab.2.1 c hc (f.base_ne ab) (Ne.symm d.1) (Ne.symm d.2)
  calc
    det a b c =
        (f.X b - f.X a) * (offset f (f.slope a b) c - offset f (f.slope a b) a) -
        (f.X c - f.X a) * (offset f (f.slope a b) b - offset f (f.slope a b) a) := by
      unfold det offset Shear.X absc
      ring
    _ = 0 := by rw [← line, ← on_line f ab]; ring

include gp in
/-- A tie can be linearized without any shared endpoints. The actual
linearization is the lexicographic comparison in Shear.Before. -/
theorem tied_disjoint (ab : f.Base a b) (cd : f.Base c d)
    (tie : f.slope a b = f.slope c d) (diff : (a,b) ≠ (c,d)) :
    a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d := by
  have l := on_line f ab
  have r := on_line f cd
  rw [← tie] at r
  have notSame : offset f (f.slope a b) a ≠ offset f (f.slope a b) c := by
    intro h
    have k := only_endpoints f gp ab cd.1 h
    have j := only_endpoints f gp ab cd.2.1 (h.trans r)
    have ac := ab.2.2
    have bd := cd.2.2
    rcases k with rfl|rfl <;> rcases j with rfl|rfl
    · exact lt_irrefl _ bd
    · exact diff rfl
    · exact lt_asymm ac bd
    · exact lt_irrefl _ bd
  refine ⟨?_,?_,?_,?_⟩
  · exact fun e => notSame (congrArg _ e)
  · exact fun e => notSame ((congrArg _ e).trans r.symm)
  · exact fun e => notSame (l.trans (congrArg _ e))
  · exact fun e => notSame (l.trans ((congrArg _ e).trans r.symm))

theorem witness_pairs (g : Shear witness) : (pairs g).card = 63 :=
  (pairs_count g witness_gp).trans witness_count

end
end H28.Local
