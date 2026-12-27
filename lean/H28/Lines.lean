module

public import H28.Local.GeometryAudit

@[expose] public section

/-! A halving line as a subset of the real plane. Equality here is equality
of sets of points, so reversing its endpoints or presenting the same line
twice never increases the count. -/

namespace H28
open Finset
noncomputable section
open scoped Classical

def through (a b : Point) : Set Point := {p | det a b p = 0}

def halvingLines (s : Finset Point) : Finset (Set Point) :=
  (s.offDiag.filter fun p => Bisects s p.1 p.2).image fun p => through p.1 p.2

def LinePossible : Set ℕ :=
  {n | ∃ s : Finset Point, s.card = 28 ∧ GeneralPosition s ∧ (halvingLines s).card = n}

variable {a b c : Point} {s : Finset Point} {ℓ : Set Point}

theorem through_flip (a b : Point) : through b a = through a b := by
  ext p
  change det b a p = 0 ↔ det a b p = 0
  rw [det_flip,neg_eq_zero]

/-- Noncoincident endpoints give an affine line with a nonzero normal.
This representation includes vertical lines. -/
theorem through_affine (ne : a ≠ b) :
    ∃ A B C : ℝ, (A ≠ 0 ∨ B ≠ 0) ∧ through a b = {p | A*p.1 + B*p.2 + C = 0} := by
  refine ⟨a.2-b.2,b.1-a.1,a.1*b.2-a.2*b.1,?_,?_⟩
  · by_contra! h
    exact ne (Prod.ext (sub_eq_zero.mp h.2).symm (sub_eq_zero.mp h.1))
  · ext p
    have eq : det a b p = (a.2-b.2)*p.1 + (b.1-a.1)*p.2 + (a.1*b.2-a.2*b.1) := by
      unfold det
      ring
    simp only [through,Set.mem_setOf_eq,eq]

theorem mem_halvingLines :
    ℓ ∈ halvingLines s ↔ ∃ a ∈ s, ∃ b ∈ s,
      a ≠ b ∧ ℓ = through a b ∧ positive s a b = 13 ∧ negative s a b = 13 := by
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,m,e⟩ := mem_image.mp h
    obtain ⟨d,hb⟩ := mem_filter.mp m
    obtain ⟨x,y,ne⟩ := mem_offDiag.mp d
    exact ⟨a,x,b,y,ne,e.symm,hb⟩
  · rintro ⟨a,ha,b,hb,ne,rfl,pos,neg⟩
    exact mem_image.mpr ⟨(a,b),mem_filter.mpr ⟨mem_offDiag.mpr ⟨ha,hb,ne⟩,pos,neg⟩,rfl⟩

theorem halvingLines_affine (h : ℓ ∈ halvingLines s) :
    ∃ A B C : ℝ, (A ≠ 0 ∨ B ≠ 0) ∧ ℓ = {p | A*p.1 + B*p.2 + C = 0} := by
  obtain ⟨a,_,b,_,ne,rfl,_⟩ := mem_halvingLines.mp h
  exact through_affine ne

theorem GeneralPosition.through_iff (gp : GeneralPosition s)
    (ha : a ∈ s) (hb : b ∈ s) (ne : a ≠ b) (hc : c ∈ s) :
    c ∈ through a b ↔ c = a ∨ c = b := by
  constructor
  · intro h
    by_contra! distinct
    exact gp a ha b hb c hc ne distinct.1.symm distinct.2.symm h
  · rintro (rfl|rfl)
    · exact det_self_left _ _
    · exact det_self_right _ _

/-- With no three collinear, the pair oriented by any separating shear
is a unique representative of each distinct halving line. -/
theorem line_count (s : Finset Point) (gp : GeneralPosition s) :
    (halvingLines s).card = halvingCount s := by
  obtain ⟨f⟩ := shear_exists s
  rw [← Local.pairs_count f gp]
  symm
  apply card_bij (fun p _ => through p.1 p.2)
  · rintro ⟨a,b⟩ m
    obtain ⟨ha,hb,lt,sep⟩ := (Local.mem_pairs f).mp m
    exact mem_halvingLines.mpr ⟨a,ha,b,hb,f.base_ne ⟨ha,hb,lt⟩,rfl,sep⟩
  · rintro ⟨a,b⟩ m ⟨c,d⟩ n eq
    change through a b = through c d at eq
    obtain ⟨ha,hb,ab,_⟩ := (Local.mem_pairs f).mp m
    obtain ⟨hc,hd,cd,_⟩ := (Local.mem_pairs f).mp n
    have ne : a ≠ b := f.base_ne ⟨ha,hb,ab⟩
    have l : c = a ∨ c = b :=
      (gp.through_iff ha hb ne hc).mp (eq.symm ▸ (show c ∈ through c d from det_self_left _ _))
    have r : d = a ∨ d = b :=
      (gp.through_iff ha hb ne hd).mp (eq.symm ▸ (show d ∈ through c d from det_self_right _ _))
    rcases l with rfl|rfl <;> rcases r with rfl|rfl
    · exact (lt_irrefl _ cd).elim
    · rfl
    · exact (lt_asymm ab cd).elim
    · exact (lt_irrefl _ cd).elim
  · intro ℓ h
    obtain ⟨a,ha,b,hb,ne,rfl,sep⟩ := mem_halvingLines.mp h
    rcases Local.pair_unique f ha hb ne sep with first|second
    · exact ⟨(a,b),first.1,rfl⟩
    · exact ⟨(b,a),second.1,through_flip a b⟩

theorem line_possible : LinePossible = Possible := by
  ext n
  constructor
  · rintro ⟨s,size,gp,h⟩
    exact ⟨s,size,gp,(line_count s gp).symm.trans h⟩
  · rintro ⟨s,size,gp,h⟩
    exact ⟨s,size,gp,(line_count s gp).trans h⟩

end
end H28
