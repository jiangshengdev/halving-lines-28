module

public import H28.Lines
public import Mathlib.Data.Finite.Defs

@[expose] public section

/-! Describe halving lines by arbitrary real affine equations. The two open
half-plane counts force exactly two incident points when there are 28 points.
No general-position assumption is needed for this identification of sets. -/

namespace H28
open Finset
noncomputable section
open scoped Classical

/-- Distinct zero sets of nonconstant affine forms with 13 points on each side. -/
def affineLines (s : Finset Point) : Set (Set Point) :=
  {ℓ | ∃ A B C : ℝ, (A ≠ 0 ∨ B ≠ 0) ∧
    ℓ = {p | A*p.1 + B*p.2 + C = 0} ∧
    (s.filter fun p => 0 < A*p.1 + B*p.2 + C).card = 13 ∧
    (s.filter fun p => A*p.1 + B*p.2 + C < 0).card = 13}

variable {s : Finset Point} {a b : Point} {ℓ : Set Point}

private theorem two_zeros (n : s.card = 28) (f : Point → ℝ)
    (hp : (s.filter fun p => 0 < f p).card = 13)
    (hn : (s.filter fun p => f p < 0).card = 13) :
    (s.filter fun p => f p = 0).card = 2 := by
  let r := s.filter fun p => ¬ 0 < f p
  have left := card_filter_add_card_filter_not (s:=s) (fun p => 0 < f p)
  have right := card_filter_add_card_filter_not (s:=r) (fun p => f p < 0)
  have neg : r.filter (fun p => f p < 0) = s.filter fun p => f p < 0 := by
    ext p
    simp only [r,mem_filter]
    exact ⟨fun ⟨⟨m,_⟩,h⟩ => ⟨m,h⟩,fun ⟨m,h⟩ => ⟨⟨m,not_lt.mpr h.le⟩,h⟩⟩
  have zero : r.filter (fun p => ¬ f p < 0) = s.filter fun p => f p = 0 := by
    ext p
    simp only [r,mem_filter]
    exact ⟨fun ⟨⟨m,h⟩,l⟩ => ⟨m,le_antisymm (not_lt.mp h) (not_lt.mp l)⟩,
      fun ⟨m,h⟩ => ⟨⟨m,not_lt.mpr h.le⟩,not_lt.mpr h.ge⟩⟩
  rw [neg,zero] at right
  unfold r at right
  omega

/-- The determinant is a nonzero scalar multiple of the given affine form.
Expanding after multiplication by either nonzero coefficient avoids
assuming that the line has a finite slope. -/
private theorem affine_scale (A B C : ℝ) (normal : A ≠ 0 ∨ B ≠ 0)
    (ne : a ≠ b) (ha : A*a.1 + B*a.2 + C = 0) (hb : A*b.1 + B*b.2 + C = 0) :
    ∃ m : ℝ, m ≠ 0 ∧ ∀ p : Point, det a b p = m * (A*p.1 + B*p.2 + C) := by
  let f (p : Point) := A*p.1 + B*p.2 + C
  have scale : ∃ m : ℝ, ∀ p : Point, det a b p = m * f p := by
    rcases normal with nz|nz
    · refine ⟨(a.2-b.2)/A, fun p => mul_right_cancel₀ nz ?_⟩
      calc
        det a b p * A = f p * (a.2-b.2) + (b.2-p.2)*f a + (p.2-a.2)*f b := by
          unfold f det
          ring
        _ = f p * ((a.2-b.2)/A * A) := by
          rw [show f a = 0 from ha,show f b = 0 from hb,div_mul_cancel₀ _ nz]
          ring
        _ = _ := by ring
    · refine ⟨(b.1-a.1)/B, fun p => mul_right_cancel₀ nz ?_⟩
      calc
        det a b p * B = f p * (b.1-a.1) + (p.1-b.1)*f a + (a.1-p.1)*f b := by
          unfold f det
          ring
        _ = f p * ((b.1-a.1)/B * B) := by
          rw [show f a = 0 from ha,show f b = 0 from hb,div_mul_cancel₀ _ nz]
          ring
        _ = _ := by ring
  obtain ⟨m,h⟩ := scale
  refine ⟨m,?_,h⟩
  intro zero
  have dx : b.1-a.1 = 0 := by simpa [det,zero] using h (a.1,a.2+1)
  have dy : a.2-b.2 = 0 := by simpa [det,zero] using h (a.1+1,a.2)
  exact ne (Prod.ext (sub_eq_zero.mp dx).symm (sub_eq_zero.mp dy))

private theorem from_positive_scale (f : Point → ℝ)
    (hp : (s.filter fun p => 0 < f p).card = 13)
    (hn : (s.filter fun p => f p < 0).card = 13)
    (ha : a ∈ s) (hb : b ∈ s) (ne : a ≠ b)
    {m : ℝ} (pos : 0 < m) (h : ∀ p : Point, det a b p = m * f p) :
    {p | f p = 0} ∈ halvingLines s := by
  refine mem_halvingLines.mpr ⟨a,ha,b,hb,ne,?_,?_,?_⟩
  · ext p
    change f p = 0 ↔ det a b p = 0
    rw [h,mul_eq_zero,or_iff_right pos.ne']
  · unfold positive
    simp only [h,mul_pos_iff_of_pos_left pos]
    exact hp
  · have neg (x : ℝ) : m*x < 0 ↔ x < 0 := by
      rw [← neg_pos,← mul_neg,mul_pos_iff_of_pos_left pos,neg_pos]
    unfold negative
    simp only [h,neg]
    exact hn

theorem mem_affineLines (n : s.card = 28) :
    ℓ ∈ affineLines s ↔ ℓ ∈ halvingLines s := by
  constructor
  · rintro ⟨A,B,C,normal,rfl,hp,hn⟩
    let f (p : Point) := A*p.1 + B*p.2 + C
    have z := two_zeros n f hp hn
    obtain ⟨a,ma,b,mb,ne⟩ := one_lt_card.mp
      (show 1 < (s.filter fun p => f p = 0).card by omega)
    obtain ⟨ha,fa⟩ := mem_filter.mp ma
    obtain ⟨hb,fb⟩ := mem_filter.mp mb
    obtain ⟨m,nz,h⟩ := affine_scale A B C normal ne fa fb
    rcases lt_or_gt_of_ne nz with neg|pos
    · apply from_positive_scale f hp hn hb ha ne.symm (neg_pos.mpr neg)
      intro p
      rw [det_flip,h,neg_mul]
    · exact from_positive_scale f hp hn ha hb ne pos h
  · intro h
    obtain ⟨a,_,b,_,ne,rfl,hp,hn⟩ := mem_halvingLines.mp h
    have d (p : Point) : det a b p =
        (a.2-b.2)*p.1 + (b.1-a.1)*p.2 + (a.1*b.2-a.2*b.1) := by
      unfold det
      ring
    refine ⟨a.2-b.2,b.1-a.1,a.1*b.2-a.2*b.1,?_,?_,?_,?_⟩
    · by_cases e : a.2-b.2=0
      · exact .inr fun h => ne (Prod.ext (sub_eq_zero.mp h).symm (sub_eq_zero.mp e))
      · exact .inl e
    · simp only [through,d]
    · simpa only [positive,d] using hp
    · simpa only [negative,d] using hn

theorem affineLines_eq (n : s.card = 28) :
    affineLines s = (halvingLines s : Set (Set Point)) := by
  ext ℓ
  exact mem_affineLines n

/-- Index a finset by a duplicate-free list representing its multiset. -/
private theorem finite_indices {α : Type} (T : Finset α) :
    Nonempty (↥(T : Set α) ≃ Fin T.card) := by
  obtain ⟨l,nd⟩ := T
  obtain ⟨l,rfl⟩ := Quotient.mk_surjective l
  change List.Nodup l at nd
  change Nonempty ({x // x ∈ l} ≃ Fin l.length)
  let g (i : Fin l.length) : {x // x ∈ l} := ⟨l.get i,List.get_mem l i⟩
  refine ⟨(Equiv.ofBijective g ?_).symm⟩
  constructor
  · exact fun _ _ e => nd.get_inj_iff.mp (congrArg Subtype.val e)
  · rintro ⟨x,hx⟩
    obtain ⟨i,eq⟩ := List.get_of_mem hx
    exact ⟨i,Subtype.ext eq⟩

theorem affineLines_finite (n : s.card = 28) : (affineLines s).Finite := by
  rw [affineLines_eq n]
  exact Finite.intro (finite_indices _).some

theorem affineLines_equiv (n : s.card = 28) (gp : GeneralPosition s) :
    Nonempty (↥(affineLines s) ≃ Fin (halvingCount s)) := by
  rw [affineLines_eq n,← line_count s gp]
  exact finite_indices _

end
end H28
