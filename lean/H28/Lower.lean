module

public import H28.Certificate
public import H28.Statement

@[expose] public section

namespace H28
open Finset
noncomputable section

def castPoint (p : ZPoint) : Point := (p.1, p.2)

theorem castPoint_injective : Function.Injective castPoint := by
  intro a b h
  exact Prod.ext (Int.cast_injective (congrArg Prod.fst h : (a.1 : ℝ) = b.1))
    (Int.cast_injective (congrArg Prod.snd h : (a.2 : ℝ) = b.2))

theorem det_cast (a b c : ZPoint) :
    det (castPoint a) (castPoint b) (castPoint c) = (detZ a b c : ℝ) := by
  simp only [det, detZ, castPoint, Int.cast_sub, Int.cast_mul]

def witness : Finset Point := pointsZ.toFinset.image castPoint

theorem witness_card : witness.card = 28 := by
  rw [witness, card_image_of_injective _ castPoint_injective,
    List.toFinset_card_of_nodup distinct.1, distinct.2]

theorem mem_witness {x : Point} : x ∈ witness ↔ ∃ a ∈ pointsZ, castPoint a = x := by
  simp [witness]

theorem witness_gp : GeneralPosition witness := by
  intro x hx y hy z hz hxy hxz hyz
  obtain ⟨a, ha, rfl⟩ := mem_witness.mp hx
  obtain ⟨b, hb, rfl⟩ := mem_witness.mp hy
  obtain ⟨c, hc, rfl⟩ := mem_witness.mp hz
  have hab : a ≠ b := fun he => hxy (congrArg castPoint he)
  have hac : a ≠ c := fun he => hxz (congrArg castPoint he)
  have hbc : b ≠ c := fun he => hyz (congrArg castPoint he)
  have hrow : (row a).1 = true :=
    List.all_eq_true.mp certified.1 _ (List.mem_map.mpr ⟨a, ha, rfl⟩)
  change pointsZ.all (orderedOK a) = true at hrow
  have hp := List.all_eq_true.mp hrow b hb
  simp only [orderedOK, Bool.or_eq_true, beq_iff_eq, hab, false_or] at hp
  have hdet := List.all_eq_true.mp hp c hc
  simp only [Bool.or_eq_true, beq_iff_eq, hac, hbc, false_or, bne_iff_ne] at hdet
  rw [det_cast]
  exact_mod_cast hdet

theorem count_image (p : Point → Prop) [DecidablePred p] (q : ZPoint → Bool)
    (hp : ∀ a, p (castPoint a) ↔ q a = true) :
    (witness.filter p).card = (pointsZ.filter q).length := by
  rw [witness, filter_image, card_image_of_injective _ castPoint_injective,
    ← List.toFinset_card_of_nodup (distinct.1.filter q), List.toFinset_filter]
  exact congrArg Finset.card (filter_congr (fun a _ => hp a))

theorem positive_cast (a b : ZPoint) :
    positive witness (castPoint a) (castPoint b) = (testZ a b).1 := by
  apply count_image _ (fun c => decide (detZ a b c > 0))
  intro c
  simp [det_cast]

theorem negative_cast (a b : ZPoint) :
    negative witness (castPoint a) (castPoint b) = (testZ a b).2 := by
  apply count_image _ (fun c => decide (detZ a b c < 0))
  intro c
  simp [det_cast]

theorem count_row (a : ZPoint) :
    (witness.filter (Bisects witness (castPoint a))).card = (row a).2 := by
  apply count_image _ (fun b => testZ a b == (13,13))
  intro b
  simp only [Bisects, positive_cast, negative_cast, beq_iff_eq, Prod.ext_iff]

theorem witness_directed :
    (∑ a ∈ witness, (witness.filter (Bisects witness a)).card) = 126 := by
  conv => lhs; arg 1; unfold witness
  rw [Finset.sum_image castPoint_injective.injOn]
  simp only [count_row]
  rw [List.sum_toFinset _ distinct.1]
  simpa only [List.map_map, Function.comp_def] using certified.2

theorem witness_count : halvingCount witness = 63 := by
  unfold halvingCount
  rw [witness_directed]

theorem lower : 63 ∈ Possible :=
  ⟨witness, witness_card, witness_gp, witness_count⟩

end
end H28
