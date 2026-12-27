module

public import H28.Projection
public import H28.Counting

@[expose] public section

namespace H28
open Finset
noncomputable section
open scoped Classical

theorem partition_sides {s : Finset Point} (gp : GeneralPosition s)
    {a b : Point} (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) :
    positive s a b + negative s a b + 2 = s.card := by
  let rest := (s.erase a).erase b
  have mem {c : Point} : c ∈ rest ↔ c ≠ b ∧ c ≠ a ∧ c ∈ s := by
    simp only [rest, mem_erase]
  have hpos : rest.filter (fun c => 0 < det a b c) = s.filter (fun c => 0 < det a b c) := by
    ext c
    rw [mem_filter, mem, mem_filter]
    refine ⟨fun h => ⟨h.1.2.2,h.2⟩, ?_⟩
    rintro ⟨hc,d⟩
    exact ⟨⟨fun e => (ne_of_gt d) (e ▸ det_self_right _ _),
      fun e => (ne_of_gt d) (e ▸ det_self_left _ _),hc⟩,d⟩
  have hneg : rest.filter (fun c => ¬0 < det a b c) = s.filter (fun c => det a b c < 0) := by
    ext c
    rw [mem_filter, mem, mem_filter]
    constructor
    · rintro ⟨⟨cb,ca,hc⟩,d⟩
      exact ⟨hc,lt_of_le_of_ne (not_lt.mp d) (gp a ha b hb c hc hab (Ne.symm ca) (Ne.symm cb))⟩
    · rintro ⟨hc,d⟩
      exact ⟨⟨fun e => (ne_of_lt d) (e ▸ det_self_right _ _),
        fun e => (ne_of_lt d) (e ▸ det_self_left _ _),hc⟩,not_lt_of_ge d.le⟩
  have h := card_filter_add_card_filter_not (s:=rest) (fun c => 0 < det a b c)
  rw [hpos,hneg] at h
  have inb : b ∈ s.erase a := mem_erase.mpr ⟨Ne.symm hab,hb⟩
  have size := card_pos.mpr ⟨b,inb⟩
  rw [card_erase_of_mem ha] at size
  unfold positive negative
  rw [h]
  unfold rest
  rw [card_erase_of_mem inb, card_erase_of_mem ha]
  omega

theorem ordered_bisectors (s : Finset Point) :
    (s.offDiag.filter (fun p => Bisects s p.1 p.2)).card =
    ∑ a ∈ s, (s.filter (Bisects s a)).card := by
  let D := s.offDiag.filter (fun p => Bisects s p.1 p.2)
  have map : Set.MapsTo Prod.fst (↑D : Set (Point × Point)) (↑s : Set Point) :=
    fun _ h => (mem_offDiag.mp (mem_filter.mp h).1).1
  refine (card_eq_sum_card_fiberwise map).trans (sum_congr rfl ?_)
  intro a ha
  apply card_nbij' Prod.snd (fun b => (a,b))
  · rintro ⟨x,y⟩ hp
    obtain ⟨hd,he⟩ := mem_filter.mp hp
    obtain ⟨hf,hb⟩ := mem_filter.mp hd
    change x = a at he
    subst x
    exact mem_filter.mpr ⟨(mem_offDiag.mp hf).2.1,hb⟩
  · intro b hb
    obtain ⟨hy,h⟩ := mem_filter.mp hb
    have ne : a ≠ b := by rintro rfl; exact not_bisects_diag _ _ h
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_offDiag.mpr ⟨ha,hy,ne⟩,h⟩,rfl⟩
  · rintro ⟨x,y⟩ hp
    have he : x = a := (mem_filter.mp hp).2
    rw [he]
  · exact fun _ _ => rfl

namespace Shear
variable {s : Finset Point} (f : Shear s) (gp : GeneralPosition s)

theorem rank_of_meeting {a b : Point} (ab : f.Base a b) :
    (f.schedule gp).word.rank (f.time a b) a = negative s a b := by
  unfold Word.rank Word.below negative
  exact congrArg Finset.card (filter_congr fun _ hc => f.earlier_iff gp ab hc)

theorem classify (n : s.card = 28) {t : Nat} {a b : Point}
    (ht : t < (f.schedule gp).word.L) (st : (f.schedule gp).word.step t a b) :
    Bisects s a b ↔ (f.schedule gp).word.rank t b = 14 := by
  obtain ⟨ab,eq⟩ := ((f.schedule gp).switch_first ht).mp st
  change f.Base a b at ab
  change f.time a b = t at eq
  have sum := partition_sides gp ab.1 ab.2.1 (f.base_ne ab)
  have rank := f.rank_of_meeting gp ab
  rw [eq] at rank
  rw [((f.schedule gp).word.exchange st).1, rank]
  unfold Bisects
  omega

theorem count_eq (n : s.card = 28) :
    halvingCount s = (f.schedule gp).word.count (fun g => g=14) := by
  let w := (f.schedule gp).word
  have h := w.double_forward (Bisects s) (bisects_symm s)
  rw [ordered_bisectors, w.count_pairs (Bisects s) (fun g => g=14)
    (fun ht h => f.classify gp n ht h)] at h
  unfold halvingCount
  rw [h]
  exact Nat.mul_div_cancel_left _ (by decide : 0 < 2)

end Shear

/-- Universal real-to-combinatorial reduction, with no geometric hypotheses
besides cardinality and general position. -/
theorem real_to_word (s : Finset Point) (n : s.card = 28) (gp : GeneralPosition s) :
    ∃ w : Sweep s, halvingCount s = w.count (fun g => g=14) := by
  obtain ⟨f⟩ := shear_exists s
  exact ⟨(f.schedule gp).word, f.count_eq gp n⟩

end
end H28
