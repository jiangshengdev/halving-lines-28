module

public import H28.Local.GeometryAudit

@[expose] public section

/-! The ordered count divided by two agrees with the cardinality of
literal unordered endpoint sets and with the number of distinct lines.
No shear parameter occurs in either of the latter definitions. -/
namespace H28.Local
open Finset
noncomputable section
open scoped Classical

variable {s : Finset Point} {a b c d : Point}

def directed (s : Finset Point) :=
  (s ×ˢ s).filter fun p => p.1 ≠ p.2 ∧ Bisects s p.1 p.2

def endpoints (p : Point × Point) : Finset Point := {p.1,p.2}
def line (p : Point × Point) : Set Point := {x | det p.1 p.2 x = 0}
def unordered (s : Finset Point) := (directed s).image endpoints
def lines (s : Finset Point) := (directed s).image line

theorem mem_directed : (a,b) ∈ directed s ↔
    a ∈ s ∧ b ∈ s ∧ a ≠ b ∧ positive s a b = 13 ∧ negative s a b = 13 := by
  rw [directed,mem_filter,mem_product,Bisects,and_assoc]

theorem mem_unordered {t : Finset Point} : t ∈ unordered s ↔
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ positive s a b = 13 ∧ negative s a b = 13 ∧ t = {a,b} := by
  rw [unordered,mem_image]
  constructor
  · rintro ⟨⟨a,b⟩,m,rfl⟩
    obtain ⟨ha,hb,d,f,g⟩ := mem_directed.mp m
    exact ⟨a,ha,b,hb,d,f,g,rfl⟩
  · rintro ⟨a,ha,b,hb,d,f,g,rfl⟩
    exact ⟨(a,b),mem_directed.mpr ⟨ha,hb,d,f,g⟩,rfl⟩

theorem line_ends (gp : GeneralPosition s) (ha : a ∈ s) (hb : b ∈ s) (ne : a ≠ b) :
    s.filter (fun x => x ∈ line (a,b)) = endpoints (a,b) := by
  ext x
  simp only [mem_filter,line,Set.mem_setOf_eq,endpoints,mem_insert,mem_singleton]
  constructor
  · rintro ⟨hx,h⟩
    by_cases xa : x = a
    · exact .inl xa
    by_cases xb : x = b
    · exact .inr xb
    exact (gp a ha b hb x hx ne (Ne.symm xa) (Ne.symm xb) h).elim
  · rintro (rfl|rfl)
    · exact ⟨ha,det_self_left _ _⟩
    · exact ⟨hb,det_self_right _ _⟩

theorem oriented_image {β : Type} [DecidableEq β] (f : Shear s) (g : Point × Point → β)
    (flip : ∀ a b, g (a,b) = g (b,a)) :
    (directed s).image g = (pairs f).image g := by
  ext t
  rw [mem_image,mem_image]
  constructor
  · rintro ⟨⟨a,b⟩,m,rfl⟩
    obtain ⟨ha,hb,ne,sep⟩ := mem_directed.mp m
    rcases pair_unique f ha hb ne sep with h|h
    · exact ⟨(a,b),h.1,rfl⟩
    · exact ⟨(b,a),h.1,flip b a⟩
  · rintro ⟨⟨a,b⟩,m,rfl⟩
    obtain ⟨ha,hb,lt,sep⟩ := (mem_pairs f).mp m
    exact ⟨(a,b),mem_directed.mpr ⟨ha,hb,fun e => lt.ne (congrArg f.X e),sep⟩,rfl⟩

theorem endpoints_injective (f : Shear s) : Set.InjOn endpoints ↑(pairs f) := by
  rintro ⟨a,b⟩ ha ⟨c,d⟩ hc same
  have a' := ((mem_pairs f).mp ha).2.2.1
  have c' := ((mem_pairs f).mp hc).2.2.1
  have am : a ∈ endpoints (c,d) := same ▸ (show a ∈ endpoints (a,b) by simp [endpoints])
  have bm : b ∈ endpoints (c,d) := same ▸ (show b ∈ endpoints (a,b) by simp [endpoints])
  simp only [endpoints,mem_insert,mem_singleton] at am bm
  rcases am with rfl|rfl <;> rcases bm with rfl|rfl
  · exact (lt_irrefl _ a').elim
  · rfl
  · exact (lt_asymm a' c').elim
  · exact (lt_irrefl _ a').elim

theorem unordered_count (gp : GeneralPosition s) : (unordered s).card = halvingCount s := by
  obtain ⟨f⟩ := shear_exists s
  rw [unordered,oriented_image f endpoints (fun a b => pair_comm a b),
    card_image_of_injOn (endpoints_injective f),pairs_count f gp]

theorem lines_count (gp : GeneralPosition s) : (lines s).card = halvingCount s := by
  obtain ⟨f⟩ := shear_exists s
  have flip : ∀ a b, line (a,b) = line (b,a) := by
    intro a b
    ext x
    simp [line,det_flip a b]
  rw [lines,oriented_image f line flip,← pairs_count f gp]
  apply card_image_of_injOn
  rintro ⟨a,b⟩ ha ⟨c,d⟩ hc same
  refine endpoints_injective f ha hc ?_
  obtain ⟨as,bs,lt,_⟩ := (mem_pairs f).mp ha
  obtain ⟨cs,ds,gt,_⟩ := (mem_pairs f).mp hc
  rw [← line_ends gp as bs (fun e => lt.ne (congrArg f.X e)),
    ← line_ends gp cs ds (fun e => gt.ne (congrArg f.X e)),same]

theorem integer_witness : witness.card = 28 ∧ GeneralPosition witness ∧
    (unordered witness).card = 63 ∧ (lines witness).card = 63 :=
  ⟨witness_card,witness_gp,(unordered_count witness_gp).trans witness_count,
    (lines_count witness_gp).trans witness_count⟩

theorem possible_unordered :
    {m : ℕ | ∃ s : Finset (ℝ × ℝ), s.card = 28 ∧ GeneralPosition s ∧ (unordered s).card = m} =
      Possible := by
  ext m
  constructor
  · rintro ⟨s,n,gp,h⟩
    exact ⟨s,n,gp,(unordered_count gp).symm.trans h⟩
  · rintro ⟨s,n,gp,h⟩
    exact ⟨s,n,gp,(unordered_count gp).trans h⟩

theorem possible_lines :
    {m : ℕ | ∃ s : Finset (ℝ × ℝ), s.card = 28 ∧ GeneralPosition s ∧ (lines s).card = m} =
      Possible := by
  ext m
  constructor
  · rintro ⟨s,n,gp,h⟩
    exact ⟨s,n,gp,(lines_count gp).symm.trans h⟩
  · rintro ⟨s,n,gp,h⟩
    exact ⟨s,n,gp,(lines_count gp).trans h⟩

end
end H28.Local
