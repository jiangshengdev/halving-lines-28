module

public import Mathlib.Data.Finset.Basic
public import H28.Window

@[expose] public section

/-! The labels permanently in a prefix. Consecutive of the three arcs meet at
opposite states, so no two of their permanent sets have a label in common. -/
namespace H28.Word

open Finset
noncomputable section
open scoped Classical
variable {α : Type} {s : Finset α} (w : Sweep s)
variable {k a b t : Nat} {x y : α}

def stay (k a b : Nat) := s.filter fun z => ∀ u, a ≤ u → u ≤ b → w.rank u z < k

@[simp] theorem mem_stay :
    x ∈ w.stay k a b ↔ x ∈ s ∧ ∀ u, a ≤ u → u ≤ b → w.rank u x < k := mem_filter

theorem stay_sub (k a b : Nat) : w.stay k a b ⊆ s := filter_subset _ _

theorem stay_start (a : Nat) (hk : k ≤ s.card) : (w.stay k a a).card = k := by
  have eq : w.stay k a a = s.filter (fun z => w.rank a z < k) := by
    ext x
    rw [w.mem_stay, mem_filter]
    exact and_congr_right' ⟨fun h => h a le_rfl le_rfl,
      fun h u l r => (le_antisymm l r) ▸ h⟩
  rw [eq, w.prefix_card a k hk]

theorem lost (hx : x ∈ w.stay k a t) (atime : a ≤ t) (gone : x ∉ w.stay k a (t+1)) :
    ∃ y, w.step t x y ∧ w.rank t y = k := by
  obtain ⟨hs,h⟩ := w.mem_stay.mp hx
  have pre := h t atime le_rfl
  have post : k ≤ w.rank (t+1) x := by
    apply Nat.le_of_not_lt
    intro low
    apply gone
    refine w.mem_stay.mpr ⟨hs, ?_⟩
    intro u l r
    rcases Nat.eq_or_lt_of_le r with rfl|r
    · exact low
    · exact h u l (by omega)
  obtain ⟨y,ev⟩ := w.rising_step hs t (by omega)
  obtain ⟨hy,hx',_⟩ := w.exchange ev
  exact ⟨y,ev,by omega⟩

theorem stay_step (k : Nat) (atime : a ≤ t) :
    (w.stay k a t).card ≤ (w.stay k a (t+1)).card + w.gate k t := by
  by_cases sub : w.stay k a t ⊆ w.stay k a (t+1)
  · exact (card_le_card sub).trans (Nat.le_add_right _ _)
  obtain ⟨x,hx,gone⟩ := not_subset.mp sub
  obtain ⟨y,ev,e⟩ := w.lost hx atime gone
  have incl : w.stay k a t ⊆ insert x (w.stay k a (t+1)) := by
    intro z hz
    by_cases hz' : z ∈ w.stay k a (t+1)
    · exact mem_insert_of_mem hz'
    obtain ⟨u,h,_⟩ := w.lost hz atime hz'
    exact mem_insert.mpr (.inl (w.single h ev).1)
  have card := card_le_card incl
  rw [card_insert_of_notMem gone] at card
  unfold gate
  rw [w.event_of_step ev, hit_yes e]
  exact card

theorem stay_count (ab : a ≤ b) (hk : k ≤ s.card) :
    k ≤ (w.stay k a b).card + span a b (w.gate k) := by
  have h := span.deficit (h:=fun t => (w.stay k a t).card) (f:=w.gate k)
    ab (fun _ l _ => w.stay_step k l)
  simpa only [w.stay_start a hk] using h

theorem stay_disjoint {c d : Nat} (hk : 2*k ≤ s.card)
    (atime : a ≤ t) (tb : t ≤ b) (ct : c ≤ t+w.L) (td : t+w.L ≤ d) :
    Disjoint (w.stay k a b) (w.stay k c d) := by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨hs,h⟩ := w.mem_stay.mp hx
  have := h t atime tb
  have := (w.mem_stay.mp hy).2 (t+w.L) ct td
  have := w.rank_mirror hs t
  omega

variable (W : Window w.L)

def stay₀ (k : Nat) := w.stay k W.a W.b
def stay₁ (k : Nat) := w.stay k (W.b+w.L) (W.c+w.L)
def stay₂ (k : Nat) := w.stay k W.c (W.a+w.L)

theorem disjoint_stays (hk : 2*k ≤ s.card) :
    Disjoint (w.stay₀ W k) (w.stay₁ W k) ∧ Disjoint (w.stay₀ W k) (w.stay₂ W k) ∧
    Disjoint (w.stay₁ W k) (w.stay₂ W k) :=
  ⟨w.stay_disjoint hk W.ab le_rfl le_rfl (Nat.add_le_add_right W.bc _),
   w.stay_disjoint hk le_rfl W.ab W.ca le_rfl,
   (w.stay_disjoint hk le_rfl W.ca (Nat.add_le_add_right W.bc _) le_rfl).symm⟩

theorem stay_budget (hk : 2*k ≤ s.card) :
    3*k ≤ (w.stay₀ W k).card + (w.stay₁ W k).card + (w.stay₂ W k).card + w.gates W k ∧
    (w.stay₀ W k).card + (w.stay₁ W k).card + (w.stay₂ W k).card ≤ s.card := by
  constructor
  · have fit : k ≤ s.card := by omega
    have := w.stay_count W.ab fit
    have := w.stay_count (Nat.add_le_add_right W.bc w.L) fit
    have := w.stay_count W.ca fit
    unfold stay₀ stay₁ stay₂ gates Window.sum
    omega
  · obtain ⟨x,y,z⟩ := w.disjoint_stays W hk
    rw [← card_union_of_disjoint x, ← card_union_of_disjoint (disjoint_union_left.mpr ⟨y,z⟩)]
    exact card_le_card (union_subset (union_subset (w.stay_sub _ _ _) (w.stay_sub _ _ _))
      (w.stay_sub _ _ _))

theorem gate_lower (hk : 2*k ≤ s.card) : 3*k ≤ s.card + w.gates W k := by
  obtain ⟨lo,hi⟩ := w.stay_budget W hk
  omega

end
end H28.Word
