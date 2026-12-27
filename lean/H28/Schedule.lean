module

public import H28.Word

@[expose] public section

/-!
A simple schedule only orders the forward pairs. For increasing x,y,z the outer
meeting is strictly between the other two. This local assumption is sufficient
for a genuine adjacent-swap word, even when the times include unused ticks.
-/
namespace H28

structure Schedule {α : Type} (A : α → Prop) where
  base : α → α → Prop
  domain : ∀ {x y}, base x y → A x ∧ A y
  asymm : ∀ {x y}, base x y → ¬base y x
  trans : ∀ {x y z}, base x y → base y z → base x z
  total : ∀ {x y}, A x → A y → x ≠ y → base x y ∨ base y x
  L : Nat
  length : 0 < L
  time : α → α → Nat
  valid : ∀ {x y}, base x y → time x y < L
  inj : ∀ {x y z p}, base x y → base z p → time x y = time z p → x = z ∧ y = p
  between : ∀ {x y z}, base x y → base y z →
    (time x y < time x z ∧ time x z < time y z) ∨
    (time y z < time x z ∧ time x z < time x y)

namespace Schedule
variable {α : Type} {A : α → Prop} (s : Schedule A)
variable {x y z v : α} {t : Nat}

def F (t : Nat) (x y : α) : Prop :=
  (s.base x y ∧ t ≤ s.time x y) ∨ (s.base y x ∧ s.time y x < t)

theorem fwd (h : s.base x y) : s.F t x y ↔ t ≤ s.time x y := by
  exact ⟨fun g => g.elim And.right (fun k => (s.asymm h k.1).elim), fun k => .inl ⟨h, k⟩⟩

theorem rev (h : s.base x y) : s.F t y x ↔ s.time x y < t := by
  exact ⟨fun g => g.elim (fun k => (s.asymm h k.1).elim) And.right, fun k => .inr ⟨h, k⟩⟩

theorem F_domain (h : s.F t x y) : A x ∧ A y :=
  h.elim (fun k => s.domain k.1) (fun k => (s.domain k.1).symm)

theorem F_asymm (h : s.F t x y) : ¬s.F t y x := by
  intro k
  rcases h with ⟨a, b⟩|⟨a, b⟩
  · exact Nat.not_lt_of_ge b ((s.rev a).mp k)
  · exact Nat.not_lt_of_ge ((s.fwd a).mp k) b

theorem F_total (t : Nat) (hx : A x) (hy : A y) (ne : x ≠ y) :
    s.F t x y ∨ s.F t y x := by
  rcases s.total hx hy ne with h|h
  · rw [s.fwd h, s.rev h]; omega
  · rw [s.rev h, s.fwd h]; omega

theorem chain (xy : s.base x y) (yz : s.base y z)
    (h : s.F t x y) (k : s.F t y z) : s.F t x z := by
  rw [s.fwd xy] at h
  rw [s.fwd yz] at k
  rw [s.fwd (s.trans xy yz)]
  rcases s.between xy yz with ⟨_,_⟩|⟨_,_⟩ <;> omega

theorem reverse_chain (xy : s.base x y) (yz : s.base y z)
    (h : s.F t z y) (k : s.F t y x) : s.F t z x := by
  rw [s.rev yz] at h
  rw [s.rev xy] at k
  rw [s.rev (s.trans xy yz)]
  rcases s.between xy yz with ⟨_,_⟩|⟨_,_⟩ <;> omega

theorem F_ne (h : s.F t x y) : x ≠ y := by
  rintro rfl
  exact s.F_asymm h h

theorem F_trans (h : s.F t x y) (k : s.F t y z) : s.F t x z := by
  have ax := (s.F_domain h).1
  have ay := (s.F_domain k).1
  have az := (s.F_domain k).2
  have xz : x ≠ z := by rintro rfl; exact s.F_asymm h k
  refine (s.F_total t ax az xz).resolve_right ?_
  intro q
  rcases s.total ax ay (s.F_ne h) with xy|yx <;>
    rcases s.total ay az (s.F_ne k) with yz|zy
  · exact s.F_asymm q (s.chain xy yz h k)
  · rcases s.total az ax (Ne.symm xz) with zx|xz'
    · exact s.F_asymm k (s.chain zx xy q h)
    · exact s.F_asymm h (s.reverse_chain xz' zy k q)
  · rcases s.total az ax (Ne.symm xz) with zx|xz'
    · exact s.F_asymm h (s.chain yz zx k q)
    · exact s.F_asymm k (s.reverse_chain yx xz' q h)
  · exact s.F_asymm q (s.reverse_chain zy yx h k)

def R (t : Nat) (x y : α) : Prop :=
  if t < s.L then s.F t x y else R (t-s.L) y x
termination_by t
decreasing_by have := s.length; omega

theorem opposite (t : Nat) (x y : α) : s.R (t+s.L) x y ↔ s.R t y x := by
  rw [R, if_neg (show ¬t+s.L < s.L by omega), Nat.add_sub_cancel]

theorem first_half (ht : t ≤ s.L) (x y : α) : s.R t x y ↔ s.F t x y := by
  by_cases h : t < s.L
  · rw [R, if_pos h]
  have endpt : t = s.L := by omega
  rw [endpt, R, if_neg (Nat.lt_irrefl _), Nat.sub_self, R, if_pos s.length]
  constructor
  · rintro (⟨a,_⟩|⟨_,b⟩)
    · exact (s.rev a).mpr (s.valid a)
    · omega
  · rintro (⟨a,b⟩|⟨a,_⟩)
    · exact (Nat.not_lt_of_ge b (s.valid a)).elim
    · exact (s.fwd a).mpr (Nat.zero_le _)

theorem R_domain (h : s.R t x y) : A x ∧ A y := by
  induction t using Nat.strongRecOn generalizing x y with
  | ind t ih =>
    rw [R] at h
    split at h
    · exact s.F_domain h
    · have := s.length
      exact (ih (t-s.L) (by omega) h).symm

theorem R_asymm (h : s.R t x y) : ¬s.R t y x := by
  induction t using Nat.strongRecOn generalizing x y with
  | ind t ih =>
    rw [R] at h ⊢
    split at h <;> rename_i e
    · rw [if_pos e]; exact s.F_asymm h
    · rw [if_neg e]; have := s.length; exact ih (t-s.L) (by omega) h

theorem R_total (t : Nat) (hx : A x) (hy : A y) (hne : x ≠ y) :
    s.R t x y ∨ s.R t y x := by
  induction t using Nat.strongRecOn generalizing x y with
  | ind t ih =>
    by_cases e : t < s.L
    · rw [s.first_half (Nat.le_of_lt e), s.first_half (Nat.le_of_lt e)]
      exact s.F_total t hx hy hne
    · obtain ⟨u, e'⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt e)
      rw [e', Nat.add_comm s.L u, s.opposite, s.opposite]
      have := s.length
      exact ih u (by omega) hy hx (Ne.symm hne)

theorem R_trans (h : s.R t x y) (k : s.R t y z) : s.R t x z := by
  induction t using Nat.strongRecOn generalizing x y z with
  | ind t ih =>
    rw [R] at h k ⊢
    by_cases e : t < s.L
    · simp only [if_pos e] at h k ⊢
      exact s.F_trans h k
    · simp only [if_neg e] at h k ⊢
      have := s.length
      exact ih (t-s.L) (by omega) k h

theorem switch_first (ht : t < s.L) :
    Switch s.R t x y ↔ s.base x y ∧ s.time x y = t := by
  unfold Switch
  rw [s.first_half (Nat.le_of_lt ht), s.first_half ht]
  constructor
  · rintro ⟨⟨a, b⟩|⟨a, b⟩, k⟩
    · rw [s.rev a] at k
      exact ⟨a, by omega⟩
    · rw [s.fwd a] at k
      omega
  · rintro ⟨h, e⟩
    rw [s.fwd h, s.rev h, e]
    omega

theorem switch_opposite (t : Nat) (x y : α) :
    Switch s.R (t+s.L) x y ↔ Switch s.R t y x := by
  unfold Switch
  rw [show t+s.L+1=t+1+s.L by omega, s.opposite, s.opposite]

theorem unique (h : Switch s.R t x y) (k : Switch s.R t z v) :
    x = z ∧ y = v := by
  induction t using Nat.strongRecOn generalizing x y z v with
  | ind t ih =>
    by_cases e : t < s.L
    · rw [s.switch_first e] at h k
      exact s.inj h.1 k.1 (h.2.trans k.2.symm)
    · have := s.length
      obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt e)
      rw [Nat.add_comm s.L u, s.switch_opposite] at h k
      exact (ih u (by omega) h k).symm

theorem reduce {u : Nat} (lt : t < u) (small : u < t+s.L)
    (h : Switch s.R t x y) (k : Switch s.R u y x) : False := by
  induction t using Nat.strongRecOn generalizing u x y with
  | ind t ih =>
    by_cases e : t < s.L
    · rw [s.switch_first e] at h
      by_cases f : u < s.L
      · rw [s.switch_first f] at k
        exact s.asymm h.1 k.1
      · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt f)
        rw [Nat.add_comm s.L j, s.switch_opposite, s.switch_first (show j < s.L by omega)] at k
        have := h.2.symm.trans k.2
        omega
    · obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt e)
      obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (show s.L ≤ u by omega)
      rw [hi, Nat.add_comm s.L i, s.switch_opposite] at h
      rw [hj, Nat.add_comm s.L j, s.switch_opposite] at k
      have := s.length
      exact ih i (by omega) (u := j) (by omega) (by omega) h k

def word : Word A where
  L := s.L
  length := s.length
  R := s.R
  domain := s.R_domain
  asymm := s.R_asymm
  trans := s.R_trans
  total t _ _ hx hy ne := s.R_total t hx hy ne
  antipode := s.opposite
  single := s.unique
  reduced h k g := s.reduce h k g

theorem event (h : s.base x y) : s.word.step (s.time x y) x y :=
  (s.switch_first (s.valid h)).mpr ⟨h, rfl⟩

end Schedule
end H28
