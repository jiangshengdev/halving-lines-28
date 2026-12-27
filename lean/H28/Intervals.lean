module

public import H28.Span

@[expose] public section

namespace H28.span
variable {a b c n : Nat} {f g h : Nat → Nat}

theorem to_zero (ab : a ≤ b) (f : Nat → Nat) :
    span a b f = span 0 (b-a) (fun t => f (a+t)) := by
  have eq := shift (Nat.zero_le (b-a)) a f
  rw [Nat.zero_add,Nat.sub_add_cancel ab] at eq
  exact eq.trans (ext (Nat.zero_le _) fun _ _ _ => by rw [Nat.add_comm])

theorem reverse (n : Nat) (f g : Nat → Nat) (eq : ∀ t, t < n → f t = g (n-1-t)) :
    span 0 n f = span 0 n g := by
  induction n generalizing g with
  | zero => simp
  | succ n ih =>
    have h := ih (fun t => g (t+1)) (fun t l => by rw [eq t (by omega),
      show n+1-1-t=n-1-t+1 by omega])
    rw [← shift (Nat.zero_le _),Nat.zero_add] at h
    rw [succ (Nat.zero_le n),h,eq n (by omega),show n+1-1-n=0 by omega,Nat.add_comm]
    have k := join (Nat.zero_le 1) (show 1 ≤ n+1 by omega) g
    rw [one] at k
    exact k

theorem sub (ab : a ≤ b) (bc : b ≤ c) (f : Nat → Nat) : span a b f ≤ span a c f := by
  have := join ab bc f
  omega

theorem lower (ab : a ≤ b) (bc : b < c) (f : Nat → Nat) : f b ≤ span a c f := by
  have := sub ab (show b ≤ c by omega) f
  have := sub (show a ≤ b+1 by omega) bc f
  rw [succ ab] at this
  omega

theorem positive_iff (ab : a ≤ b) : 0 < span a b f ↔ ∃ t, a ≤ t ∧ t < b ∧ 0 < f t := by
  constructor
  · intro pos
    apply Classical.byContradiction
    intro none
    exact (Nat.ne_of_gt pos) (zero ab fun t l r =>
      Nat.eq_zero_of_not_pos fun h => none ⟨t,l,r,h⟩)
  · rintro ⟨t,l,r,p⟩
    exact Nat.lt_of_lt_of_le p (lower l r f)

theorem transfer (ab : a ≤ b) (change : ∀ t, a ≤ t → t < b → h t = h (t+1) + f t) :
    h a = h b + span a b f := by
  refine along ab (fun t => h a = h t + span a t f) (by simp) ?_
  intro t lo hi ih
  rw [succ lo, ih, change t lo hi]
  omega

theorem sandwich (ab : a ≤ b) (change : ∀ t, a ≤ t → t < b → h t + f t ≤ h (t+1)) :
    h a + span a b f ≤ h b := by
  refine along ab (fun t => h a + span a t f ≤ h t) (by simp) ?_
  intro t lo hi ih
  rw [succ lo]
  have := change t lo hi
  omega

end H28.span
