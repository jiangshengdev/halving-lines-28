module

public import H28.Finite.Weight

@[expose] public section

/-! Local indices i and j collide on a gate g exactly when i+j+f=g.
For gate 13 the combined number of occupied cells is at most 14−f. -/
set_option autoImplicit false
namespace H28.Finite.Profile

def face (s : Bool) (g m : Nat) :=
  (m >>> ((if s then 24 else 0) + 8*(g-12))) &&& 255

def pop (v : Nat) := [0,1,2,3,4,5,6,7].countP (fun j => v.testBit j)

def meet (d x y : Nat) : Bool :=
  (List.range (d-1)).any fun j => x.testBit j && y.testBit (d-2-j)

def pair (f g u v : Nat) := meet (g-f) (face false g u) (face true g v)

theorem face_bit (s : Bool) (g m j : Nat) :
    (face s g m).testBit j =
    (m.testBit ((if s then 24 else 0) + 8*(g-12) + j) && decide (j < 8)) := by
  rw [face, Nat.testBit_and, Nat.testBit_shiftRight]
  exact congrArg _ (Nat.testBit_two_pow_sub_one 8 j)

theorem marks_split (m : Nat) :
    marks m = pop (face false 13 m) + pop (face true 13 m) := by
  simp [marks, centralBits,pop,List.countP_cons,face_bit]
  <;> omega

theorem face_hit {s : Bool} {g j : Nat} {hs : List Hit}
    (hg : 12 ≤ g ∧ g ≤ 14) (h : (face s g (mask hs)).testBit j = true) :
    (⟨s,g,j+1⟩ : Hit) ∈ hs := by
  rw [face_bit,Bool.and_eq_true,decide_eq_true_eq] at h
  apply (mask_hit (h:=⟨s,g,j+1⟩) hg (by simp; omega)).mp
  exact h.1

theorem avoided {f g : Nat} {l r : List Hit} (av : Avoid f l r)
    (hg : 12 ≤ g ∧ g ≤ 14) : pair f g (mask l) (mask r) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨j,hj,hits⟩ := List.any_eq_true.mp h
  have hj' := List.mem_range.mp hj
  have eq := Bool.and_eq_true_iff.mp hits
  have hu := face_hit hg eq.1
  have hv := face_hit hg eq.2
  have z := av _ hu _ hv rfl rfl hg.1 hg.2 rfl
  simp only at z
  omega

private theorem shift_le {k a b : Nat} {c : Col} (hc : c ∈ columns k a b none 0) :
    (if c.second then b else a) ≤ c.shift := by
  simp only [columns,List.mem_append, List.mem_reverse,side,List.mem_map] at hc
  rcases hc with ⟨e,_,rfl⟩|⟨e,_,rfl⟩ <;> simp

theorem face_lt {k a b hs} (h : Projection k a b none 0 hs) (s : Bool) :
    face s 13 (mask hs) < 2^(13-(if s then b else a)) := by
  apply Nat.lt_pow_two_of_testBit
  intro j hj
  apply Bool.eq_false_iff.mpr
  intro hbit
  have mem := face_hit (by decide : 12 ≤ 13 ∧ 13 ≤ 14) hbit
  obtain ⟨c,hc,he,_,_⟩ := Walk.origin h mem
  have hle := shift_le hc
  simp [Col.event] at he
  rw [he.1] at hj
  omega

def room (d : Nat) : Bool :=
  (List.range (2^d)).all fun x => (List.range (2^d)).all fun y =>
    meet d x y || decide (pop x + pop y ≤ d + 1)

set_option maxHeartbeats 0 in
private theorem room4 : room 4 = true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem room5 : room 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem room6 : room 6 = true := by decide +kernel

theorem room_at {d : Nat} (hd : 4 ≤ d ∧ d ≤ 6) : room d = true := by
  rcases (show d = 4 ∨ d = 5 ∨ d = 6 by omega) with rfl|rfl|rfl
  · exact room4
  · exact room5
  · exact room6

theorem cell_budget {k l f a b hs js}
    (h : Projection k f a none 0 hs) (j : Projection l b f none 0 js)
    (hf : 7 ≤ f ∧ f ≤ 9) (av : Avoid f hs js) :
    pop (face false 13 (mask hs)) + pop (face true 13 (mask js)) ≤ 14-f := by
  have hr := room_at (d:=13-f) (by omega)
  have x := face_lt h false
  have y := face_lt j true
  have ok := List.all_eq_true.mp (List.all_eq_true.mp hr _ (List.mem_range.mpr x)) _
    (List.mem_range.mpr y)
  have ne := avoided av (show 12 ≤ 13 ∧ 13 ≤ 14 by decide)
  unfold pair at ne
  rw [ne,Bool.false_or,decide_eq_true_eq] at ok
  omega

theorem high {k₀ k₁ k₂ : Nat} {p₀ p₁ p₂ : List Hit}
    (hs : k₀+k₁+k₂ = 25)
    (s₀ : 7 ≤ k₀ ∧ k₀ ≤ 9) (s₁ : 7 ≤ k₁ ∧ k₁ ≤ 9) (s₂ : 7 ≤ k₂ ∧ k₂ ≤ 9)
    (h₀ : Projection k₀ k₂ k₁ none 0 p₀)
    (h₁ : Projection k₁ k₀ k₂ none 0 p₁)
    (h₂ : Projection k₂ k₁ k₀ none 0 p₂)
    (n : mid p₀ + mid p₁ + mid p₂ = 47)
    (a₀ : Avoid k₀ p₁ p₂) (a₁ : Avoid k₁ p₂ p₀) (a₂ : Avoid k₂ p₀ p₁) :
    77 ≤ weight p₀ + weight p₁ + weight p₂ := by
  have c₀ := cell_budget h₁ h₂ s₀ a₀
  have c₁ := cell_budget h₂ h₀ s₁ a₁
  have c₂ := cell_budget h₀ h₁ s₂ a₂
  have w₀ := weight_eq p₀
  have w₁ := weight_eq p₁
  have w₂ := weight_eq p₂
  rw [marks_split] at w₀ w₁ w₂
  omega

end H28.Finite.Profile
