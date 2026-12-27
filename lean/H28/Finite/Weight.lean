module

public import H28.Finite.Dense

@[expose] public section

/-! The state-dependent increments pay exactly 2h−R, with h the number
of central events and R the number of occupied central cells. -/
set_option autoImplicit false
namespace H28.Finite.Profile

def centralBits : List Nat := [8,9,10,11,12,13,14,15,32,33,34,35,36,37,38,39]

def marks (m : Nat) : Nat := centralBits.countP (fun j => m.testBit j)
def weight (hs : List Hit) : Nat := 2*mid hs - marks (mask hs)

private theorem count_insert (j m : Nat) (xs : List Nat) (nd : xs.Nodup) :
    xs.countP (fun i => (2^j ||| m).testBit i) =
      xs.countP (fun i => m.testBit i) +
      if j ∈ xs ∧ m.testBit j = false then 1 else 0 := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    obtain ⟨ni,nd⟩ := List.nodup_cons.mp nd
    rw [List.countP_cons, List.countP_cons, ih nd, Nat.testBit_or, Nat.testBit_two_pow]
    by_cases he : j = i
    · subst j
      cases h : m.testBit i <;> simp [ni,h]
    · simp only [List.mem_cons,he,false_or,decide_false,Bool.false_or]
      omega

private theorem mark_bit (h : Hit) (g : 12 ≤ h.g ∧ h.g ≤ 14)
    (i : 0 < h.i ∧ h.i ≤ 8) : h.bit ∈ centralBits ↔ h.g = 13 := by
  unfold Hit.bit
  cases h.second <;> simp [centralBits] <;> omega

private theorem marks_cons (h : Hit) (hs : List Hit) :
    marks (mask (h::hs)) = marks (mask hs) +
    if h.g = 13 ∧ (0 < h.i ∧ h.i ≤ 8) ∧ h ∉ hs then 1 else 0 := by
  rw [mask,Hit.flag]
  split
  next valid =>
    simp only [Hit.three,Bool.and_eq_true,decide_eq_true_eq] at valid
    unfold marks
    rw [count_insert _ _ _ (by decide)]
    have hit := mask_hit (hs:=hs) valid.1 valid.2
    simp [mark_bit _ valid.1 valid.2,← Bool.not_eq_true,hit,valid.2]
  next invalid =>
    have bad : ¬ (h.g = 13 ∧ (0 < h.i ∧ h.i ≤ 8) ∧ h ∉ hs) := by
      simp only [Hit.three,Bool.and_eq_true,decide_eq_true_eq] at invalid
      omega
    simp [bad]

theorem marks_le (hs : List Hit) : marks (mask hs) ≤ mid hs := by
  induction hs with
  | nil => decide
  | cons h hs ih =>
    rw [marks_cons]
    simp only [mid,List.countP_cons,beq_iff_eq] at *
    split <;> split <;> omega

theorem weight_eq (hs : List Hit) : weight hs + marks (mask hs) = 2*mid hs := by
  unfold weight
  have := marks_le hs
  omega

theorem weight_cons (h : Hit) (hs : List Hit) (hi : 0 < h.i ∧ h.i ≤ 8) :
    weight (h::hs) = weight hs + if h.g = 13 then (if h ∈ hs then 2 else 1) else 0 := by
  have h1 := weight_eq (h::hs)
  have h2 := weight_eq hs
  rw [marks_cons] at h1
  simp only [mid,List.countP_cons,beq_iff_eq] at *
  by_cases g : h.g = 13 <;> by_cases u : h ∈ hs <;> simp [g,u,hi] at * <;> omega

def key (c : Col) := (c.second,c.shift)
def Scheduled (cs : List Col) : Prop := (cs.map key).Nodup
instance (cs : List Col) : Decidable (Scheduled cs) := inferInstanceAs (Decidable (cs.map key).Nodup)

def central (c : Col) : Hit := ⟨c.second,13,13-c.shift⟩

/-- When entering a suffix inside an already active column, one more
point is earned if there is a further central hit in that column. -/
def credit (cs : List Col) (seen : Bool) (hs : List Hit) : Nat :=
  match cs with
  | [] => weight hs
  | c::_ => weight hs + if seen = true ∧ central c ∈ hs then 1 else 0

theorem credit_cold (cs : List Col) (hs : List Hit) : credit cs false hs = weight hs := by
  cases cs <;> simp [credit]

theorem credit_skip {cs c v w hs} (sched : Scheduled (c::cs)) (seen : Bool)
    (path : Walk cs v w hs) : credit (c::cs) seen hs = credit cs false hs := by
  have fresh := (List.nodup_cons.mp (show (key c :: cs.map key).Nodup from sched)).1
  have hm : central c ∉ hs := by
    intro hc
    obtain ⟨d,hd,he,hp,_⟩ := path.origin hc
    apply fresh
    apply List.mem_map.mpr
    refine ⟨d,hd,?_⟩
    simp [central,Col.event] at he hp
    simp [key]
    exact ⟨he.1.symm,by omega⟩
  rw [credit_cold]
  simp [credit,hm]

theorem credit_take (cs : List Col) (c : Col) (hs : List Hit)
    (seen : Bool) {i : Nat} (hi : 0 < i ∧ i ≤ 8) :
    credit (c::cs) seen (c.event i :: hs) =
      gain seen (c.event i) + credit (c::cs) (seenAfter seen (c.event i)) hs := by
  simp only [credit, weight_cons (c.event i) hs hi, List.mem_cons, gain,seenAfter]
  by_cases g : (c.event i).g = 13
  · have eq : central c = c.event i := by
      simp [Col.event] at g
      simp [central,Col.event]
      omega
    cases seen <;> by_cases h : c.event i ∈ hs <;> simp [eq,g,h] <;> omega
  · have ne : central c ≠ c.event i := fun e => g (congrArg Hit.g e.symm)
    simp [ne,g]

end H28.Finite.Profile
