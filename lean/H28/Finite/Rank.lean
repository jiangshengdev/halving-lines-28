module

public import H28.Finite.Model
public import H28.Finite.Bytes

@[expose] public section

/-!
Lehmer ranks give the same adjacent-swap offsets on periodically repeating
sets of ranks. We only need the forward implication from a real swap.
No enumeration assumption about a supplied list of permutations is used.
-/
set_option autoImplicit false
namespace H28.Finite.Rank
open Bytes

def fact : Nat → Nat
  | 0 => 1
  | n+1 => fact n * (n+1)

theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => exact Nat.mul_pos ih (Nat.succ_pos n)

def less (x : Nat) (w : List Nat) : Nat := w.countP (fun z => decide (z < x))

def rank : List Nat → Nat
  | [] => 0
  | x::w => fact w.length * less x w + rank w

theorem rank_lt (w : List Nat) : rank w < fact w.length := by
  induction w with
  | nil => exact Nat.zero_lt_one
  | cons x w ih =>
    have h : less x w ≤ w.length := List.countP_le_length
    rw [rank, List.length_cons, fact, Nat.mul_succ]
    exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_left _ h) ih

private theorem less_le {x y : Nat} (h : x < y) (w : List Nat) : less x w ≤ less y w := by
  induction w with
  | nil => exact Nat.le_refl _
  | cons z w ih =>
    simp only [less, List.countP_cons, decide_eq_true_eq] at *
    split <;> split <;> omega

private theorem fact_dvd (n m : Nat) : fact m ∣ fact (n+m) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_add, fact]
    exact Nat.dvd_mul_right_of_dvd ih _

private theorem rank_prefix (l : List Nat) {v w : List Nat} (h : v.Perm w) :
    ∃ q, rank (l++v) = fact v.length*q + rank v ∧
         rank (l++w) = fact v.length*q + rank w := by
  induction l with
  | nil => exact ⟨0, by simp, by simp⟩
  | cons a l ih =>
    obtain ⟨q,hv,hw⟩ := ih
    obtain ⟨b,hb⟩ := fact_dvd l.length v.length
    have he : less a (l++v) = less a (l++w) := List.Perm.countP_eq _ (h.append_left l)
    refine ⟨b*less a (l++v)+q, ?_, ?_⟩
    · rw [List.cons_append,rank,hv,List.length_append,hb,Nat.mul_add,Nat.mul_assoc,
        Nat.add_assoc]
    · rw [List.cons_append,rank,hw,List.length_append,← h.length_eq,hb,← he,
        Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]

/-- t is the number of positions to the right of the local gate. -/
def base (t : Nat) := fact (t-1)
def stride (t : Nat) := base t * (t+1)
def period (t : Nat) := stride t * t
def jump (t u : Nat) := base t * (t + (t-1)*u)

def gap (t r : Nat) := (r % stride t) / base t
def openAt (t r : Nat) : Bool := decide ((r % period t) / stride t + gap t r < t)

/-- For fixed `t,u` this is a bit mask with 255 in active bytes and
zero elsewhere. Only the inclusion of legal sources is required. -/
def select (n t u : Nat) : Nat :=
  let b := fill (base t) 255 <<< (8*(base t*u))
  let s := tile (stride t) (t-u) b
  tile (period t) (n / period t + 1) s &&& fill n 255

private theorem rank_form {v w : List Nat} {i : Nat} (h : Asc v i w) :
    let t := v.length-i
    ∃ q p u d, p+u < t ∧ d < base t ∧
      rank v = period t*q + (stride t*p + (base t*u+d)) ∧
      rank w = rank v + jump t u := by
  cases h with
  | @mk l r x y lt =>
    have ht : (l ++ x::y::r).length - (l.length+1) = r.length+1 := by
      simp only [List.length_append,List.length_cons]; omega
    simp only [ht]
    obtain ⟨q,hv,hw⟩ := rank_prefix l (List.Perm.swap y x r)
    have hx : less x (y::r) = less x r := by
      simp [less,List.countP_cons, Nat.not_lt.mpr (Nat.le_of_lt lt)]
    have hy : less y (x::r) = less y r + 1 := by simp [less,List.countP_cons,lt]
    obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le (less_le lt r)
    refine ⟨q,less x r,u,rank r,?_,rank_lt r,?_,?_⟩
    · rw [← hu]
      exact Nat.lt_succ_of_le List.countP_le_length
    · rw [hv]
      simp only [rank,hx,hu]
      simp only [List.length_cons, period,stride,base,Nat.add_sub_cancel,fact,
        Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul]
      ac_rfl
    · rw [hv,hw]
      simp only [rank,hx,hy,hu]
      simp only [List.length_cons,jump,base,Nat.add_sub_cancel,fact,
        Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul]
      ac_rfl

private theorem digit_bound {a u d t : Nat} (hd : d < a) (hu : u < t) :
    a*u + d < a*t := by
  have h := Nat.mul_le_mul_left a hu
  rw [Nat.mul_succ] at h
  omega

/-- A legal local step is covered by the simultaneous comparisons, and
the scalar formula for the sparse part selects exactly its offset. -/
theorem move {v w : List Nat} {i k : Nat} (h : Asc v i w) (hk : v.length = k) :
    let t := k-i
    let r := rank v
    openAt t r = true ∧ gap t r < t ∧
    get (select (fact k) t (gap t r)) r = 255 ∧
    rank w = r + jump t (gap t r) := by
  subst k
  obtain ⟨q,p,u,d,hu,hd,hr,hw⟩ := rank_form h
  let t := v.length-i
  have hd' : base t*u+d < stride t := digit_bound hd (by unfold t; omega)
  have hs : stride t*p+(base t*u+d) < period t := digit_bound hd' (by unfold t; omega)
  have hp : 0 < period t := by omega
  have hb : 0 < base t := fact_pos _
  have hf : 0 < stride t := by omega
  have hr₁ : rank v % period t = stride t*p + (base t*u+d) := by
    rw [hr,Nat.add_comm, Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hs]
  have hr₂ : rank v % stride t = base t*u+d := by
    rw [← Nat.mod_mod_of_dvd (rank v) (show stride t ∣ period t from Nat.dvd_mul_right _ _),
      hr₁,Nat.add_comm,Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd']
  have hg : gap t (rank v) = u := by
    rw [gap,hr₂,Nat.mul_add_div hb,Nat.div_eq_of_lt hd,Nat.add_zero]
  have hq : q < fact v.length / period t + 1 := by
    apply Nat.lt_succ_of_le
    rw [Nat.le_div_iff_mul_le hp, Nat.mul_comm]
    have hlt := rank_lt v
    rw [hr] at hlt
    exact Nat.le_trans (Nat.le_add_right ..) (Nat.le_of_lt hlt)
  change openAt t (rank v) = true ∧ gap t (rank v) < t ∧
    get (select (fact v.length) t (gap t (rank v))) (rank v) = 255 ∧
    rank w = rank v + jump t (gap t (rank v))
  rw [hg]
  refine ⟨?_, by unfold t; omega, ?_, hw⟩
  · rw [openAt,hr₁,Nat.mul_add_div hf,Nat.div_eq_of_lt hd',Nat.add_zero,hg]
    exact decide_eq_true hu
  · unfold select
    rw [get_fill_255 (rank_lt v), hr,get_tile hq hs,
      get_tile (show p < t-u by unfold t; omega) hd',get_shl,get_fill hd (by decide)]

end H28.Finite.Rank
