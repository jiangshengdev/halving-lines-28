module

public import H28.Finite.Totals

@[expose] public section

/-! Decode the packed first-failure counts into a record of ordinary natural
numbers. There is no possibility of carry between the five fields since
all of them together count exactly 75,136 allocations. -/
set_option autoImplicit false
namespace H28.Finite.Profile

structure Counts where
  equation : Nat
  gate13 : Nat
  gate12 : Nat
  gate14 : Nat
  survivors : Nat
  deriving Repr

namespace Counts

def plus (x y : Counts) : Counts := ⟨x.equation+y.equation,x.gate13+y.gate13,
  x.gate12+y.gate12,x.gate14+y.gate14,x.survivors+y.survivors⟩

def size (x : Counts) := x.equation + x.gate13 + x.gate12 + x.gate14 + x.survivors

def encode (x : Counts) :=
  x.equation + 100000*(x.gate13 + 100000*(x.gate12 + 100000*(x.gate14 + 100000*x.survivors)))

theorem plus_size (x y : Counts) : (plus x y).size = x.size + y.size := by
  simp only [plus,size]; omega

theorem plus_encode (x y : Counts) : (plus x y).encode = x.encode + y.encode := by
  simp only [plus,encode,report]; omega

def collect (f : Nat → Counts) : List Nat → Counts
  | [] => ⟨0,0,0,0,0⟩
  | h::t => plus (f h) (collect f t)

theorem collect_size {f : Nat → Counts} {n : Nat} (count : ∀ i, (f i).size = n)
    (xs : List Nat) : (collect f xs).size = n*xs.length := by
  induction xs with
  | nil => simp [collect,size]
  | cons x xs ih =>
    rw [collect,plus_size,count,ih,List.length_cons,Nat.mul_succ,Nat.add_comm]

theorem collect_encode (f : Nat → Counts) (xs : List Nat) :
    (collect f xs).encode = sumOver (fun x => (f x).encode) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [collect,plus_encode,ih,sumOver]

def single (a b c w x y z : Nat) : Counts :=
  if w + marks x + marks y + marks z != 94 then ⟨1,0,0,0,0⟩
  else if blocked a b c 13 x y z then ⟨0,1,0,0,0⟩
  else if blocked a b c 12 x y z then ⟨0,0,1,0,0⟩
  else if blocked a b c 14 x y z then ⟨0,0,0,1,0⟩
  else ⟨0,0,0,0,1⟩

theorem single_size (a b c w x y z : Nat) : (single a b c w x y z).size = 1 := by
  unfold single
  repeat' first | rfl | split

theorem single_encode (a b c w x y z : Nat) :
    (single a b c w x y z).encode = classify a b c w x y z := by
  unfold single classify
  repeat' first | rfl | split

def product (a b c w : Nat) (xs ys zs : List Nat) :=
  collect (fun x => collect (fun y => collect (single a b c w x y) zs) ys) xs

theorem product_size (a b c w : Nat) (xs ys zs : List Nat) :
    (product a b c w xs ys zs).size = xs.length*ys.length*zs.length := by
  unfold product
  rw [collect_size (fun x => collect_size (fun y => collect_size (single_size a b c w x y) zs) ys),
    Nat.one_mul]
  ac_rfl

theorem product_encode (a b c w : Nat) (xs ys zs : List Nat) :
    (product a b c w xs ys zs).encode = tally a b c w xs ys zs := by
  simp only [product,collect_encode,single_encode,tally,grid]

def all : Counts :=
  plus (plus (plus (plus
    (product 7 9 9 77 P799.band19 P979.band29 P997.band29)
    (product 8 8 9 78 P898.band24 P889.band24 P988.band30))
    (product 8 8 9 77 P898.band24 P889.band24 P988.band29))
    (product 8 8 9 77 P898.band24 P889.band23 P988.band30))
    (product 8 8 9 77 P898.band23 P889.band24 P988.band30)

private theorem unpack {a b x y : Nat} (ha : a < 100000) (hb : b < 100000)
    (c : a + 100000*x = b + 100000*y) : a = b ∧ x = y := by
  have h := congrArg (fun t => t % 100000) c
  simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] at h
  exact ⟨h,by omega⟩

private theorem decode (x : Counts) (s : x.size = 75136)
    (c : x.encode = report 37440 37622 70 4) :
    x = ⟨37440,37622,70,4,0⟩ := by
  cases x
  simp only [size,encode,report] at s c
  have h₀ := unpack (by omega) (by decide) c
  have h₁ := unpack (by omega) (by decide) h₀.2
  have h₂ := unpack (by omega) (by decide) h₁.2
  congr <;> omega

theorem census : all = ⟨37440,37622,70,4,0⟩ := by
  apply decode
  · simp only [all,plus_size,product_size]
    exact allocation_count
  · simp only [all,plus_encode,product_encode]
    exact first_rejections

end Counts
end H28.Finite.Profile
