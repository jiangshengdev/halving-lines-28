module

public import H28.Occupancy

@[expose] public section

/-!
Packed join of three occupancy profiles. One bit per gate and first-side index.
A second-side index j is reflected to i = g - f - j. The stored reflection
and twice the central count are checked independently on every input row.
-/
namespace H28.Join
open H28.Finite H28.Occupancy

def mirrorBit (f m d : Nat) : Bool :=
  let g := 12+d/8
  let i := d%8+1
  let j := g-(f+i)
  decide (1 ≤ j ∧ j ≤ 8 ∧ f+i+j=g) && m.testBit (Hit.bit ⟨true,g,j⟩)

def reflectAux (f m : Nat) : Nat → Nat
  | 0 => 0
  | d+1 => (if mirrorBit f m d then 2^d else 0) ||| reflectAux f m d

def reflect (f m : Nat) := reflectAux f m 24

theorem reflected {f m n d : Nat} :
    (reflectAux f m n).testBit d = true ↔ d < n ∧ mirrorBit f m d = true := by
  induction n with
  | zero => simp [reflectAux]
  | succ n ih =>
    rw [reflectAux,Nat.testBit_or,Bool.or_eq_true,ih]
    by_cases h : mirrorBit f m n = true
    · rw [if_pos h,Nat.testBit_two_pow]
      simp only [decide_eq_true_eq]
      constructor
      · rintro (rfl|⟨l,u⟩)
        · exact ⟨by omega,h⟩
        · exact ⟨by omega,u⟩
      · rintro ⟨l,u⟩
        rcases Nat.eq_or_lt_of_le (show d ≤ n by omega) with rfl|lt
        · exact .inl rfl
        · exact .inr ⟨lt,u⟩
    · simp only [if_neg h,Nat.zero_testBit,Bool.false_eq_true,false_or]
      refine ⟨fun a => ⟨by omega,a.2⟩,fun a => ⟨?_,a.2⟩⟩
      have : n ≠ d := fun e => h (e ▸ a.2)
      omega

theorem avoid_reflect {f : Nat} {l r : List Hit} (a : Avoid f l r) :
    (mask l &&& reflect f (mask r)) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro d
  rw [Nat.zero_testBit,Nat.testBit_and]
  apply Bool.eq_false_iff.mpr
  unfold Ne
  rw [Bool.and_eq_true,reflect,reflected]
  rintro ⟨hl,less,hr⟩
  let g := 12 + d/8
  let i := d%8 + 1
  let j := g-(f+i)
  have good : 12 ≤ g ∧ g ≤ 14 := by unfold g;omega
  have small : 0 < i ∧ i ≤ 8 := by unfold i;omega
  have id : Hit.bit ⟨false,g,i⟩ = d := by
    simp only [Hit.bit,Bool.false_eq_true,if_false,g,i]
    omega
  have x : Hit.mk false g i ∈ l :=
    (mask_hit good small).mp (by rw [id];exact hl)
  unfold mirrorBit at hr
  simp only [Bool.and_eq_true] at hr
  obtain ⟨req,bit⟩ := hr
  obtain ⟨p,q,eq⟩ : 1 ≤ j ∧ j ≤ 8 ∧ f+i+j=g := of_decide_eq_true req
  have y : Hit.mk true g j ∈ r := (mask_hit (h:=⟨true,g,j⟩) good ⟨p,q⟩).mp bit
  exact a _ x _ y rfl rfl good.1 good.2 rfl eq

structure Row where
  bits : Nat
  reflected : Nat
  twice : Nat
  deriving DecidableEq, Repr

def Row.valid (f score : Nat) (r : Row) : Bool :=
  r.reflected == reflect f r.bits && r.twice == score + spread r.bits

def check (f score : Nat) (xs : List Row) : Bool := xs.all (Row.valid f score)

def marks (xs : List Row) := xs.map Row.bits

def Uses (xs : List Row) (hs : List Hit) := mask hs ∈ marks xs

theorem row_of_use {f score : Nat} {xs : List Row} {hs : List Hit}
    (ok : check f score xs = true) (use : Uses xs hs)
    (eq : 2 * mid hs = score + width (mask hs)) :
    ∃ r ∈ xs, r.bits = mask hs ∧ r.reflected = reflect f (mask hs) ∧ r.twice = 2 * mid hs := by
  obtain ⟨r,m,v⟩ := List.mem_map.mp use
  have a : Row.valid f score r = true := List.all_eq_true.mp ok _ m
  simp only [Row.valid,Bool.and_eq_true,beq_iff_eq,v] at a
  rw [width_eq] at eq
  exact ⟨r,m,v,a.1,a.2.trans eq.symm⟩

/-- Base 100000 exceeds the number of triples in the complete join. An
unrejected triple alone costs 100000^4, above every verified checksum. -/
def bad : Nat := 100000000000000000000

def classify (x y z : Row) : Nat :=
  if x.twice+y.twice+z.twice == 94 then
    let v := (x.bits &&& y.reflected) ||| (y.bits &&& z.reflected) ||| (z.bits &&& x.reflected)
    if (v &&& 0xff00) != 0 then 100000
    else if (v &&& 0xff) != 0 then 10000000000
    else if (v &&& 0xff0000) != 0 then 1000000000000000
    else bad
  else 1

def aggregate {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | x::xs => f x + aggregate f xs

def tally (xs ys zs : List Row) :=
  aggregate (fun x => aggregate (fun y => aggregate (classify x y) zs) ys) xs

theorem term_le {α : Type} (f : α → Nat) {xs : List α} {x : α} (m : x ∈ xs) :
    f x ≤ aggregate f xs := by
  induction xs with
  | nil => cases m
  | cons y ys ih =>
    rw [aggregate]
    rcases List.mem_cons.mp m with rfl|m
    · exact Nat.le_add_right _ _
    · exact (ih m).trans (Nat.le_add_left _ _)

theorem tally_rejects {xs ys zs : List Row} (checked : tally xs ys zs < bad)
    {x y z : Row} (hx : x ∈ xs) (hy : y ∈ ys) (hz : z ∈ zs)
    (eq : x.twice+y.twice+z.twice = 94)
    (xy : x.bits &&& y.reflected = 0)
    (yz : y.bits &&& z.reflected = 0)
    (zx : z.bits &&& x.reflected = 0) : False := by
  have c : classify x y z ≤ tally xs ys zs :=
    (term_le (classify x y) hz).trans
      ((term_le (fun y => aggregate (classify x y) zs) hy).trans
        (term_le (fun x => aggregate (fun y => aggregate (classify x y) zs) ys) hx))
  have b : classify x y z = bad := by simp [classify,eq,xy,yz,zx]
  exact Nat.not_le_of_lt checked (b ▸ c)

theorem reject {a b c w x y : Nat} {p q r : List Hit} {xs ys zs : List Row}
    (tables : check b w xs = true ∧ check c x ys = true ∧ check a y zs = true)
    (checked : tally xs ys zs < bad)
    (fp : Uses xs p) (fq : Uses ys q) (fr : Uses zs r)
    (ep : 2 * mid p = w + width (mask p))
    (eq : 2 * mid q = x + width (mask q))
    (er : 2 * mid r = y + width (mask r))
    (tot : mid p + mid q + mid r = 47)
    (aqr : Avoid a q r) (brp : Avoid b r p) (cpq : Avoid c p q) : False := by
  obtain ⟨u,hu,ub,ur,uh⟩ := row_of_use tables.1 fp ep
  obtain ⟨v,hv,vb,vr,vh⟩ := row_of_use tables.2.1 fq eq
  obtain ⟨z,hz,zb,zr,zh⟩ := row_of_use tables.2.2 fr er
  exact tally_rejects checked hu hv hz (by omega)
    (by rw [ub,vr];exact avoid_reflect cpq)
    (by rw [vb,zr];exact avoid_reflect aqr)
    (by rw [zb,ur];exact avoid_reflect brp)

end H28.Join
