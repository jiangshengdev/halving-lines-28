module

public import Std

@[expose] public section

/-! Digitwise comparisons checked by the kernel using arbitrary-precision naturals.
Each digit occupies one byte. A certificate can choose its own potential, but
every comparison certified by `leB` also holds on the individual digits. -/
set_option autoImplicit false
namespace H28.Finite.Bytes

/-- The r-th byte (least significant first). -/
def get (v r : Nat) : Nat := (v >>> (8*r)) &&& 255

theorem get_eq (v r : Nat) : get v r = v / 256^r % 256 := by
  unfold get
  rw [Nat.shiftRight_eq_div_pow, Nat.pow_mul]
  exact Nat.and_two_pow_sub_one_eq_mod _ 8

@[simp] theorem get_zero (v : Nat) : get v 0 = v % 256 := by simp [get_eq]

theorem get_succ (v r : Nat) : get v (r+1) = get (v / 256) r := by
  simp only [get_eq, Nat.pow_succ, Nat.div_div_eq_div_mul, Nat.mul_comm]

theorem get_lt (v r : Nat) : get v r < 256 := by
  rw [get_eq]; exact Nat.mod_lt _ (by decide)

theorem get_and (x y r : Nat) : get (x &&& y) r = get x r &&& get y r := by
  rw [get_eq, get_eq, get_eq]
  change (x &&& y) / (2^8)^r % 2^8 = _
  rw [← Nat.pow_mul, Nat.and_div_two_pow, Nat.and_mod_two_pow, Nat.pow_mul]

theorem get_and_all (v : Nat) (h : v < 256) : v &&& 255 = v :=
  Nat.and_two_pow_sub_one_of_lt_two_pow (n := 8) h

theorem get_shr (v d r : Nat) : get (v >>> (8*d)) r = get v (r+d) := by
  simp only [get_eq, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, Nat.pow_mul,
    Nat.pow_add]
  rw [Nat.mul_comm]

theorem get_shl (v d r : Nat) : get (v <<< (8*d)) (d+r) = get v r := by
  simp only [get_eq, Nat.shiftLeft_eq, Nat.pow_mul, Nat.pow_add]
  rw [← Nat.div_div_eq_div_mul]
  change (v * 256^d) / 256^d / _ % _ = _
  rw [Nat.mul_div_cancel _ (Nat.pow_pos (by decide))]

theorem get_cons (head tail r : Nat) (h : head < 256) :
    get (head + 256*tail) (r+1) = get tail r := by
  rw [get_succ, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt h, Nat.zero_add]

theorem get_add {x y r : Nat}
    (h : ∀ i, i < r → get x i + get y i < 256) :
    get (x+y) r = (get x r + get y r) % 256 := by
  induction r generalizing x y with
  | zero => simp only [get_zero]; exact Nat.add_mod x y 256
  | succ r ih =>
    have h₀ := h 0 (Nat.zero_lt_succ r)
    simp only [get_zero] at h₀
    rw [get_succ, Nat.add_div (by decide : 0 < 256), if_neg (Nat.not_le.mpr h₀),
      Nat.add_zero, get_succ, get_succ]
    apply ih
    intro i hi
    rw [← get_succ, ← get_succ]
    exact h (i+1) (Nat.succ_lt_succ hi)

/-- Repeat the low block by doubling. This avoids long division on
multi-megabit numerals in independent kernel implementations. -/
def spread (p b n : Nat) : Nat :=
  if _h : n = 0 then 0 else
    let half := spread p b (n/2)
    let both := half + (half <<< (8 * (p * (n/2))))
    if n % 2 = 0 then both else b + (both <<< (8*p))
termination_by n
decreasing_by omega

private def copies (p b : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => b + 256^p * copies p b n

private theorem copies_add (p b n m : Nat) :
    copies p b (n+m) = copies p b n + 256^(p*n) * copies p b m := by
  induction n with
  | zero => simp [copies]
  | succ n ih =>
    rw [Nat.succ_add, copies, copies, ih, Nat.mul_add, Nat.add_assoc, Nat.mul_succ,
      Nat.add_comm (p*n) p, Nat.pow_add, Nat.mul_assoc]

private theorem shl_bytes (b p : Nat) : b <<< (8*p) = 256^p * b := by
  rw [Nat.shiftLeft_eq, Nat.pow_mul, Nat.mul_comm]

private theorem spread_eq (p b n : Nat) : spread p b n = copies p b n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [spread]
    split
    · subst n; rfl
    · dsimp only
      rw [ih (n/2) (by omega), shl_bytes, ← copies_add]
      split
      · exact congrArg (copies p b) (by omega)
      · rw [shl_bytes]
        exact (congrArg (copies p b) (show n/2+n/2+1 = n by omega))

/-- Repeat a block of `p` bytes `n` times. Extra high digits are ignored. -/
def tile (p n block : Nat) : Nat :=
  spread p (block &&& (2^(8*p)-1)) n

theorem tile_succ (p n b : Nat) (_hp : 0 < p) :
    tile p (n+1) b = b % 256^p + 256^p * tile p n b := by
  unfold tile
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.pow_mul, spread_eq, spread_eq, copies]

theorem get_mod {p r : Nat} (b : Nat) (h : r < p) :
    get (b % 256^p) r = get b r := by
  induction r generalizing b p with
  | zero =>
    rw [get_zero, get_zero]
    cases p with
    | zero => omega
    | succ p => rw [Nat.pow_succ]; exact Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left _ _)
  | succ r ih =>
    cases p with
    | zero => omega
    | succ p =>
      rw [get_succ, get_succ, Nat.pow_succ, Nat.mul_comm, Nat.mod_mul_right_div_self]
      exact ih _ (by omega)

theorem get_tile {p n q r b : Nat} (hq : q < n) (hr : r < p) :
    get (tile p n b) (p*q+r) = get b r := by
  have hp : 0 < p := by omega
  induction q generalizing n with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      rw [Nat.mul_zero, Nat.zero_add, tile_succ _ _ _ hp]
      rw [← get_mod (b % 256^p + _) hr, Nat.add_mul_mod_self_left, Nat.mod_mod, get_mod b hr]
  | succ q ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [Nat.mul_succ, Nat.add_comm (p*q), Nat.add_assoc, tile_succ _ _ _ hp]
      suffices ht : get (b % 256^p + 256^p * tile p n b) (p + (p*q+r)) =
          get (tile p n b) (p*q+r) from ht.trans (ih (Nat.lt_of_succ_lt_succ hq))
      rw [get_eq, Nat.pow_add, ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),
        Nat.div_eq_of_lt (Nat.mod_lt _ (Nat.pow_pos (by decide))), Nat.zero_add, get_eq]

def fill (n b : Nat) : Nat := tile 1 n b

theorem get_fill {n r b : Nat} (hr : r < n) (hb : b < 256) :
    get (fill n b) r = b := by
  have h := get_tile (p:=1) (q:=r) (r:=0) (b:=b) hr (by decide)
  simpa [fill, Nat.mod_eq_of_lt hb] using h

theorem get_fill_255 {n r v : Nat} (hr : r < n) :
    get (v &&& fill n 255) r = get v r := by
  rw [get_and, get_fill hr (by decide), get_and_all _ (get_lt ..)]

theorem get_small {n r v : Nat} (hr : r < n) :
    get (v &&& fill n 63) r < 64 := by
  rw [get_and, get_fill hr (by decide)]
  exact Nat.lt_succ_of_le Nat.and_le_right

/-- The high bit of each byte of the difference is reserved as a guard.
The equality reconstructs the whole right operand from the left plus
a digitwise nonnegative witness smaller than 128. -/
def leB (n x c y : Nat) : Bool :=
  let a := x+c
  a + ((y-a) &&& fill n 127) == y

theorem leB_sound {n x c y r : Nat} (ok : leB n x c y = true)
    (hr : r < n) (hx : ∀ i, i < n → get x i < 64)
    (hc : ∀ i, i < n → get c i < 64) :
    get x r + get c r ≤ get y r := by
  let z := (y-(x+c)) &&& fill n 127
  have e : x+c+z = y := by simpa [leB,z] using ok
  have hz (i : Nat) (hi : i < n) : get z i < 128 := by
    unfold z
    rw [get_and, get_fill hi (by decide)]
    exact Nat.lt_succ_of_le Nat.and_le_right
  have hxc (i : Nat) (hi : i < n) : get x i + get c i < 128 :=
    Nat.add_lt_add (hx i hi) (hc i hi)
  have he (i : Nat) (hi : i < n) : get (x+c) i = get x i + get c i := by
    rw [get_add (fun j hj => Nat.lt_trans (hxc j (Nat.lt_trans hj hi)) (by decide)),
      Nat.mod_eq_of_lt (Nat.lt_trans (hxc i hi) (by decide))]
  have small (i : Nat) (hi : i < n) : get (x+c) i + get z i < 256 := by
    rw [he _ hi]
    exact Nat.add_lt_add (hxc i hi) (hz i hi)
  have h := congrArg (fun v => get v r) e
  change get (x+c+z) r = _ at h
  rw [get_add (fun i hi => small i (Nat.lt_trans hi hr)), Nat.mod_eq_of_lt (small r hr),
    he r hr] at h
  exact Nat.le.intro h


/-- Read the six low bits of a byte. -/
def score (v r : Nat) : Nat := get v r &&& 63

theorem score_shr (v d r : Nat) : score (v >>> (8*d)) r = score v (r+d) := by
  simp only [score, get_shr]

theorem score_fill {n r b : Nat} (hr : r < n) (hb : b < 64) :
    score (fill n b) r = b := by
  rw [score, get_fill hr (by omega)]
  exact Nat.and_two_pow_sub_one_of_lt_two_pow (n:=6) hb

def cmp (n active cost x y : Nat) : Bool :=
  let mask := active &&& fill n 63
  leB n (x &&& mask) (cost &&& mask) (y &&& mask)

theorem cmp_sound {n active cost x y r : Nat} (ok : cmp n active cost x y = true)
    (hr : r < n) (ha : get active r = 255) :
    score x r + score cost r ≤ score y r := by
  have small (v i : Nat) (hi : i < n) :
      get (v &&& (active &&& fill n 63)) i < 64 := by
    rw [← Nat.and_assoc]
    exact get_small hi
  have at_r (v : Nat) : get (v &&& (active &&& fill n 63)) r = score v r := by
    rw [← Nat.and_assoc, get_and, get_and, ha, get_and_all _ (get_lt ..),
      get_fill hr (by decide)]
    rfl
  have h := leB_sound ok hr (small x) (small cost)
  simpa only [at_r] using h

theorem cmp_const_sound {n active b x y r : Nat} (ok : cmp n active (fill n b) x y = true)
    (hr : r < n) (ha : get active r = 255) (hb : b < 64) :
    score x r + b ≤ score y r := by
  have h := cmp_sound ok hr ha
  rwa [score_fill hr hb] at h

end H28.Finite.Bytes
