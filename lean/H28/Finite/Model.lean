module

public import Std

@[expose] public section

/-!
A two-sided projection, in the order of §4 of the handoff.
Labels are zero-based. Gates and local indices are one-based.
An event has a side, a physical gate, and a local gate.
-/
set_option autoImplicit false
namespace H28.Finite

structure Hit where
  second : Bool
  g : Nat
  i : Nat
  deriving DecidableEq, Repr

structure Col where
  second : Bool
  shift : Nat
  cap : Nat
  low : Nat
  deriving DecidableEq, Repr

def Col.event (c : Col) (i : Nat) : Hit := ⟨c.second, c.shift+i, i⟩

def Col.allows (c : Col) (i : Nat) : Bool :=
  decide (0 < i ∧ i < c.cap ∧ c.low < c.shift+i)

def side (k a cap low : Nat) (s : Bool) : List Col :=
  (List.range (26-a-k)).map fun e => ⟨s, a+e, if e = 0 then cap else k, low⟩

/-- `none` means no free label. Low = 11 forbids the small gates. -/
def columns (k a b : Nat) (p : Option Nat) (low : Nat) : List Col :=
  side k a (p.elim k (k-·)) low false ++ (side k b (p.getD k) low true).reverse

/-- Adjacent increasing exchange at the one-based local gate i. -/
inductive Asc : List Nat → Nat → List Nat → Prop where
  | mk (l r : List Nat) {x y : Nat} (lt : x < y) :
      Asc (l ++ x :: y :: r) (l.length + 1) (l ++ y :: x :: r)

theorem Asc.perm {v w : List Nat} {i : Nat} (h : Asc v i w) : v.Perm w := by
  cases h
  exact List.Perm.append_left _ (.swap ..)

theorem Asc.range {v w : List Nat} {i : Nat} (h : Asc v i w) :
    0 < i ∧ i < v.length := by
  cases h
  simp only [List.length_append,List.length_cons]
  omega

/-- Any number of exchanges is permitted in each column, including none. -/
inductive Walk : List Col → List Nat → List Nat → List Hit → Prop where
  | stop (v : List Nat) : Walk [] v v []
  | skip {cs c v w hs} (next : Walk cs v w hs) : Walk (c::cs) v w hs
  | take {cs c v u w hs i} (swap : Asc v i u) (legal : Col.allows c i = true)
      (next : Walk (c::cs) u w hs) : Walk (c::cs) v w (c.event i :: hs)

def Projection (k a b : Nat) (p : Option Nat) (low : Nat) (hs : List Hit) : Prop :=
  Walk (columns k a b p low) (List.range k) (List.range k).reverse hs

def Hit.three (h : Hit) : Bool := decide (12 ≤ h.g ∧ h.g ≤ 14)
def three (hs : List Hit) : Nat := hs.countP Hit.three
def mid (hs : List Hit) : Nat := hs.countP (fun h => h.g == 13)

def Hit.bit (h : Hit) : Nat :=
  (if h.second then 24 else 0) + 8*(h.g-12) + (h.i-1)

def Hit.flag (h : Hit) : Nat :=
  if h.three && decide (0 < h.i ∧ h.i ≤ 8) then 2^h.bit else 0

def mask : List Hit → Nat
  | [] => 0
  | h :: hs => h.flag ||| mask hs

def Avoid (a : Nat) (l r : List Hit) : Prop :=
  ∀ h ∈ l, ∀ j ∈ r, h.second = false → j.second = true →
    12 ≤ h.g → h.g ≤ 14 → h.g = j.g → a+h.i+j.i ≠ h.g

theorem Walk.perm {cs v w hs} (h : Walk cs v w hs) : v.Perm w := by
  induction h with
  | stop => exact .refl _
  | skip _ ih => exact ih
  | take swap _ _ ih => exact swap.perm.trans ih

theorem Walk.origin {cs v w hs} (h : Walk cs v w hs) {e : Hit} (mem : e ∈ hs) :
    ∃ c ∈ cs, e = c.event e.i ∧ 0 < e.i ∧ e.i < v.length := by
  induction h with
  | stop => simp at mem
  | skip _ ih =>
    obtain ⟨d,hd,q⟩ := ih mem
    exact ⟨d, List.mem_cons_of_mem _ hd, q⟩
  | @take cs c v u w hs i swap _ _ ih =>
    rcases List.mem_cons.mp mem with rfl|mem
    · exact ⟨c,List.mem_cons_self,rfl,swap.range⟩
    obtain ⟨d,hd,he,hp,hu⟩ := ih mem
    exact ⟨d,hd,he,hp,by rwa [swap.perm.length_eq]⟩

theorem Hit.flag_iff {e : Hit} {j : Nat} :
    e.flag.testBit j = true ↔
    (12 ≤ e.g ∧ e.g ≤ 14) ∧ (0 < e.i ∧ e.i ≤ 8) ∧ e.bit = j := by
  unfold Hit.flag Hit.three
  split <;> simp_all only [Bool.and_eq_true, decide_eq_true_eq, Nat.testBit_two_pow,
    Nat.zero_testBit] <;> simp_all <;> omega

theorem mask_iff {hs : List Hit} {j : Nat} :
    (mask hs).testBit j = true ↔
    ∃ e ∈ hs, (12 ≤ e.g ∧ e.g ≤ 14) ∧ (0 < e.i ∧ e.i ≤ 8) ∧ e.bit = j := by
  induction hs with
  | nil => simp [mask]
  | cons e hs ih =>
    rw [mask, Nat.testBit_or, Bool.or_eq_true, Hit.flag_iff, ih]
    simp

theorem Hit.bit_unique {e h : Hit}
    (ge : 12 ≤ e.g ∧ e.g ≤ 14) (ie : 0 < e.i ∧ e.i ≤ 8)
    (gh : 12 ≤ h.g ∧ h.g ≤ 14) (ih : 0 < h.i ∧ h.i ≤ 8)
    (eq : e.bit = h.bit) : e = h := by
  cases e with
  | mk s g i =>
    cases h with
    | mk t f j =>
      cases s <;> cases t <;> simp [Hit.bit] at * <;> omega

theorem mask_hit {hs : List Hit} {h : Hit}
    (gh : 12 ≤ h.g ∧ h.g ≤ 14) (ih : 0 < h.i ∧ h.i ≤ 8) :
    (mask hs).testBit h.bit = true ↔ h ∈ hs := by
  rw [mask_iff]
  constructor
  · rintro ⟨e,he,ge,ie,eq⟩
    rwa [Hit.bit_unique ge ie gh ih eq] at he
  · exact fun mem => ⟨h,mem,gh,ih,rfl⟩

end H28.Finite
