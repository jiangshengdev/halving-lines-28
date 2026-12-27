module

public import H28.Finite.Model
public import H28.Prefix

@[expose] public section

/-!
At gate 13, represent the local indices of the two groups in an arc of
prefix size f by i and 13-f-j. The shift of the originating column keeps
both in [0,13-f]. A collision would violate the arc's avoidance condition.
-/
namespace H28.Occupancy
open Finset
open H28.Finite

def active (m : Nat) (s : Bool) :=
  (Finset.range 8).filter fun j => m.testBit (Finite.Hit.bit ⟨s,13,j+1⟩) = true

def width (m : Nat) := (active m false).card + (active m true).card

/-- Number of set bits among n consecutive bits beginning at offset o. -/
def countBits (m o : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => countBits m o n + (m.testBit (o+n)).toNat

/-- The gate-13 positions in the two 24-bit halves are 8..15 and 32..39. -/
def spread (m : Nat) := countBits m 8 8 + countBits m 32 8

private theorem count_eq (m o n : Nat) :
    ((range n).filter fun j => m.testBit (o+j) = true).card = countBits m o n := by
  induction n with
  | zero => simp [countBits]
  | succ n ih =>
    rw [range_add_one,filter_insert,countBits]
    cases h : m.testBit (o+n) with
    | false => simp only [Bool.false_eq_true,if_false,Bool.toNat_false,Nat.add_zero,ih]
    | true =>
      rw [if_pos rfl,card_insert_of_notMem,ih,Bool.toNat_true]
      exact fun mem => notMem_range_self (mem_filter.mp mem).1

theorem width_eq (m : Nat) : width m = spread m :=
  congrArg₂ Nat.add (count_eq m 8 8) (count_eq m 32 8)

theorem mem_hit {hs : List Hit} {s : Bool} {j : Nat} (h : j ∈ active (mask hs) s) :
    (⟨s,13,j+1⟩ : Hit) ∈ hs := by
  obtain ⟨m,b⟩ := mem_filter.mp h
  have := mem_range.mp m
  exact (mask_hit (h:=⟨s,13,j+1⟩) (by dsimp;decide) (by dsimp;omega)).mp b

theorem index_bound {k a b : Nat} {p : Option Nat} {low : Nat} {hs : List Hit}
    (proj : Projection k a b p low hs) {s : Bool} {j : Nat} (h : j ∈ active (mask hs) s) :
    (if s then b else a) + (j+1) ≤ 13 := by
  obtain ⟨d,hd,e,_⟩ := Walk.origin proj (mem_hit h)
  simp only [columns,List.mem_append,List.mem_reverse,side,List.mem_map] at hd
  rcases hd with ⟨u,_,rfl⟩ | ⟨u,_,rfl⟩ <;>
    simp only [Col.event,Hit.mk.injEq] at e <;> rw [e.1] <;> simp <;> omega

theorem arc_bound {f k l a b : Nat} {u v : Option Nat} {lo hi : Nat} {q r : List Hit}
    (pq : Projection k f a u lo q) (pr : Projection l b f v hi r) (av : Avoid f q r) :
    (active (mask q) false).card + (active (mask r) true).card ≤ 14-f := by
  let L := active (mask q) false
  let R := active (mask r) true
  let left (i : Nat) := i+1
  let right (j : Nat) := 13-f-(j+1)
  have lbound : ∀ i ∈ L, f + (i+1) ≤ 13 := fun _ m => index_bound pq (s:=false) m
  have rbound : ∀ j ∈ R, f + (j+1) ≤ 13 := fun _ m => index_bound pr (s:=true) m
  have linj : Set.InjOn left ↑L := fun _ _ _ _ e => Nat.succ.inj e
  have rinj : Set.InjOn right ↑R := by
    intro i hi j hj e
    have := rbound i hi
    have := rbound j hj
    unfold right at e
    omega
  have dis : Disjoint (L.image left) (R.image right) := by
    refine disjoint_left.mpr ?_
    intro z hl hr
    obtain ⟨i,mi,ei⟩ := mem_image.mp hl
    obtain ⟨j,mj,ej⟩ := mem_image.mp hr
    have n := av _ (mem_hit mi) _ (mem_hit mj) rfl rfl (by dsimp;decide) (by dsimp;decide) rfl
    change f + (i+1) + (j+1) ≠ 13 at n
    have := rbound j mj
    unfold left at ei
    unfold right at ej
    omega
  have sub : L.image left ∪ R.image right ⊆ range (14-f) := by
    intro z hz
    apply mem_range.mpr
    rcases mem_union.mp hz with h|h
    · obtain ⟨i,m,rfl⟩ := mem_image.mp h
      have := lbound i m
      unfold left
      omega
    · obtain ⟨j,m,rfl⟩ := mem_image.mp h
      have := rbound j m
      unfold right
      omega
  have count := card_le_card sub
  rw [card_union_of_disjoint dis,card_image_of_injOn linj,card_image_of_injOn rinj,
    card_range] at count
  exact count

theorem bound {a b c : Nat} {p q r : List Finite.Hit}
    (dims : (a=7 ∧ b=9 ∧ c=9) ∨ (a=8 ∧ b=8 ∧ c=9))
    (pa : Finite.Projection a c b none 0 p) (pb : Finite.Projection b a c none 0 q)
    (pc : Finite.Projection c b a none 0 r)
    (av0 : Finite.Avoid a q r) (av1 : Finite.Avoid b r p) (av2 : Finite.Avoid c p q) :
    width (Finite.mask p) + width (Finite.mask q) + width (Finite.mask r) ≤ 17 := by
  have := arc_bound pb pc av0
  have := arc_bound pc pa av1
  have := arc_bound pa pb av2
  unfold width
  omega

end H28.Occupancy
