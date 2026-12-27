module

public import H28.Partners
public import H28.Rows

@[expose] public section

/-!
Split all unordered pairs of one group between two outward-reading legs.
Both legs see opposite initial orders. A pair that meets in neither leg may
be assigned to either one, since it cannot produce a band hit.
-/
namespace H28
open Finset
noncomputable section
open scoped Classical
variable {α : Type} {s : Finset α} {A B C D : Leg s} {U : Finset α}
variable {M N : Finset (α × α)} {x y : α}

structure Share (D : Leg s) (U : Finset α) (M N : Finset (α × α)) : Prop where
  sub : M ⊆ U ×ˢ U
  opp : N ⊆ U ×ˢ U
  here : ∀ {x y}, x ∈ U → y ∈ U → ((x,y) ∈ M ↔ D.start x y ∧ (y,x) ∉ N)
  there : ∀ {x y}, (y,x) ∈ N → D.start x y ∧ ¬D.meets x y

namespace Share
variable (h : Share D U M N)
include h

theorem covers : D.swaps U band ⊆ M := by
  rintro ⟨x,y⟩ hx
  obtain ⟨u,v,t,e,_⟩ := D.mem_swaps.mp hx
  exact (h.here u v).mpr ⟨D.before e (Nat.zero_le _),
    fun n => (h.there n).2 ⟨t,.inl e⟩⟩

theorem partition (y : α) (hy : y ∈ U) :
    Rows.col M y + Rows.row N y = D.prior U 0 y := by
  rw [Rows.col_eq h.sub,Rows.row_eq h.opp]
  let S := U.filter fun x => D.start x y
  have before : U.filter (fun x => (x,y) ∈ M) = S.filter (fun x => (y,x) ∉ N) := by
    ext x
    rw [mem_filter,mem_filter,show x ∈ S ↔ x ∈ U ∧ D.start x y from mem_filter,and_assoc]
    exact and_congr_right fun hx => h.here hx hy
  have after : U.filter (fun x => (y,x) ∈ N) = S.filter (fun x => (y,x) ∈ N) := by
    ext x
    rw [mem_filter,mem_filter,show x ∈ S ↔ x ∈ U ∧ D.start x y from mem_filter,and_assoc]
    exact ⟨fun g => ⟨g.1,(h.there g.2).1,g.2⟩,fun g => ⟨g.1,g.2.2⟩⟩
  rw [before,after,Nat.add_comm]
  exact card_filter_add_card_filter_not (s:=S) (fun x => (y,x) ∈ N)

theorem missed (y : α) : Rows.row N y ≤ (D.untouched U y).card := by
  rw [Rows.row_eq h.opp]
  apply card_le_card
  intro x hx
  exact mem_filter.mpr ⟨(mem_filter.mp hx).1,h.there (mem_filter.mp hx).2⟩

theorem col_witness (y : α) :
    Rows.col (D.swaps U band) y = 0 ∨
    ∃ t x, D.step t x y ∧ band (D.rank t y) ∧
      Rows.col (D.swaps U band) y + Rows.row N y ≤ D.prior U t y := by
  rcases D.col_cap U y with a|⟨t,x,e,b,l⟩
  · exact .inl a
  · exact .inr ⟨t,x,e,b,(Nat.add_le_add_left (h.missed y) _).trans l⟩

end Share

theorem Chain.assign (K : Chain A B C) (U : Finset α) :
    ∃ M N, Share A U M N ∧ Share C.rev U N M := by
  let M := (U ×ˢ U).filter fun p => A.start p.1 p.2 ∧ A.meets p.1 p.2
  let N := (U ×ˢ U).filter fun p => A.start p.2 p.1 ∧ ¬A.meets p.2 p.1
  have m : M ⊆ U ×ˢ U := filter_subset _ _
  have n : N ⊆ U ×ˢ U := filter_subset _ _
  have first {x y : α} : C.rev.start x y ↔ A.start y x := C.rev_start.trans (K.ca x y)
  refine ⟨M,N,⟨m,n,?_,?_⟩,⟨n,m,?_,?_⟩⟩
  · intro x y hx hy
    have p : (x,y) ∈ M ↔ A.start x y ∧ A.meets x y :=
      mem_filter.trans (and_iff_right (mem_product.mpr ⟨hx,hy⟩))
    have q : (y,x) ∈ N ↔ A.start x y ∧ ¬A.meets x y :=
      mem_filter.trans (and_iff_right (mem_product.mpr ⟨hy,hx⟩))
    rw [p,q]
    exact and_congr_right fun a => ⟨fun b c => c.2 b,fun c => not_not.mp fun d => c ⟨a,d⟩⟩
  · exact fun h => (mem_filter.mp h).2
  · intro x y hx hy
    have p : (y,x) ∈ M ↔ A.start y x ∧ A.meets y x :=
      mem_filter.trans (and_iff_right (mem_product.mpr ⟨hy,hx⟩))
    have q : (x,y) ∈ N ↔ A.start y x ∧ ¬A.meets y x :=
      mem_filter.trans (and_iff_right (mem_product.mpr ⟨hx,hy⟩))
    rw [p,q,first]
    exact and_congr_right fun a => ⟨fun b c => b c.2,fun c d => c ⟨a,d⟩⟩
  · intro x y h
    obtain ⟨a,b⟩ := (mem_filter.mp h).2
    refine ⟨first.mpr a,?_⟩
    rw [C.rev_meets]
    rintro ⟨t,e⟩
    exact (K.one b).2 ⟨t,e.symm⟩

end
end H28
