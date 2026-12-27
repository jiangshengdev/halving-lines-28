module

public import H28.GateSplit

@[expose] public section

/-!
For the coarse bounds there is no need to construct a normalized permutation.
An earlier band partner of x either occupies one of two intermediate slots, or
returned through an internal gate 11. Dually, at the first band exchange of y,
all its other partners and the smaller labels assigned to the other side are
still ahead of y. This works even with repeated entries into the prefix.
-/
namespace H28
open Finset
noncomputable section
open scoped Classical
variable {α : Type} {s : Finset α} {D : Leg s} {U : Finset α} {x y z : α} {t j k : Nat}

theorem lastHit (P : Nat → Prop) (n : Nat) (found : ∃ t, P t) (bound : ∀ t, P t → t ≤ n) :
    ∃ t, P t ∧ ∀ u, P u → u ≤ t := by
  obtain ⟨t,h⟩ := found
  obtain ⟨_,⟨v,hv,rfl⟩,min⟩ := firstHit (fun d => ∃ v, P v ∧ n-v=d) ⟨n-t,t,h,rfl⟩
  refine ⟨v,hv,fun u hu => ?_⟩
  have := min (n-u) ⟨u,hu,rfl⟩
  have := bound u hu
  have := bound v hv
  omega

namespace Leg
variable (D)

theorem enter (h : j ≤ t) (ht : t ≤ D.len) (pre : k ≤ D.rank j x) (post : D.rank t x < k) :
    ∃ i y, D.step i y x ∧ D.rank i x = k := by
  obtain ⟨n,⟨jn,lt⟩,min⟩ :=
    firstHit (fun n => j ≤ n ∧ D.rank n x < k) ⟨t,h,post⟩
  have nt := min t ⟨h,post⟩
  have before : j < n := by
    apply Nat.lt_of_not_ge
    intro nj
    have e := le_antisymm nj jn
    rw [e] at lt
    omega
  cases n with
  | zero => omega
  | succ n =>
    have hi : k ≤ D.rank n x :=
      Nat.le_of_not_gt fun low => by have := min n ⟨by omega,low⟩; omega
    change D.rank (n+1) x < k at lt
    by_cases step : ∃ u v, D.step n u v
    · obtain ⟨u,v,e⟩ := step
      obtain ⟨a,b,c⟩ := D.exchange e
      by_cases xu : x=u
      · subst u;omega
      by_cases xv : x=v
      · subst v;exact ⟨n,u,e,by omega⟩
      have := D.unchanged e xu xv
      omega
    · have := D.idle_rank (t:=n) (by omega) step x
      omega

def untouched (U : Finset α) (y : α) :=
  U.filter (fun x => D.start x y ∧ ¬ D.meets x y)

omit D in
theorem row_image (E : Finset (α × α)) (x : α) :
    ((E.filter fun p => p.1=x).image Prod.snd).card = (E.filter fun p => p.1=x).card := by
  apply card_image_of_injOn
  exact fun _ h _ g eq => Prod.ext ((mem_filter.mp h).2.trans (mem_filter.mp g).2.symm) eq

omit D in
theorem col_image (E : Finset (α × α)) (y : α) :
    ((E.filter fun p => p.2=y).image Prod.fst).card = (E.filter fun p => p.2=y).card := by
  apply card_image_of_injOn
  exact fun _ h _ g eq => Prod.ext eq ((mem_filter.mp h).2.trans (mem_filter.mp g).2.symm)

theorem partners (U : Finset α) (x : α) :
    ((D.swaps U band).filter fun p => p.1=x).image Prod.snd =
    U.filter (fun y => x ∈ U ∧ ∃ i, D.step i x y ∧ band (D.rank i y)) := by
  ext y
  rw [mem_image,mem_filter]
  constructor
  · rintro ⟨⟨u,v⟩,m,h⟩
    obtain ⟨p,e⟩ := mem_filter.mp m
    change u=x at e
    change v=y at h
    subst u v
    obtain ⟨a,b,c⟩ := D.mem_swaps.mp p
    exact ⟨b,a,c⟩
  · rintro ⟨b,a,c⟩
    exact ⟨(x,y),mem_filter.mpr ⟨D.mem_swaps.mpr ⟨a,b,c⟩,rfl⟩,rfl⟩

theorem row_cap (sub : U ⊆ s) (out : Outward D U) (x : α) :
    ((D.swaps U band).filter fun p => p.1=x).card ≤ 3 + D.inside U 11 := by
  let F := fun y => x ∈ U ∧ ∃ i, D.step i x y ∧ band (D.rank i y)
  let S := U.filter F
  rw [← row_image,D.partners]
  change S.card ≤ _
  by_cases ne : S.Nonempty
  · let Q := fun t => ∃ y ∈ S, D.step t x y ∧ band (D.rank t y)
    obtain ⟨y,hy⟩ := ne
    obtain ⟨hx,i,e,bi⟩ := (mem_filter.mp hy).2
    obtain ⟨t,⟨v,hv,d,bt⟩,last⟩ :=
      lastHit Q D.len ⟨i,y,hy,e,bi⟩ (fun _ ⟨_,_,a,_⟩ => a.1.le)
    let low := fun z => D.rank t z < 11
    have charge : S.filter low ⊆ (D.swaps U (fun g => g=11)).image Prod.snd := by
      intro z hz
      obtain ⟨m,below⟩ := mem_filter.mp hz
      obtain ⟨zu,_,j,ez,bj⟩ := mem_filter.mp m
      have jt := last j ⟨z,m,ez,bj⟩
      obtain ⟨u,w,st,gate⟩ := D.enter jt d.1.le (show 11 ≤ D.rank j z by
        unfold band at bj;omega) below
      exact mem_image.mpr ⟨(w,z),D.mem_swaps.mpr ⟨out st zu,zu,u,st,gate⟩,rfl⟩
    have small : (S.filter low).card ≤ D.inside U 11 :=
      (card_le_card charge).trans (card_image_le.trans (D.internal_card U _).ge)
    let R := S.filter (fun z => ¬low z)
    have inj : Set.InjOn (D.rank t) ↑R :=
      fun _ m _ n => D.rank_inj t (sub (mem_filter.mp (mem_filter.mp m).1).1)
        (sub (mem_filter.mp (mem_filter.mp n).1).1)
    have incl : R.image (D.rank t) ⊆ {11,12,D.rank t v} := by
      intro r hr
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hr
      obtain ⟨m,hi⟩ := mem_filter.mp hz
      obtain ⟨_,_,j,ez,bj⟩ := mem_filter.mp m
      have jt := last j ⟨z,m,ez,bj⟩
      simp only [mem_insert,mem_singleton]
      rcases lt_or_eq_of_le jt with a|a
      · have := D.rank_lt (D.after ez a d.1.le)
        have := (D.exchange d).1
        unfold low at hi
        unfold band at bt
        omega
      · subst j
        exact .inr (.inr (congrArg _ (D.single ez d).2))
    have large : R.card ≤ 3 := by
      rw [← card_image_of_injOn inj]
      apply (card_le_card incl).trans
      exact (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
        (Nat.succ_le_succ (card_singleton _).le)))
    have split : (S.filter low).card + R.card = S.card :=
      card_filter_add_card_filter_not low
    omega
  · rw [not_nonempty_iff_eq_empty.mp ne,card_empty];omega

theorem col_cap (U : Finset α) (y : α) :
    ((D.swaps U band).filter fun p => p.2=y).card = 0 ∨
    ∃ t x, D.step t x y ∧ band (D.rank t y) ∧
      ((D.swaps U band).filter fun p => p.2=y).card + (D.untouched U y).card ≤
        D.prior U t y := by
  let S := ((D.swaps U band).filter fun p => p.2=y).image Prod.fst
  have mem {x : α} : x ∈ S ↔ x ∈ U ∧ y ∈ U ∧ ∃ t, D.step t x y ∧ band (D.rank t y) := by
    constructor
    · intro hx
      obtain ⟨⟨u,v⟩,m,e⟩ := mem_image.mp hx
      obtain ⟨p,f⟩ := mem_filter.mp m
      change u=x at e
      change v=y at f
      subst u v
      exact D.mem_swaps.mp p
    · intro h
      exact mem_image.mpr ⟨(x,y),mem_filter.mpr ⟨D.mem_swaps.mpr h,rfl⟩,rfl⟩
  rw [← col_image]
  by_cases ne : S.Nonempty
  · right
    obtain ⟨u,mu⟩ := ne
    obtain ⟨_,_,i,ei,bi⟩ := mem.mp mu
    obtain ⟨t,⟨x,e,b⟩,early⟩ := firstHit
      (fun j => ∃ z, D.step j z y ∧ band (D.rank j y)) ⟨i,u,ei,bi⟩
    refine ⟨t,x,e,b,?_⟩
    have dis : Disjoint S (D.untouched U y) := by
      apply disjoint_left.mpr
      intro z m n
      obtain ⟨_,_,j,d,_⟩ := mem.mp m
      exact (mem_filter.mp n).2.2 ⟨j,.inl d⟩
    rw [← card_union_of_disjoint dis]
    apply card_le_card
    intro z mz
    rcases mem_union.mp mz with m|m
    · obtain ⟨zu,_,j,d,g⟩ := mem.mp m
      exact mem_filter.mpr ⟨zu,D.before d (early j ⟨z,d,g⟩)⟩
    · obtain ⟨zu,r,n⟩ := mem_filter.mp m
      exact mem_filter.mpr ⟨zu,(D.no_meet n e.1.le).mpr r⟩
  · left
    exact card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp ne)

end Leg
end
end H28
