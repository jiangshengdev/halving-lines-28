module

public import H28.Encoding

@[expose] public section

/-!
The bridge from arbitrary real sweeps to the finite worker's exact language.
Every occupied cell used for a conflict must come from an actual exchange.
-/
namespace H28
open Finite Transfer
noncomputable section
open scoped Classical
variable {α : Type} {s : Finset α} {A B C : Leg s} {h : Hit} {hs : List Hit}

structure Profile (A B C : Leg s) (hs : List Hit) : Prop where
  path : Finite.Projection B.team.card A.team.card C.team.card none 0 hs
  center : mid hs = A.inside B.team 13 + C.inside B.team 13
  first : ∀ h ∈ hs, h.second = false → band h.g → A.cell B.team h.g h.i
  second : ∀ h ∈ hs, h.second = true → band h.g → C.cell B.team h.g h.i

namespace Leg.Written
variable {D : Leg s} {U : Finset α} {lab : α → Nat} {emit : Nat → α → Hit} {R : Hit → Hit → Prop}

theorem origin (w : D.Written U lab emit R D.len hs) (mem : h ∈ hs) : D.produced U emit h := by
  obtain ⟨t,x,y,_,e,hx,hy,eq⟩ := w.source h mem
  exact ⟨t,x,y,e,hx,hy,eq⟩

end Leg.Written

namespace Packed
variable (P : Packed A B C)
include P

theorem representation : ∃ hs, Profile A B C hs := by
  let lab := A.prior B.team 0
  have sub := B.team_sub
  have K := P.toChain
  obtain ⟨l,L⟩ := A.extract sub lab (A.emit B.team false) independent
    (fun e hx _ => A.prior_lt hx (A.before e (Nat.zero_le _)))
    (fun _ _ _ => rfl) (fun e a b f c d h => A.first_order sub K.right e a b f c d h)
  obtain ⟨m,M⟩ := B.mirror.extract sub lab (B.mirror.silent B.team) independent
    (fun e hx _ => A.prior_lt hx (K.rise₁ e))
    (fun _ _ _ => rfl) (fun _ _ _ _ _ _ _ => B.mirror.silent_order)
  obtain ⟨r,R⟩ := C.extract sub lab (C.emit B.team true) independent
    (fun e hx _ => A.prior_lt hx (K.rise₂ e))
    (fun _ _ _ => rfl) (fun e a b f c d h => C.last_order sub K.rot.rot.left e a b f c d h)
  have route : Commute.Walk B.team.card Hit.i (A.state B.team lab 0)
      (l ++ m ++ r) (C.state B.team lab C.len) := by
    have p := L.path
    rw [A.state_join (E:=B.mirror) sub lab (fun _ _ => K.seam₁)] at p
    have q := M.path
    rw [B.mirror.state_join (E:=C) sub lab (fun _ _ => K.seam₂)] at q
    exact (p.append q).append R.path
  have ord : (l ++ m ++ r).Pairwise independent := by
    have l12 : (l ++ m).Pairwise independent := by
      apply List.pairwise_append.mpr
      refine ⟨L.order,M.order,?_⟩
      intro h a j b lt
      have := (P.origin_left (L.origin a)).1.2
      have := (P.origin_mid (M.origin b)).1.2
      omega
    refine List.pairwise_append.mpr ⟨l12,R.order,?_⟩
    intro h a j b lt
    have := (P.origin_right (R.origin b)).1.2
    rcases List.mem_append.mp a with z|z
    · have := (P.origin_left (L.origin z)).1.2;omega
    · have := (P.origin_mid (M.origin z)).1.2;omega
  obtain ⟨hs,perm,sorted,walk⟩ := route.sort (key:=key) ord
  have src : ∀ h ∈ hs, A.produced B.team (A.emit B.team false) h ∨
      B.mirror.produced B.team (B.mirror.silent B.team) h ∨
      C.produced B.team (C.emit B.team true) h := by
    intro h hh
    have h0 := perm.mem_iff.mpr hh
    rcases List.mem_append.mp h0 with f|f
    · rcases List.mem_append.mp f with g|g
      · exact .inl (L.origin g)
      · exact .inr (.inl (M.origin g))
    · exact .inr (.inr (R.origin f))
  have legal : ∀ h ∈ hs, Legal A.team.card C.team.card h := by
    intro h mem
    rcases src h mem with a|b|c
    · exact (P.origin_left a).1.1
    · exact (P.origin_mid b).1.1
    · exact (P.origin_right c).1.1
  refine ⟨hs,Transfer.project P.rot.cap (A.state_first sub) (K.state_last sub)
    walk sorted legal,?_,?_,?_⟩
  · have eq : mid (l++m++r) = mid hs := perm.countP_eq _
    rw [← eq,mid_append,mid_append,L.count,M.count,R.count,P.f_tally,
      P.r_tally,B.mirror.silent_zero,Nat.add_zero]
  · intro h mem side hit
    rcases src h mem with a|b|c
    · exact (P.origin_left a).2.2 hit
    · exact ((P.origin_mid b).2 hit).elim
    · exact (Bool.false_ne_true (side.symm.trans (P.origin_right c).2.1)).elim
  · intro h mem side hit
    rcases src h mem with a|b|c
    · exact (Bool.false_ne_true ((P.origin_left a).2.1.symm.trans side)).elim
    · exact ((P.origin_mid b).2 hit).elim
    · exact (P.origin_right c).2.2 hit

end Packed

theorem Full.avoid (P : Full A B C) {l r : List Hit} (L : Profile A B C l)
    (R : Profile B C A r) : Avoid A.team.card l r := by
  intro h hm j jm hl jr lo hi eq
  have left := L.first h hm hl ⟨lo,hi⟩
  have right := R.second j jm jr (by rw [← eq];exact ⟨lo,hi⟩)
  rw [← eq] at right
  have := P.conflict lo hi left right
  omega

end
end H28
