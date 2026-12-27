module

public import H28.Window

@[expose] public section

/-!
Delete three extreme labels. The selected time intervals are before the
marked transitions. All tests on the deleted labels use the subsequent state.
A transition involving a deleted label is idle in the restriction.
-/
namespace H28

open Finset
noncomputable section
open scoped Classical
variable {α : Type} {s : Finset α}

/-- Every field is derived from the sweep axioms in `Trim.exists_of_size`. -/
structure Trim (w : Sweep s) where
  W : Window w.L
  p : α
  q : α
  r : α
  hp : p ∈ s
  hq : q ∈ s
  hr : r ∈ s
  diff : p ≠ q ∧ p ≠ r ∧ q ≠ r
  fp : ∃ t, w.rank t p = 0
  fq : ∃ t, w.rank t q = 0
  fr : ∃ t, w.rank t r = 0
  sides : ∀ t, W.covers t → Budget.zone s.card
    (w.rank (t+1) p) (w.rank (t+1) q) (w.rank (t+1) r)

namespace Trim

theorem exists_of_size (w : Sweep s) (size : 5 ≤ s.card) : Nonempty (Trim w) := by
  obtain ⟨D⟩ := (w.motion size).cuts_exist
  let W : Window w.L := ⟨D.a,D.b,D.c,D.ab,D.bc.le,D.ca.le⟩
  have first {x : α} {t : Nat} (h : (w.motion size).Mark x t) : ∃ u, w.rank u x = 0 := by
    obtain ⟨u,_,_,e⟩ := h.2.2.2
    exact ⟨u,e⟩
  refine ⟨⟨W,D.p,D.q,D.r,D.hp.1,D.hq.1,D.hr.1,D.different,
    first D.hp,first D.hq,first D.hr,?_⟩⟩
  intro t h
  change D.a ≤ t ∧ t < D.b ∨ D.b+w.L ≤ t ∧ t < D.c+w.L ∨ D.c ≤ t ∧ t < D.a+w.L at h
  rcases h with ⟨l,r⟩|⟨l,r⟩|⟨l,r⟩
  · exact .inr (.inr (D.first_arc l r))
  · have eq : t = t-w.L+w.L := by omega
    rw [eq]
    exact .inl (D.second_arc (t:=t-w.L) (by omega) (by omega))
  · exact .inr (.inl (D.third_arc l r))

variable {w : Sweep s} (T : Trim w) {x y : α} {t : Nat}

def core : Finset α := ((s.erase T.p).erase T.q).erase T.r

@[simp] theorem mem : x ∈ T.core ↔ x ≠ T.r ∧ x ≠ T.q ∧ x ≠ T.p ∧ x ∈ s := by
  simp only [core, mem_erase]

theorem sub : T.core ⊆ s := fun _ h => (T.mem.mp h).2.2.2

theorem excluded (hx : x ∈ s) (e : x ∉ T.core) : T.p = x ∨ T.q = x ∨ T.r = x := by
  by_cases a : T.p = x
  · exact .inl a
  by_cases b : T.q = x
  · exact .inr (.inl b)
  exact .inr (.inr (Classical.byContradiction fun c =>
    e (T.mem.mpr ⟨Ne.symm c,Ne.symm b,Ne.symm a,hx⟩)))

theorem size : T.core.card = s.card - 3 := by
  have hq : T.q ∈ s.erase T.p := mem_erase.mpr ⟨T.diff.1.symm,T.hq⟩
  have hr : T.r ∈ (s.erase T.p).erase T.q :=
    mem_erase.mpr ⟨T.diff.2.2.symm,mem_erase.mpr ⟨T.diff.2.1.symm,T.hr⟩⟩
  unfold core
  rw [card_erase_of_mem hr,card_erase_of_mem hq,card_erase_of_mem T.hp]
  omega

def inner : Sweep T.core := w.restrict (fun x => x ∈ T.core) (fun h => T.sub h)

theorem step : T.inner.step t x y ↔ x ∈ T.core ∧ y ∈ T.core ∧ w.step t x y :=
  w.restrict_step _ _ _ _

theorem idle (h : ¬∃ x y, w.step t x y) : ¬∃ x y, T.inner.step t x y :=
  fun ⟨x,y,e⟩ => h ⟨x,y,(T.step.mp e).2.2⟩

theorem outer (e : w.step t x y) (h : ¬ (x ∈ T.core ∧ y ∈ T.core)) :
    ¬∃ u v, T.inner.step t u v := by
  rintro ⟨u,v,ev⟩
  obtain ⟨hu,hv,d⟩ := T.step.mp ev
  obtain ⟨rfl,rfl⟩ := w.single e d
  exact h ⟨hu,hv⟩

private theorem erase_filter {A : Finset α} {z : α} (hz : z ∈ A)
    (P : α → Prop) [DecidablePred P] :
    (A.filter P).card = ((A.erase z).filter P).card + hit (P z) := by
  have he : (A.erase z).filter P = (A.filter P).erase z := by
    ext x
    simp only [mem_filter,mem_erase,and_assoc]
  rw [he]
  by_cases h : P z
  · have m := mem_filter.mpr (show z ∈ A ∧ P z from ⟨hz,h⟩)
    have := card_pos.mpr ⟨z,m⟩
    rw [card_erase_of_mem m, hit_yes h]
    omega
  · have m : z ∉ A.filter P := fun k => h (mem_filter.mp k).2
    rw [erase_eq_of_notMem m, hit_no h, Nat.add_zero]

theorem rank_eq (hx : x ∈ T.core) (t : Nat) :
    w.rank t x = T.inner.rank t x +
      Budget.behind (w.rank t T.p) (w.rank t x) +
      Budget.behind (w.rank t T.q) (w.rank t x) +
      Budget.behind (w.rank t T.r) (w.rank t x) := by
  let P := fun z => w.R t z x
  have inner_eq : T.inner.below t x = T.core.filter P := by
    ext z
    rw [T.inner.mem_below,mem_filter]
    exact ⟨fun a => ⟨a.1,a.2.2⟩,fun a => ⟨a.1,hx,a.2⟩⟩
  have hq : T.q ∈ s.erase T.p := mem_erase.mpr ⟨T.diff.1.symm,T.hq⟩
  have hr : T.r ∈ (s.erase T.p).erase T.q :=
    mem_erase.mpr ⟨T.diff.2.2.symm,mem_erase.mpr ⟨T.diff.2.1.symm,T.hr⟩⟩
  have h {z : α} (hz : z ∈ s) : hit (P z) = Budget.behind (w.rank t z) (w.rank t x) := by
    by_cases l : w.rank t z < w.rank t x
    · rw [hit_yes ((w.rank_compare hz (T.sub hx)).mp l),Budget.behind,if_pos l]
    · rw [hit_no (fun e : P z => l (w.rank_lt e)),Budget.behind,if_neg l]
  change (s.filter P).card = (T.inner.below t x).card + _ + _ + _
  rw [inner_eq,erase_filter T.hp P,erase_filter hq P,erase_filter hr P,h T.hp,h T.hq,h T.hr]
  unfold core
  omega

theorem lift (cov : T.W.covers t) (e : T.inner.step t x y) :
    Budget.Lift s.card (T.inner.rank t y) (w.rank t y) := by
  obtain ⟨hx,hy,d⟩ := T.step.mp e
  have iw := T.inner.gate_range e
  rw [T.size] at iw
  have ow := w.gate_range d
  have ex := w.exchange d
  have ex' := T.inner.exchange e
  have ey : w.rank (t+1) y = w.rank t y - 1 := by omega
  have ey' : T.inner.rank (t+1) y = T.inner.rank t y - 1 := by omega
  apply Budget.lift_of_zone (T.sides t cov) iw.1 iw.2
  · have h := T.rank_eq hy (t+1)
    rw [ey,ey'] at h
    omega
  · exact ⟨fun eq => T.diff.1 (w.rank_inj _ T.hp T.hq eq),
      fun eq => T.diff.2.1 (w.rank_inj _ T.hp T.hr eq),
      fun eq => T.diff.2.2 (w.rank_inj _ T.hq T.hr eq)⟩
  · have free {z : α} (hz : z ∈ s) (nx : x ≠ z) (ny : y ≠ z) :
        w.rank (t+1) z ≠ w.rank t y - 1 ∧ w.rank (t+1) z ≠ w.rank t y :=
      ⟨fun e => ny (w.rank_inj (t+1) (T.sub hy) hz (by omega)),
       fun e => nx (w.rank_inj (t+1) (T.sub hx) hz (by omega))⟩
    obtain ⟨xr,xq,xp,_⟩ := T.mem.mp hx
    obtain ⟨yr,yq,yp,_⟩ := T.mem.mp hy
    exact ⟨free T.hp xp yp,free T.hq xq yq,free T.hr xr yr⟩

end Trim
end
end H28
