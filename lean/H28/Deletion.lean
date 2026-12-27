module

public import H28.Trim

@[expose] public section

/-! Separate surviving from deleted events and account for double charges.
No matching is required between different cuts, only periodic weights. -/
namespace H28
noncomputable section
open scoped Classical

theorem hit_union (A B C : Prop) :
    hit (A ∨ B ∨ C) ≤ hit A + hit B + hit C ∧
    hit A + hit B + hit C ≤ hit (A ∨ B ∨ C) + hit (A ∧ B) + hit (A ∧ C) + hit (B ∧ C) := by
  by_cases a : A <;> by_cases b : B <;> by_cases c : C <;> simp [hit,a,b,c]

namespace Trim

variable {α : Type} {s : Finset α} {w : Sweep s} (T : Trim w)
variable {x y : α} {t : Nat}

def live (P : Nat → Prop) := w.score (fun x y g => x ∈ T.core ∧ y ∈ T.core ∧ P g)
def dead (P : Nat → Prop) := w.score (fun x y g => ¬(x ∈ T.core ∧ y ∈ T.core) ∧ P g)
def charges (P : Nat → Prop) (t : Nat) :=
  w.atPole T.p P t + w.atPole T.q P t + w.atPole T.r P t
def overlaps (t : Nat) := w.pair T.p T.q t + w.pair T.p T.r t + w.pair T.q T.r t

theorem split (P : Nat → Prop) (t : Nat) : w.event P t = T.live P t + T.dead P t := by
  by_cases h : ∃ x y, w.step t x y
  · obtain ⟨x,y,e⟩ := h
    unfold live dead
    rw [w.event_of_step e,w.score_of_step e,w.score_of_step e]
    by_cases hh : x ∈ T.core ∧ y ∈ T.core
    · rw [hit_no (p:=¬(x ∈ T.core ∧ y ∈ T.core) ∧ P (w.rank t y)) (fun k => k.1 hh),Nat.add_zero]
      exact hit_ext ⟨fun a => ⟨hh.1,hh.2,a⟩,fun a => a.2.2⟩
    · rw [hit_no (p:=x ∈ T.core ∧ y ∈ T.core ∧ P (w.rank t y)) (fun k => hh ⟨k.1,k.2.1⟩),Nat.zero_add]
      exact hit_ext ⟨fun a => ⟨hh,a⟩,fun a => a.2⟩
  · unfold Word.event live dead
    rw [w.score_idle h,w.score_idle h,w.score_idle h,Nat.add_zero]

theorem total {P : Nat → Prop} (sym : SymGate s.card P) :
    w.count P = T.W.sum (T.live P) + T.W.sum (T.dead P) := by
  rw [← w.sum_event T.W sym,← T.W.sum_add]
  exact T.W.sum_ext fun t _ => T.split P t

theorem live_step (e : T.inner.step t x y) (P : Nat → Prop) :
    T.live P t = hit (P (w.rank t y)) := by
  obtain ⟨hx,hy,d⟩ := T.step.mp e
  unfold live
  rw [w.score_of_step d]
  exact hit_ext ⟨fun a => a.2.2,fun a => ⟨hx,hy,a⟩⟩

theorem live_idle (h : ¬∃ x y, T.inner.step t x y) (P : Nat → Prop) :
    T.live P t = 0 :=
  hit_no fun ⟨x,y,d,hx,hy,_⟩ => h ⟨x,y,T.step.mpr ⟨hx,hy,d⟩⟩

theorem dead_step (e : w.step t x y) (P : Nat → Prop) :
    T.dead P t = hit (((T.p=x ∨ T.p=y) ∧ P (w.rank t y)) ∨
      ((T.q=x ∨ T.q=y) ∧ P (w.rank t y)) ∨ ((T.r=x ∨ T.r=y) ∧ P (w.rank t y))) := by
  unfold dead
  rw [w.score_of_step e]
  apply hit_ext
  constructor
  · rintro ⟨off,p⟩
    by_cases a : x ∈ T.core
    · rcases T.excluded (w.domain e.1).2 (fun b => off ⟨a,b⟩) with g|g|g
      · exact .inl ⟨.inr g,p⟩
      · exact .inr (.inl ⟨.inr g,p⟩)
      · exact .inr (.inr ⟨.inr g,p⟩)
    · rcases T.excluded (w.domain e.1).1 a with g|g|g
      · exact .inl ⟨.inl g,p⟩
      · exact .inr (.inl ⟨.inl g,p⟩)
      · exact .inr (.inr ⟨.inl g,p⟩)
  · rintro (⟨g,p⟩|⟨g,p⟩|⟨g,p⟩) <;> refine ⟨fun h => ?_,p⟩ <;>
      obtain ⟨xr,xq,xp,_⟩ := T.mem.mp h.1 <;> obtain ⟨yr,yq,yp,_⟩ := T.mem.mp h.2
    · exact g.elim xp.symm yp.symm
    · exact g.elim xq.symm yq.symm
    · exact g.elim xr.symm yr.symm

private theorem pair_cost {p q : α} (pq : p ≠ q) (e : w.step t x y) (P : Prop) :
    hit (((p=x ∨ p=y) ∧ P) ∧ ((q=x ∨ q=y) ∧ P)) ≤ w.pair p q t := by
  unfold Word.pair
  rw [w.score_of_step e]
  apply hit_mono
  rintro ⟨⟨(a|a),_⟩,⟨(b|b),_⟩⟩
  · exact (pq (a.trans b.symm)).elim
  · exact .inl ⟨a,b⟩
  · exact .inr ⟨a,b⟩
  · exact (pq (a.trans b.symm)).elim

theorem accounting (P : Nat → Prop) (t : Nat) :
    T.dead P t ≤ T.charges P t ∧ T.charges P t ≤ T.dead P t + T.overlaps t := by
  by_cases h : ∃ x y, w.step t x y
  · obtain ⟨x,y,e⟩ := h
    unfold charges Word.atPole overlaps
    rw [T.dead_step e,w.score_of_step e,w.score_of_step e,w.score_of_step e]
    obtain ⟨a,b⟩ := hit_union ((T.p=x ∨ T.p=y) ∧ P (w.rank t y))
      ((T.q=x ∨ T.q=y) ∧ P (w.rank t y)) ((T.r=x ∨ T.r=y) ∧ P (w.rank t y))
    have := pair_cost T.diff.1 e (P (w.rank t y))
    have := pair_cost T.diff.2.1 e (P (w.rank t y))
    have := pair_cost T.diff.2.2 e (P (w.rank t y))
    exact ⟨a,by omega⟩
  · unfold charges dead Word.atPole
    simp only [w.score_idle h,Nat.add_zero]
    omega

theorem costs (P : Nat → Prop) :
    T.W.sum (T.dead P) ≤ T.W.sum (T.charges P) ∧
      T.W.sum (T.charges P) ≤ T.W.sum (T.dead P) + 3 := by
  refine ⟨T.W.sum_mono fun t _ => (T.accounting P t).1,?_⟩
  have h := T.W.sum_mono (f:=T.charges P) (g:=fun t => T.dead P t + T.overlaps t)
    (fun t _ => (T.accounting P t).2)
  unfold overlaps at h
  rw [T.W.sum_add,T.W.sum_add,T.W.sum_add] at h
  have := w.sum_pair T.W T.p T.q
  have := w.sum_pair T.W T.p T.r
  have := w.sum_pair T.W T.q T.r
  omega

theorem central {m : Nat} (size : s.card = 2*m) (hm : 3 ≤ m) :
    w.count (fun g => g=m) = T.W.sum (T.dead (fun g => g=m)) + T.inner.gates T.W (m-1) ∧
    T.W.sum (T.dead (fun g => g=m)) ≤ 3 := by
  have sym : SymGate s.card (fun g => g=m) := size.symm ▸ sym_middle m
  constructor
  · rw [T.total sym,Nat.add_comm]
    congr 1
    apply T.W.sum_ext
    intro t ht
    by_cases h : ∃ x y, T.inner.step t x y
    · obtain ⟨x,y,e⟩ := h
      rw [T.live_step e,Word.gate,T.inner.event_of_step e]
      have lift := T.lift ht e
      rw [size] at lift
      exact hit_ext (lift.even_middle hm)
    · unfold Word.gate Word.event
      rw [T.live_idle h,T.inner.score_idle h]
  · have h := (T.costs (fun g => g=m)).1
    have pos : 1 ≤ m := by omega
    unfold charges at h
    rw [T.W.sum_add,T.W.sum_add,w.sum_central_pole T.W T.hp T.fp size pos,
      w.sum_central_pole T.W T.hq T.fq size pos,w.sum_central_pole T.W T.hr T.fr size pos] at h
    exact h

end Trim
end
end H28
