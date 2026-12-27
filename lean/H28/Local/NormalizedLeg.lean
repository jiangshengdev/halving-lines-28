module

public import H28.Local.Lift

@[expose] public section

/-! Each actual leg has a normalization. Its fixed list consists precisely
of the leg's original team. In particular this statement quantifies over
all intermediate states, not just the two endpoints. -/
namespace H28.Local
open List
noncomputable section
open scoped Classical

variable {α : Type} {s : Finset α} {A B C : Leg s} {x y : α} {k : Nat}

structure Normalized (A : Leg s) where
  raw : List (Move α)
  run : Run (row A 0) raw (row A A.len)
  tally_eq : ∀ F, tally F raw = A.mass F
  N : Normal A.start 11 (row A 0) (row A A.len) raw

theorem event_of_tally {es : List (Move α)}
    (mass : ∀ F, tally F es = A.mass F) {e : Move α} (m : e ∈ es) :
    ∃ t, A.step t e.x e.y ∧ A.rank t e.y = e.gate := by
  have pos : 0 < tally (fun x y g => x = e.x ∧ y = e.y ∧ g = e.gate) es :=
    tally_pos.mpr ⟨_,m,rfl,rfl,rfl⟩
  rw [mass,A.mass_pos] at pos
  obtain ⟨t,x,y,h,rfl,rfl,g⟩ := pos
  exact ⟨_,h,g⟩

theorem normalize_leg (size : s.card = 25) (A : Leg s) : Nonempty (Normalized A) := by
  obtain ⟨es,r,h⟩ := lift_leg A
  have o : Oriented A.start es := by
    intro e m
    obtain ⟨_,ev,_⟩ := event_of_tally h m
    exact A.before ev (Nat.zero_le _)
  obtain ⟨N⟩ := r.normalize (row_nodup _ _) (k:=11) (by simp [size]) o
    (fun h' => (row_pre _).mp h')
  exact ⟨es,r,h,N⟩

namespace Normalized
variable (X : Normalized A)

def team := fixed X.N.p (exits 11 X.raw)

theorem p_eq : X.N.p = (row A 0).take 11 := by
  have h : X.N.p = (X.N.p ++ X.N.a).take 11 := by
    conv => rhs; arg 1; rw [← X.N.pk]
    exact take_append_length.symm
  exact h.trans (congrArg (List.take 11) X.N.src)

theorem p_nodup : X.N.p.Nodup := by
  rw [X.p_eq]
  exact (row_nodup _ _).sublist (take_sublist _ _)

theorem mem_team : x ∈ X.team ↔ x ∈ A.team := by
  rw [team,mem_fixed X.p_nodup,X.p_eq,mem_row_take,mem_exits]
  constructor
  · rintro ⟨⟨hx,low⟩,no⟩
    by_contra outside
    obtain ⟨t,ht,hi⟩ := A.outsider hx outside
    obtain ⟨j,y,e,g⟩ := A.crossing low ht hi
    have h : 0 < A.mass (fun z _ k => k = 11 ∧ z = x) :=
      A.mass_pos.mpr ⟨j,x,y,e,g,rfl⟩
    rw [← X.tally_eq,tally_pos] at h
    exact no h
  · intro m
    refine ⟨⟨A.team_sub m,A.low m (Nat.zero_le _)⟩,?_⟩
    rintro ⟨e,he,g,rfl⟩
    obtain ⟨t,h,k⟩ := event_of_tally X.tally_eq he
    exact (A.team_away h (by omega)).1 m

theorem team_length : X.team.length = A.team.card := by
  have nd : X.team.Nodup := X.p_nodup.sublist (fixed_sublist _ _)
  have eq : X.team.toFinset = A.team := by
    ext x
    rw [List.mem_toFinset,X.mem_team]
  rw [← List.toFinset_card_of_nodup nd,eq]

theorem lead_len : X.N.lead.length = 11 := X.N.first.perm.length_eq.symm.trans X.N.pk
theorem tail_len : X.N.tail.length = 11 := X.N.final.perm.length_eq.trans X.N.qk

theorem a_len (size : s.card = 25) : X.N.a.length = 14 := by
  have h := congrArg List.length X.N.src
  rw [length_append, X.N.pk,row_length] at h
  omega

theorem b_len (size : s.card = 25) : X.N.b.length = 14 := by
  have h := congrArg List.length X.N.dst
  rw [length_append, X.N.qk,row_length] at h
  omega

theorem body_tally {F : α → α → Nat → Prop} (hi : ∀ {x y g}, F x y g → 11 ≤ g) :
    tally F X.N.body = A.mass F := (X.N.sim.tally_eq hi).trans (X.tally_eq _)

theorem body_small {e : Move α} (m : e ∈ X.N.body) (lo : e.gate ≤ 11) :
    (∃ t y, A.step t e.x y ∧ A.rank t y = 11) ∧
    (∃ t x, A.step t x e.y ∧ A.rank t e.y = 11) := by
  obtain ⟨a,b⟩ := X.N.sim.small e m lo
  obtain ⟨p,hp,gp,px⟩ := mem_exits.mp a
  obtain ⟨q,hq,gq,qy⟩ := mem_enters.mp (b.resolve_left (by simp))
  obtain ⟨t,ev,et⟩ := event_of_tally X.tally_eq hp
  obtain ⟨u,ew,eu⟩ := event_of_tally X.tally_eq hq
  rw [← px,← qy]
  exact ⟨⟨_,_,ev,et.trans gp⟩,⟨_,_,ew,eu.trans gq⟩⟩

/-- Concatenate the two endpoint sorts in their own prefix with the
simulation in the full row. This is a proof of reducedness before moving
the endpoint sorts into neighboring legs. -/
def whole :=
  (X.N.init.map (fun e => e.frame [] X.N.a)) ++ X.N.body ++
    (X.N.last.map (fun e => e.frame [] X.N.b))

theorem whole_run : Run (row A 0) X.whole (row A A.len) := by
  conv => arg 1; rw [← X.N.src]
  conv => arg 3; rw [← X.N.dst]
  exact ((X.N.first.frame [] X.N.a).trans X.N.middle).trans (X.N.final.frame [] X.N.b)

theorem whole_order : Oriented A.start X.whole := by
  obtain ⟨h,q⟩ := oriented_append.mp X.N.ordered
  obtain ⟨l,m⟩ := oriented_append.mp h
  exact oriented_append.mpr ⟨oriented_append.mpr ⟨l.frame _ _,m⟩,q.frame _ _⟩

theorem pair_cost (x y : α) :
    uses x y X.N.init + uses x y X.N.body + uses x y X.N.last ≤ hit (A.meets x y) := by
  have asym : ∀ {a b}, A.start a b → ¬A.start b a := fun h => A.asymm h
  suffices uses x y X.whole ≤ hit (A.meets x y) by simpa [whole,Nat.add_assoc] using this
  by_cases m : A.meets x y
  · rw [hit_yes m]
    exact X.whole_run.simple (row_nodup _ _) X.whole_order asym x y
  · rw [hit_no m]
    apply le_of_eq
    apply tally_zero.mpr
    intro e he
    obtain ⟨a,b⟩ := X.whole_run.forward X.whole_order asym he
    obtain ⟨t,_,_,h⟩ := A.change (Nat.zero_le _) le_rfl ((row_pre A).mp a) ((row_pre A).mp b)
    rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact m ⟨_,.inl h⟩
    · exact m ⟨_,.inr h⟩

end Normalized
end
end H28.Local
