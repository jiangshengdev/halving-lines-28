module

public import Mathlib.Data.Finset.Basic
public import H28.Local.Track

@[expose] public section

/-! Complementary cells of two groups cannot both occur. The argument
applies directly to physical hits and does not require a lower bound on
the gate or a critical total. -/
namespace H28.Local
open List Finite
noncomputable section
open scoped Classical

variable {α : Type} {s U V : Finset α} {A B C : Leg s}
  {X : Arc A} {Y : Arc B} {Z : Arc C}
  {l : List α} {es : List (Move α)} {e f : Move α}
  {m n : List Hit} {k i j : Nat} {p q : Option Nat}

theorem restrict_union (d : Disjoint U V) (l : List α) :
    (restrict (U ∪ V) l).length = (restrict U l).length + (restrict V l).length := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    by_cases h : x ∈ U
    · have b := Finset.disjoint_left.mp d h
      simp [h,b,ih,Nat.succ_add]
    · by_cases a : x ∈ V <;> simp [h,a,ih,Nat.add_assoc]

theorem Arc.own_count (D : Arc A) (front : D.team <+: l) (nd : l.Nodup)
    (left : A.team.card ≤ k) (right : k ≤ l.length) :
    (restrict A.team (l.take k)).length = A.team.card := by
  have f := prefix_of_prefix_length_le front (take_prefix k l)
    (show D.team.length ≤ (l.take k).length by rw [length_take_of_le right,D.team_size];exact left)
  rw [D.group_order f (nd.sublist (take_sublist _ _)),D.team_size]

theorem Arc.event_prefix (D : Arc A) (h : e ∈ D.events) : D.team <+: e.src :=
  (D.keep e h).trans (prefix_append _ _)

theorem Arc.event_left (D : Arc A) (h : e ∈ D.events) : A.team.card < e.gate := by
  rw [← D.team_size]
  exact Nat.lt_succ_of_le (D.keep e h).length_le

theorem Move.gate_right (e : Move α) : e.gate < e.src.length := by
  simp only [Move.gate,Move.src,length_cons,length_append]
  omega

theorem comparable (ord : es.Pairwise (Earlier U)) (a : e ∈ es) (b : f ∈ es) :
    Earlier U e f ∨ Earlier U f e := by
  induction es with
  | nil => contradiction
  | cons d es ih =>
    obtain ⟨head,tail⟩ := pairwise_cons.mp ord
    rcases mem_cons.mp a with rfl|ea <;> rcases mem_cons.mp b with rfl|fb
    · exact .inl (fun _ => le_rfl)
    · exact .inl (head _ fb)
    · exact .inr (head _ ea)
    · exact ih tail ea fb

namespace Cycle
variable (K : Cycle X Y Z)
include K

theorem count_three_teams (l : List α) :
    (restrict (A.team ∪ B.team ∪ C.team) l).length =
      (restrict A.team l).length + (restrict B.team l).length + (restrict C.team l).length := by
  rw [restrict_union (Finset.disjoint_union_left.mpr
    ⟨(K.chain.ca.disjoint K.size).symm,K.chain.bc.disjoint K.size⟩),
    restrict_union (K.chain.ab.disjoint K.size)]

theorem balance (all : A.team ∪ B.team ∪ C.team = s) (h : e ∈ X.events) :
    A.team.card + front B.team e.gate e.src + front C.team e.gate e.src = e.gate := by
  have b := K.count_three_teams (e.src.take e.gate)
  rw [all,restrict_all (fun x hx => (X.mem_e h).mp (mem_of_mem_take hx)),
    length_take_of_le e.gate_right.le,
    X.own_count (X.event_prefix h) (X.nd_e h) (X.event_left h).le e.gate_right.le] at b
  exact b.symm

/-- At the same gate, a B event changes the B count on successive
prefix lengths around the gate. A C event has equal B counts on these
prefixes. Equality at the middle length contradicts either time order. -/
theorem conflict (all : A.team ∪ B.team ∪ C.team = s)
    (he : e ∈ X.events) (hf : f ∈ X.events)
    (be : e.inner B.team) (cf : f.inner C.team) (same : e.gate = f.gate) :
    A.team.card + e.index B.team + f.index C.team ≠ e.gate := by
  intro eq
  have dis := Finset.disjoint_left.mp (K.chain.bc.disjoint K.size).symm
  obtain ⟨left,_,right⟩ := e.inner_parts B.team be
  obtain ⟨fl,fr⟩ := f.outside B.team ⟨dis cf.1,dis cf.2⟩
  have total := K.balance all hf
  rw [(f.inner_parts C.team cf).2.1] at total
  rw [same] at left right eq
  rcases comparable (X.run.earlier K.first_side.flow) he hf with a|a
  · have := a (f.gate-1)
    omega
  · have := a (f.gate+1)
    omega

theorem avoid (all : A.team ∪ B.team ∪ C.team = s) (t : Track X Z B.team p i m)
    (u : Track Y X C.team q j n) : Avoid A.team.card m n := by
  intro h hm j jm first second _ _ eq
  obtain ⟨e,he,be,rfl⟩ := t.first hm first
  obtain ⟨f,hf,cf,rfl⟩ := u.second jm second
  exact K.conflict all he hf be cf eq

end Cycle
end
end H28.Local
