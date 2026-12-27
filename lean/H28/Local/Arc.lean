module

public import H28.Local.Splice

@[expose] public section

/-! Directions and the small-gate restriction after normalization. -/
namespace H28.Local
open List
noncomputable section
open scoped Classical

variable {α : Type} {s : Finset α} {A B C : Leg s} {X : Arc A} {Y : Arc B} {Z : Arc C}
  {u v : List α} {x y z : α} {e : Move α}

theorem prefix_closed (f : u <+: v) (n : v.Nodup) (h : Pre v x y) (m : y ∈ u) : x ∈ u := by
  obtain ⟨r,rfl⟩ := f
  rcases Pre.append.mp h with a|b|c
  · exact a.left
  · exact ((nodup_parts n).2.2 _ m b.right).elim
  · exact c.1

namespace Arc
variable (X : Arc A)

theorem nd : X.start.Nodup := X.source.nodup_iff.mpr (row_nodup _ _)
theorem nd_end : X.finish.Nodup := X.run.perm.nodup_iff.mp X.nd
theorem nd_e (h : e ∈ X.events) : e.src.Nodup := (X.run.event_perm h).nodup_iff.mp X.nd
theorem mem : x ∈ X.start ↔ x ∈ s := X.source.mem_iff.trans (mem_row A)
theorem mem_end : x ∈ X.finish ↔ x ∈ s := X.run.perm.mem_iff.symm.trans X.mem
theorem mem_e (h : e ∈ X.events) : x ∈ e.src ↔ x ∈ s :=
  (X.run.event_perm h).mem_iff.symm.trans X.mem
theorem team_nd : X.team.Nodup := X.nd.sublist X.front.sublist
theorem team_size : X.team.length = A.team.card := by
  have eq : X.team.toFinset = A.team := by ext x; rw [List.mem_toFinset,X.members]
  rw [← List.toFinset_card_of_nodup X.team_nd,eq]
theorem length_start : X.start.length = s.card := X.source.length_eq.trans (row_length _ _)
theorem length_end : X.finish.length = s.card := X.run.perm.length_eq.symm.trans X.length_start

theorem body_away (h : e ∈ X.events) : e.x ∉ A.team ∧ e.y ∉ A.team := by
  have n := (nodup_parts (X.nd_e h)).2.2
  exact ⟨fun m => n _ ((X.keep e h).subset ((X.members _).mpr m)) mem_cons_self,
    fun m => n _ ((X.keep e h).subset ((X.members _).mpr m)) (mem_cons_of_mem _ mem_cons_self)⟩

def Small (U : Finset α) : Prop := ∀ d ∈ X.events, d.x ∈ U → d.y ∈ U → 11 < d.gate

end Arc

namespace Cycle
variable (K : Cycle X Y Z)
include K

theorem rot : Cycle Y Z X := by
  refine ⟨K.chain.rot,K.size,K.bc,K.ca,K.ab,fun a b => ?_⟩
  have := K.once a b
  omega

theorem simple : Simple X.events := fun a b => by have := K.once a b;omega

theorem directed (h : e ∈ X.events) : Pre X.start e.x e.y ∧ Pre X.finish e.y e.x :=
  X.run.forward (X.run.oriented K.simple) (fun h => h.asymm X.nd) h

theorem right (h : e ∈ X.events) (y : e.y ∈ B.team) : e.x ∈ B.team := by
  have pre : Pre Y.start e.x e.y := by rw [← K.ab,Pre.reverse];exact (K.directed h).2
  exact (Y.members _).mp (prefix_closed Y.front Y.nd pre ((Y.members _).mpr y))

theorem left (h : e ∈ X.events) (x : e.x ∈ C.team) : e.y ∈ C.team := by
  have pre : Pre Z.finish e.y e.x := by
    rw [← Pre.reverse,K.ca]
    exact (K.directed h).1
  exact (Z.members _).mp (prefix_closed Z.back Z.nd_end pre ((Z.members _).mpr x))

/-- An internal small event in the right-moving group certifies an
internal gate-11 entrant on the original leg. -/
theorem right_small (bound : A.inside B.team 11 = 0) : X.Small B.team := by
  intro d hd _ hy
  by_contra! lo
  obtain ⟨t,a,g,v⟩ := (X.small d hd lo).2
  have pos : 0 < A.inside B.team 11 :=
    A.mass_pos.mpr ⟨t,a,d.y,g,K.chain.right g hy,hy,v⟩
  omega

/-- The dual charge is an internal gate-11 exit. -/
theorem left_small (bound : A.inside C.team 11 = 0) : X.Small C.team := by
  intro d hd hx _
  by_contra! lo
  obtain ⟨t,b,g,v⟩ := (X.small d hd lo).1
  have pos : 0 < A.inside C.team 11 :=
    A.mass_pos.mpr ⟨t,d.x,b,g,hx,K.chain.from_left g hx,v⟩
  omega

theorem free_small (P : Free A B C z) : X.Small B.team ∧ Z.Small B.team :=
  ⟨K.right_small P.none_small.1,K.rot.rot.left_small P.rot.rot.none_small.2⟩

/-- At least two of the three groups may be restricted at small gates on
both sides. This is a cover, so the unrestricted group may also avoid them. -/
theorem full_small (P : Full A B C) :
    (X.Small B.team ∧ Z.Small B.team) ∧ (Y.Small C.team ∧ X.Small C.team) ∨
    (Y.Small C.team ∧ X.Small C.team) ∧ (Z.Small A.team ∧ Y.Small A.team) ∨
    (Z.Small A.team ∧ Y.Small A.team) ∧ (X.Small B.team ∧ Z.Small B.team) := by
  have := P.small_total
  by_cases ha : C.inside A.team 11 + B.inside A.team 11 = 0
  · have a := And.intro (K.rot.rot.right_small (by omega)) (K.rot.left_small (by omega))
    by_cases hb : X.Small B.team ∧ Z.Small B.team
    · exact .inr (.inr ⟨a,hb⟩)
    have hb' : A.inside B.team 11 + C.inside B.team 11 ≠ 0 :=
      fun _ => hb ⟨K.right_small (by omega),K.rot.rot.left_small (by omega)⟩
    exact .inr (.inl ⟨⟨K.rot.right_small (by omega),K.left_small (by omega)⟩,a⟩)
  · exact .inl ⟨⟨K.right_small (by omega),K.rot.rot.left_small (by omega)⟩,
      ⟨K.rot.right_small (by omega),K.left_small (by omega)⟩⟩

end Cycle
end
end H28.Local
