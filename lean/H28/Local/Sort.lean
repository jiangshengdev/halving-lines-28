module

public import H28.Local.Walk

@[expose] public section

/-! Crossing a contiguous block and sorting between endpoint rows using only
the pairs for which those endpoints force an exchange. -/
namespace H28.Local

open List
variable {α : Type} {R : α → α → Prop} {u v : List α}
  {es : List (Move α)}

theorem Oriented.frame (h : Oriented R es) (a b : List α) :
    Oriented R (es.map (fun e => e.frame a b)) := by
  intro f hf
  obtain ⟨e,he,rfl⟩ := mem_map.mp hf
  exact h e he

theorem Oriented.mirror (h : Oriented R es) :
    Oriented (fun x y => R y x) (es.map Move.mirror) := by
  intro f hf
  obtain ⟨e,he,rfl⟩ := mem_map.mp hf
  exact h e he

theorem Oriented.undo (h : Oriented R es) :
    Oriented (fun x y => R y x) (es.reverse.map Move.undo) := by
  intro f hf
  obtain ⟨e,he,rfl⟩ := mem_map.mp hf
  exact h e (mem_reverse.mp he)

theorem Oriented.imp {S : α → α → Prop} (h : Oriented R es)
    (f : ∀ {x y}, R x y → S x y) : Oriented S es := fun e he => f (h e he)

theorem Run.gate_lt {e : Move α} (p : Run u es v) (he : e ∈ es) :
    e.gate < u.length := by
  rw [(p.event_perm he).length_eq]
  simp only [Move.src,Move.gate,length_append,length_cons]
  omega

theorem Run.bubble (a : List α) (x : α) (b : List α) :
    ∃ es, Run (a ++ x :: b) es (a ++ b ++ [x]) ∧
      Oriented (fun i j => i = x ∧ j ∈ b) es := by
  induction b generalizing a with
  | nil => exact ⟨[], by simp [Run.nil], by simp [Oriented]⟩
  | cons y b ih =>
    obtain ⟨es,p,o⟩ := ih (a ++ [y])
    let e : Move α := ⟨a,x,y,b⟩
    have p' : Run e.dst es (a ++ y :: b ++ [x]) := by simpa [e,Move.dst] using p
    refine ⟨e :: es,.cons e p',?_⟩
    intro f hf
    rcases mem_cons.mp hf with rfl|hf
    · exact ⟨rfl,mem_cons_self⟩
    · exact ⟨(o f hf).1,mem_cons_of_mem _ (o f hf).2⟩

theorem Run.arrange (p : u ~ v)
    (allowed : ∀ {x y}, Pre u x y → Pre v y x → R x y) :
    ∃ es, Run u es v ∧ Oriented R es := by
  induction v generalizing u with
  | nil =>
    obtain rfl := perm_nil.mp p
    exact ⟨[],.nil _,by simp [Oriented]⟩
  | cons y v ih =>
    obtain ⟨a,b,rfl⟩ := append_of_mem (p.mem_iff.mpr mem_cons_self)
    obtain ⟨fs,q,o⟩ := Run.bubble [] y a
    have r : Run (a ++ y :: b) (fs.reverse.map Move.undo |>.map (fun e => e.frame [] b))
        (y :: (a ++ b)) := by
      simpa using q.undo.frame [] b
    have ro : Oriented R (fs.reverse.map Move.undo |>.map (fun e => e.frame [] b)) := by
      refine (o.undo.frame [] b).imp ?_
      rintro x z ⟨rfl,hx⟩
      have hx' : x ∈ v := (r.perm.symm.trans p).cons_inv.mem_iff.mp (mem_append_left _ hx)
      exact allowed (Pre.join hx mem_cons_self) (Pre.cons.mpr (.inr ⟨rfl,hx'⟩))
    obtain ⟨gs,t,to⟩ := ih (r.perm.symm.trans p).cons_inv (by
      intro x z l k
      apply allowed _ (Pre.cons.mpr (.inl k))
      exact l.mono (Sublist.append (Sublist.refl _) (sublist_cons_self _ _)))
    exact ⟨_, r.trans (by simpa using t.frame [y] []),
      oriented_append.mpr ⟨ro,to.frame [y] []⟩⟩

end H28.Local
