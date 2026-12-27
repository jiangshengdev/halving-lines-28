module

public import Std

@[expose] public section

/-!
Finite runs of adjacent exchanges. A move records both rows around the exchanged
pair, so a filtered subsequence of labels determines the local gate without
choosing ranks again. Physical and local gates are one-based.
-/
namespace H28.Local
set_option grind.warning false

open List
variable {α : Type}

def Pre (l : List α) (x y : α) : Prop := [x,y] <+ l

namespace Pre
variable {l q : List α} {x y z : α}

theorem mono (h : Pre l x y) (p : l <+ q) : Pre q x y := Sublist.trans h p

theorem left (h : Pre l x y) : x ∈ l := Sublist.subset h (by simp)
theorem right (h : Pre l x y) : y ∈ l := Sublist.subset h (by simp)
theorem ne (h : Pre l x y) (n : l.Nodup) : x ≠ y :=
  pairwise_iff_forall_sublist.mp n h

@[simp] theorem nil : ¬ Pre [] x y := by
  intro h
  have := h.left
  contradiction

theorem cons : Pre (z :: l) x y ↔ Pre l x y ∨ x = z ∧ y ∈ l := by
  simp only [Pre, sublist_cons_iff, cons.injEq, singleton_sublist]
  exact or_congr Iff.rfl ⟨fun ⟨_,⟨a,rfl⟩,b⟩ => ⟨a,singleton_sublist.mp b⟩,
    fun ⟨a,b⟩ => ⟨_,⟨a,rfl⟩,singleton_sublist.mpr b⟩⟩

theorem append : Pre (l ++ q) x y ↔ Pre l x y ∨ Pre q x y ∨ x ∈ l ∧ y ∈ q := by
  induction l with
  | nil => simp
  | cons z l ih =>
    simp only [cons_append, cons, ih, mem_append, mem_cons]
    grind

theorem join (hx : x ∈ l) (hy : y ∈ q) : Pre (l ++ q) x y :=
  append.mpr (.inr (.inr ⟨hx,hy⟩))

@[simp] theorem reverse : Pre l.reverse x y ↔ Pre l y x := by
  simp [Pre,sublist_reverse_iff]

theorem asymm (h : Pre l x y) (n : l.Nodup) : ¬ Pre l y x := by
  induction l with
  | nil => exact (nil h).elim
  | cons z l ih =>
    obtain ⟨hz,hn⟩ := nodup_cons.mp n
    rcases cons.mp h with hL|⟨rfl,_⟩
    · rintro h'
      rcases cons.mp h' with h'|⟨rfl,_⟩
      · exact ih hL hn h'
      · exact hz hL.right
    · rintro h'
      exact hz (by rcases cons.mp h' with h'|h'; exact h'.right; exact h'.2)

theorem total (hx : x ∈ l) (hy : y ∈ l) (d : x ≠ y) : Pre l x y ∨ Pre l y x := by
  induction l with
  | nil => contradiction
  | cons z l ih =>
    rcases mem_cons.mp hx with rfl|hxL
    · exact .inl (cons.mpr (.inr ⟨rfl,(mem_cons.mp hy).resolve_left (Ne.symm d)⟩))
    rcases mem_cons.mp hy with rfl|hy
    · exact .inr (cons.mpr (.inr ⟨rfl,hxL⟩))
    exact (ih hxL hy).imp (fun p => cons.mpr (.inl p)) (fun p => cons.mpr (.inl p))

end Pre

theorem nodup_parts {l q : List α} (h : (l ++ q).Nodup) :
    l.Nodup ∧ q.Nodup ∧ ∀ x ∈ l, x ∉ q := by
  obtain ⟨a,b,c⟩ := pairwise_append.mp h
  exact ⟨a,b,fun x hx hy => c x hx x hy rfl⟩

structure Move (α : Type) where
  l : List α
  x : α
  y : α
  r : List α

namespace Move
variable (e : Move α)

def src := e.l ++ e.x :: e.y :: e.r
def dst := e.l ++ e.y :: e.x :: e.r
def gate := e.l.length + 1

theorem perm : e.src ~ e.dst := (Perm.swap _ _ _).append_left _
theorem before : Pre e.src e.x e.y :=
  Pre.append.mpr (.inr (.inl (Pre.cons.mpr (.inr ⟨rfl, by simp⟩))))
theorem after : Pre e.dst e.y e.x :=
  Pre.append.mpr (.inr (.inl (Pre.cons.mpr (.inr ⟨rfl, by simp⟩))))

theorem persist {a b : α} (h : Pre e.src a b) (d : ¬ (a = e.x ∧ b = e.y)) :
    Pre e.dst a b := by
  simp only [src,dst,Pre.append,Pre.cons,mem_cons] at h ⊢
  grind

theorem prior {a b : α} (h : Pre e.dst a b) (d : ¬ (a = e.y ∧ b = e.x)) :
    Pre e.src a b := by
  exact persist ⟨e.l,e.y,e.x,e.r⟩ h d

def frame (p q : List α) : Move α := ⟨p ++ e.l, e.x, e.y, e.r ++ q⟩
@[simp] theorem frame_src (p q : List α) : (e.frame p q).src = p ++ e.src ++ q := by
  simp [frame,src]
@[simp] theorem frame_dst (p q : List α) : (e.frame p q).dst = p ++ e.dst ++ q := by
  simp [frame,dst]

def mirror : Move α := ⟨e.r.reverse, e.y, e.x, e.l.reverse⟩
@[simp] theorem mirror_src : e.mirror.src = e.src.reverse := by simp [mirror,src]
@[simp] theorem mirror_dst : e.mirror.dst = e.dst.reverse := by simp [mirror,dst]

def undo : Move α := ⟨e.l, e.y, e.x, e.r⟩
@[simp] theorem undo_src : e.undo.src = e.dst := rfl
@[simp] theorem undo_dst : e.undo.dst = e.src := rfl

end Move

inductive Run : List α → List (Move α) → List α → Prop where
  | nil (u : List α) : Run u [] u
  | cons (e : Move α) {es : List (Move α)} {v : List α} :
      Run e.dst es v → Run e.src (e :: es) v

def Oriented (R : α → α → Prop) (es : List (Move α)) : Prop :=
  ∀ e ∈ es, R e.x e.y

namespace Run
variable {u v w : List α} {es fs : List (Move α)} {e : Move α}
variable {R : α → α → Prop}

theorem one (e : Move α) : Run e.src [e] e.dst := .cons _ (.nil _)

theorem trans (p : Run u es v) (q : Run v fs w) : Run u (es ++ fs) w := by
  induction p with
  | nil => exact q
  | cons e _ ih => exact .cons e (ih q)

theorem perm (p : Run u es v) : u ~ v := by
  induction p with
  | nil => exact .refl _
  | cons e _ ih => exact e.perm.trans ih

theorem event_perm (p : Run u es v) (he : e ∈ es) : u ~ e.src := by
  induction p with
  | nil => contradiction
  | cons f _ ih =>
    rcases mem_cons.mp he with rfl|he
    · exact .refl _
    · exact f.perm.trans (ih he)

theorem frame (p : Run u es v) (a b : List α) :
    Run (a ++ u ++ b) (es.map (fun e => e.frame a b)) (a ++ v ++ b) := by
  induction p with
  | nil => exact .nil _
  | cons e _ ih =>
    rw [map_cons, ← e.frame_src]
    exact .cons _ (by rw [e.frame_dst]; exact ih)

theorem mirror (p : Run u es v) :
    Run u.reverse (es.map Move.mirror) v.reverse := by
  induction p with
  | nil => exact .nil _
  | cons e _ ih =>
    rw [map_cons, ← e.mirror_src]
    exact .cons _ (by rw [e.mirror_dst]; exact ih)

theorem undo (p : Run u es v) : Run v (es.reverse.map Move.undo) u := by
  induction p with
  | nil => exact .nil _
  | cons e _ ih =>
    rw [reverse_cons,map_append]
    exact ih.trans (one e.undo)

theorem persist {x y : α} (p : Run u es v) (h : Pre u x y)
    (d : ∀ e ∈ es, ¬ (x = e.x ∧ y = e.y)) : Pre v x y := by
  induction p with
  | nil => exact h
  | cons e _ ih =>
    exact ih (e.persist h (d e (by simp))) (fun f hf => d f (mem_cons_of_mem _ hf))

theorem forward (p : Run u es v) (o : Oriented R es)
    (asym : ∀ {x y}, R x y → ¬ R y x) (he : e ∈ es) : Pre u e.x e.y ∧ Pre v e.y e.x := by
  induction p with
  | nil => contradiction
  | @cons f fs v t ih =>
    have d : ∀ g ∈ fs, ¬ (e.y = g.x ∧ e.x = g.y) := by
      intro g hg eq
      apply asym (o e he)
      rw [eq.1, eq.2]
      exact o g (mem_cons_of_mem _ hg)
    rcases mem_cons.mp he with rfl|he
    · exact ⟨e.before,t.persist e.after d⟩
    obtain ⟨h,k⟩ := ih (fun g hg => o g (mem_cons_of_mem _ hg)) he
    exact ⟨f.prior h (fun eq => asym (o e (mem_cons_of_mem _ he)) (by
      rw [eq.1,eq.2]; exact o f (by simp))), k⟩

end Run

theorem oriented_append {R : α → α → Prop} {es fs : List (Move α)} :
    Oriented R (es ++ fs) ↔ Oriented R es ∧ Oriented R fs := by
  simp [Oriented, or_imp, forall_and]

end H28.Local
