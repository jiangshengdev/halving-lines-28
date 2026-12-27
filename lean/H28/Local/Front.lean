module

public import H28.Local.Arc

@[expose] public section

/-! Prefix counts on explicit rows. No clipping of columns is needed for
the normalized runs, since the permanent prefix stays to the left. -/
namespace H28.Local
open List
noncomputable section
open scoped Classical

variable {α : Type} {s U : Finset α} {A B C : Leg s}
  {X : Arc A} {Y : Arc B} {Z : Arc C}
  {l r p : List α} {x y z : α} {e f : Move α} {es : List (Move α)} {i j : Nat}

def restrict (U : Finset α) (l : List α) := l.filter (fun x => decide (x ∈ U))
def front (U : Finset α) (k : Nat) (l : List α) := (restrict U (l.take k)).length
def prior (U : Finset α) (l : List α) (z : α) := front U (l.idxOf z) l

@[simp] theorem restrict_append :
    restrict U (l ++ r) = restrict U l ++ restrict U r := filter_append _ _
@[simp] theorem restrict_cons :
    restrict U (x :: l) = if x ∈ U then x :: restrict U l else restrict U l := by
  by_cases h : x ∈ U <;> simp [restrict,h]
@[simp] theorem restrict_reverse : restrict U l.reverse = (restrict U l).reverse := filter_reverse
@[simp] theorem mem_restrict : x ∈ restrict U l ↔ x ∈ l ∧ x ∈ U := by simp [restrict]

theorem restrict_none (h : ∀ x ∈ l, x ∉ U) : restrict U l = [] := by
  apply filter_eq_nil_iff.mpr
  simpa using h

theorem restrict_all (h : ∀ x ∈ l, x ∈ U) : restrict U l = l := by
  apply filter_eq_self.mpr
  simpa using h

theorem restrict_sub (U : Finset α) (l : List α) : restrict U l <+ l := filter_sublist
theorem restrict_le (U : Finset α) (l : List α) : (restrict U l).length ≤ l.length :=
  (restrict_sub _ _).length_le

theorem restrict_size (n : l.Nodup) (all : ∀ x ∈ U, x ∈ l) : (restrict U l).length = U.card := by
  have eq : (restrict U l).toFinset = U := by
    ext x
    rw [List.mem_toFinset,mem_restrict]
    exact ⟨And.right,fun m => ⟨all _ m,m⟩⟩
  rw [← List.toFinset_card_of_nodup (n.sublist (restrict_sub U l)),eq]

theorem front_mono (U : Finset α) (l : List α) (h : i ≤ j) :
    front U i l ≤ front U j l := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le h
  simp only [front,take_add,restrict_append,length_append]
  omega

theorem front_gap (U : Finset α) (l : List α) (h : i ≤ j) :
    front U j l + i ≤ front U i l + j := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le h
  simp only [front,take_add,restrict_append,length_append]
  have h := restrict_le U ((l.drop i).take b)
  rw [length_take] at h
  omega

theorem prior_split (n : (l ++ z :: r).Nodup) :
    prior U (l ++ z :: r) z = (restrict U l).length := by
  have h : z ∉ l := fun hz => (nodup_parts n).2.2 _ hz mem_cons_self
  rw [prior,idxOf_append_of_notMem h,idxOf_cons_self,Nat.add_zero,front,take_append_length]

theorem prior_reverse (n : l.Nodup) (m : z ∈ l) (off : z ∉ U) :
    prior U l z + prior U l.reverse z = (restrict U l).length := by
  obtain ⟨a,b,rfl⟩ := append_of_mem m
  have nr := (reverse_perm _).nodup_iff.mpr n
  have eq : (a ++ z :: b).reverse = b.reverse ++ z :: a.reverse := by simp
  rw [eq] at nr ⊢
  rw [prior_split n,prior_split nr,restrict_reverse,length_reverse,
    restrict_append,restrict_cons,if_neg off,length_append]

def Move.index (e : Move α) (U : Finset α) := (restrict U e.l).length + 1
def Move.shift (e : Move α) (U : Finset α) := e.gate - e.index U
def Move.inner (e : Move α) (U : Finset α) := e.x ∈ U ∧ e.y ∈ U

namespace Move
variable (e : Move α) (U : Finset α)

theorem index_le : e.index U ≤ e.gate := Nat.succ_le_succ (restrict_le _ _)
theorem shift_add : e.shift U + e.index U = e.gate := Nat.sub_add_cancel (e.index_le U)
theorem index_pos : 0 < e.index U := Nat.succ_pos _

theorem parts : front U (e.gate-1) e.src = (restrict U e.l).length ∧
    front U e.gate e.src = (restrict U e.l).length + hit (e.x ∈ U) ∧
    front U (e.gate+1) e.src = (restrict U e.l).length + hit (e.x ∈ U) + hit (e.y ∈ U) := by
  unfold front gate src
  rw [Nat.add_sub_cancel,take_append_length,take_length_add_append 1,show e.l.length+1+1=e.l.length+2 by omega,
    take_length_add_append 2]
  by_cases a : e.x ∈ U <;> by_cases b : e.y ∈ U <;>
    simp [a,b,hit,restrict, Nat.add_assoc]

theorem inner_parts (m : e.inner U) :
    front U (e.gate-1) e.src + 1 = e.index U ∧ front U e.gate e.src = e.index U ∧
      front U (e.gate+1) e.src = e.index U + 1 := by
  obtain ⟨a,b,c⟩ := e.parts U
  rw [a,b,c,hit_yes m.1,hit_yes m.2]
  exact ⟨rfl,rfl,rfl⟩

theorem outside (m : e.x ∉ U ∧ e.y ∉ U) :
    front U (e.gate-1) e.src = front U e.gate e.src ∧
      front U (e.gate+1) e.src = front U e.gate e.src := by
  obtain ⟨a,b,c⟩ := e.parts U
  rw [a,b,c,hit_no m.1,hit_no m.2]
  exact ⟨rfl,rfl⟩

theorem flow (k : Nat) (h : e.y ∈ U → e.x ∈ U) :
    front U k e.dst ≤ front U k e.src := by
  rcases lt_trichotomy k e.gate with lo|eq|hi
  · have le : k ≤ e.l.length := by unfold gate at lo;omega
    simp only [front,src,dst,take_append_of_le_length le,le_refl]
  · rw [eq,(e.parts U).2.1]
    exact le_trans (e.undo.parts U).2.1.le (Nat.add_le_add_left (hit_mono h) _)
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hi
    unfold front src dst gate
    rw [show e.l.length + 1 + 1 + j = e.l.length + (j+2) by omega,
      take_append,take_append]
    by_cases a : e.x ∈ U <;> by_cases b : e.y ∈ U <;>
      simp [a,b]

end Move

def Flow (U : Finset α) (es : List (Move α)) := ∀ e ∈ es, e.y ∈ U → e.x ∈ U
def Earlier (U : Finset α) (e f : Move α) :=
  ∀ k, front U k f.src ≤ front U k e.src

theorem Run.decrease (w : Run l es r) (h : Flow U es)
    (m : e ∈ es) (k : Nat) : front U k e.src ≤ front U k l := by
  induction w with
  | nil => contradiction
  | cons f r ih =>
    rcases mem_cons.mp m with rfl|m
    · exact le_rfl
    · exact (ih (fun d hd => h _ (mem_cons_of_mem _ hd)) m).trans
        (f.flow U k (h _ mem_cons_self))

theorem Run.earlier (w : Run l es r) (h : Flow U es) : es.Pairwise (Earlier U) := by
  induction w with
  | nil => exact .nil
  | cons e r ih =>
    have tail : Flow U _ := fun d hd => h _ (mem_cons_of_mem _ hd)
    exact .cons (fun d hd k => (r.decrease tail hd k).trans (e.flow U k (h _ mem_cons_self)))
      (ih tail)

theorem Earlier.separated (h : Earlier U e f) (a : e.inner U) (b : f.inner U)
    (inv : f.shift U < e.shift U) :
    e.index U + 1 < f.index U ∨ f.index U + 1 < e.index U := by
  obtain ⟨el,ec,_⟩ := e.inner_parts U a
  obtain ⟨_,fc,fr⟩ := f.inner_parts U b
  have cmp {i j : Nat} (lo : i ≤ j) : front U i f.src ≤ front U j e.src :=
    (h i).trans (front_mono U e.src lo)
  have s0 : f.gate ≤ e.gate → f.index U ≤ e.index U := by
    rw [← fc,← ec];exact cmp
  have s1 : f.gate < e.gate → f.index U + 1 ≤ e.index U := by
    rw [← fr,← ec];exact cmp
  have s2 : f.gate + 1 < e.gate → f.index U + 1 < e.index U := by
    intro h
    have := cmp (i:=f.gate+1) (j:=e.gate-1) (by omega)
    omega
  unfold Move.shift at inv
  omega

end
end H28.Local
