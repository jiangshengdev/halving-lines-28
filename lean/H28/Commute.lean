module

public import Std

@[expose] public section

/-!
A column sort for adjacent exchanges. A gate numbered `i` acts on slots
`i-1` and `i`. Only strict inversions of the column keys will be exchanged,
so the subsequence at each fixed key is preserved, including repetitions.
-/
namespace H28.Commute

def swap (i : Nat) (p : Nat → Nat) : Nat → Nat :=
  fun r => if r = i-1 then p i else if r = i then p (i-1) else p r

inductive Walk {β : Type} (k : Nat) (slot : β → Nat) :
    (Nat → Nat) → List β → (Nat → Nat) → Prop
  | nil {p} : Walk k slot p [] p
  | cons {p q e es} (lo : 1 ≤ slot e) (hi : slot e < k)
      (rise : p (slot e - 1) < p (slot e))
      (tail : Walk k slot (swap (slot e) p) es q) :
      Walk k slot p (e :: es) q

variable {β : Type} {k : Nat} {slot key : β → Nat} {p q r : Nat → Nat}
  {es fs : List β} {x y : β}

theorem Walk.append (h : Walk k slot p es q) (g : Walk k slot q fs r) :
    Walk k slot p (es ++ fs) r := by
  induction h with
  | nil => exact g
  | cons lo hi rise _ ih => exact .cons lo hi rise (ih g)

private theorem untouched {i j : Nat} (d : i + 1 < j ∨ j + 1 < i) (p : Nat → Nat) :
    swap i p (j-1) = p (j-1) ∧ swap i p j = p j := by
  simp only [swap, if_neg (show j-1 ≠ i-1 by omega), if_neg (show j-1 ≠ i by omega),
    if_neg (show j ≠ i-1 by omega), if_neg (show j ≠ i by omega), and_self]

theorem swap_comm {i j : Nat} (d : i + 1 < j ∨ j + 1 < i) (p : Nat → Nat) :
    swap j (swap i p) = swap i (swap j p) := by
  funext t
  by_cases ht : t = i-1 ∨ t = i
  · simp only [swap, if_neg (show t ≠ j-1 by omega), if_neg (show t ≠ j by omega),
      if_neg (show i-1 ≠ j-1 by omega), if_neg (show i-1 ≠ j by omega),
      if_neg (show i ≠ j-1 by omega), if_neg (show i ≠ j by omega)]
  · simp only [swap, if_neg (show t ≠ i-1 by omega), if_neg (show t ≠ i by omega),
      if_neg (show j-1 ≠ i-1 by omega), if_neg (show j-1 ≠ i by omega),
      if_neg (show j ≠ i-1 by omega), if_neg (show j ≠ i by omega)]

/-- Exchange two independent neighboring letters. The preconditions of each
letter survive the other letter, and the two-step endpoint is unchanged. -/
theorem Walk.exchange (h : Walk k slot p (x :: y :: es) q)
    (d : slot x + 1 < slot y ∨ slot y + 1 < slot x) :
    Walk k slot p (y :: x :: es) q := by
  cases h with
  | cons xl xh hx tail =>
    cases tail with
    | cons yl yh hy rest =>
      rw [swap_comm d] at rest
      rw [(untouched d p).1, (untouched d p).2] at hy
      refine .cons yl yh hy (.cons xl xh ?_ rest)
      rw [(untouched d.symm p).1, (untouched d.symm p).2]
      exact hx

/-- For every key the list of letters carrying that key is unchanged. -/
def Stable (key : β → Nat) (es fs : List β) : Prop :=
  ∀ c : Nat, es.filter (fun x => key x == c) = fs.filter (fun x => key x == c)

private theorem Stable.cons (x : β) (h : Stable key es fs) :
    Stable key (x :: es) (x :: fs) := by
  intro c
  simp only [List.filter_cons, h c]

private theorem stable_exchange (lt : key y < key x) :
    Stable key (x :: y :: es) (y :: x :: es) := by
  intro c
  by_cases eq : key x = c
  · have ne : key y ≠ c := by omega
    simp [List.filter_cons, eq, ne]
  · simp [List.filter_cons, eq]

/-- Insert the first letter into a sorted tail, passing only smaller keys.
The induction uses the new start state after each commutation. -/
private theorem insert_head (h : Walk k slot p (x :: es) q)
    (sorted : es.Pairwise (fun a b => key a ≤ key b))
    (indep : ∀ y ∈ es, key y < key x → slot x + 1 < slot y ∨ slot y + 1 < slot x) :
    ∃ fs, (x :: es).Perm fs ∧ fs.Pairwise (fun a b => key a ≤ key b) ∧
      Walk k slot p fs q ∧ Stable key (x :: es) fs := by
  induction es generalizing p with
  | nil => exact ⟨[x], .refl _, .cons (by simp) .nil, h, fun _ => rfl⟩
  | cons y es ih =>
    obtain ⟨before, rest⟩ := List.pairwise_cons.mp sorted
    by_cases lt : key y < key x
    · cases h.exchange (indep y List.mem_cons_self lt) with
      | cons lo hi rise tail =>
        obtain ⟨fs,perm,order,walk,stable⟩ :=
          ih tail rest (fun z hz => indep z (List.mem_cons_of_mem _ hz))
        refine ⟨y :: fs, (List.Perm.swap y x es).trans (perm.cons y),
          .cons ?_ order, .cons lo hi rise walk, ?_⟩
        · intro z hz
          rcases List.mem_cons.mp (perm.mem_iff.mpr hz) with rfl | hz
          · exact Nat.le_of_lt lt
          · exact before z hz
        · intro c
          exact (stable_exchange (es := es) lt c).trans (stable.cons y c)
    · refine ⟨x :: y :: es, .refl _, .cons ?_ sorted, h, fun _ => rfl⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact Nat.le_of_not_lt lt
      · exact Nat.le_trans (Nat.le_of_not_lt lt) (before z hz)

/-- A stable sort is possible whenever every inversion has disjoint gates. -/
theorem Walk.stable_sort (h : Walk k slot p es q)
    (indep : es.Pairwise (fun x y => key y < key x →
      slot x + 1 < slot y ∨ slot y + 1 < slot x)) :
    ∃ fs, es.Perm fs ∧ fs.Pairwise (fun x y => key x ≤ key y) ∧
      Walk k slot p fs q ∧ Stable key es fs := by
  induction h with
  | nil => exact ⟨[], .refl _, .nil, .nil, fun _ => rfl⟩
  | @cons p q x es lo hi rise _ ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp indep
    obtain ⟨fs,perm,order,walk,stable⟩ := ih tail
    obtain ⟨gs,perm',order',walk',stable'⟩ := insert_head
      (Walk.cons (e := x) (p := p) lo hi rise walk) order
      (fun y hy => head y (perm.mem_iff.mpr hy))
    exact ⟨gs, (perm.cons x).trans perm', order', walk',
      fun c => (stable.cons x c).trans (stable' c)⟩

theorem Walk.sort (h : Walk k slot p es q)
    (indep : es.Pairwise (fun x y => key y < key x →
      slot x + 1 < slot y ∨ slot y + 1 < slot x)) :
    ∃ fs, es.Perm fs ∧ fs.Pairwise (fun x y => key x ≤ key y) ∧ Walk k slot p fs q := by
  obtain ⟨fs,perm,order,walk,_⟩ := h.stable_sort indep
  exact ⟨fs,perm,order,walk⟩

end H28.Commute
