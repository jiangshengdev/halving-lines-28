module

public import H28.Local.Accounting

@[expose] public section

/-! Convert the original directed legs into finite adjacent-swap runs. All
test functions of the ordered pair and physical gate have the same count.
There is no positivity hypothesis on the number of ticks. -/
namespace H28.Local
open List
noncomputable section
open scoped Classical
variable {α : Type} {s : Finset α} (A : Leg s) {x y : α} {t i : Nat}

def row (t : Nat) : List α := List.ofFn fun i : Fin s.card =>
  Classical.choose (A.w.has_rank (A.stamp t) i.isLt)

@[simp] theorem row_length (t : Nat) : (row A t).length = s.card := length_ofFn

theorem row_at (hi : i < (row A t).length) :
    (row A t)[i] ∈ s ∧ A.rank t (row A t)[i] = i := by
  unfold row
  erw [List.getElem_ofFn]
  exact Classical.choose_spec (A.w.has_rank (A.stamp t) (show i < s.card by simpa using hi))

theorem row_get (hx : x ∈ s) (hi : i < (row A t).length) (h : A.rank t x = i) :
    (row A t)[i] = x := A.rank_inj t (row_at A hi).1 hx ((row_at A hi).2.trans h.symm)

@[simp] theorem mem_row : x ∈ row A t ↔ x ∈ s := by
  rw [mem_iff_getElem]
  constructor
  · rintro ⟨i,h,rfl⟩
    exact (row_at A h).1
  · intro h
    exact ⟨_,by rw [row_length];exact A.rank_bound h _,row_get A h _ rfl⟩

theorem mem_row_take {k : Nat} : x ∈ (row A t).take k ↔ x ∈ s ∧ A.rank t x < k := by
  rw [mem_take_iff_getElem]
  constructor
  · rintro ⟨i,h,rfl⟩
    obtain ⟨a,b⟩ := lt_min_iff.mp h
    exact ⟨(row_at A b).1,((row_at A b).2.trans_lt a)⟩
  · rintro ⟨h,l⟩
    exact ⟨_,lt_min_iff.mpr ⟨l,by rw [row_length];exact A.rank_bound h _⟩,row_get A h _ rfl⟩

theorem row_nodup (t : Nat) : (row A t).Nodup := by
  apply pairwise_iff_getElem.mpr
  intro i j hi hj lt
  exact fun h => (lt.ne (((row_at A hi).2.symm.trans (congrArg (A.rank t) h)).trans
    (row_at A hj).2))

theorem row_pre : Pre (row A t) x y ↔ A.R t x y := by
  have h : (row A t).Pairwise (A.R t) := by
    apply pairwise_iff_getElem.mpr
    intro i j hi hj lt
    rw [← A.rank_cmp (row_at A hi).1 (row_at A hj).1,(row_at A hi).2,(row_at A hj).2]
    exact lt
  have a : ∀ {x y}, Pre (row A t) x y → A.R t x y := pairwise_iff_forall_sublist.mp h
  refine ⟨a,fun r => ?_⟩
  exact (Pre.total ((mem_row A).mpr (A.domain r).1) ((mem_row A).mpr (A.domain r).2)
    (A.ne r)).resolve_right (fun p => A.asymm r (a p))

theorem reverse_seam {B : Leg s} (h : Seam A B) :
    (row A A.len).reverse = row B 0 := by
  refine ext_getElem (by simp) ?_
  intro i hi hj
  rw [getElem_reverse]
  have k : (row A A.len).length - 1 - i < (row A A.len).length := by
    rw [length_reverse] at hi
    omega
  obtain ⟨m,r⟩ := row_at A k
  symm
  apply row_get B m hj
  have := h.ranks m
  have len := row_length A A.len
  rw [row_length] at hj
  omega

theorem row_move (e : A.step t x y) :
    ∃ m : Move α, m.src = row A t ∧ m.dst = row A (t+1) ∧
      m.x = x ∧ m.y = y ∧ m.gate = A.rank t y := by
  obtain ⟨hx,hy⟩ := A.domain e.2.1
  obtain ⟨g,gx,gy⟩ := A.exchange e
  let j := A.rank t x
  have jl : j+1 < s.card := g ▸ A.rank_bound hy t
  have stable {i : Nat} (hi : i < (row A t).length) (hj : i < (row A (t+1)).length)
      (off : i < j ∨ j+1 < i) : (row A t)[i] = (row A (t+1))[i] := by
    obtain ⟨a,b⟩ := row_at A hi
    have nx : (row A t)[i] ≠ x := fun eq => by rw [eq] at b;unfold j at off;omega
    have ny : (row A t)[i] ≠ y := fun eq => by rw [eq] at b;unfold j at off;omega
    exact (row_get A a hj ((A.unchanged e nx ny).trans b)).symm
  have pre : (row A t).take j = (row A (t+1)).take j := by
    apply ext_getElem (by simp)
    intro i hi hj
    rw [getElem_take,getElem_take]
    exact stable _ _ (.inl (lt_min_iff.mp ((length_take.symm ▸ hi) :
      i < min j (row A t).length)).1)
  have post : (row A t).drop (j+2) = (row A (t+1)).drop (j+2) := by
    apply ext_getElem (by simp)
    intro i hi hj
    rw [getElem_drop,getElem_drop]
    exact stable _ _ (.inr (by omega))
  have cut (u : Nat) (a b : α) (ha : a ∈ s) (hb : b ∈ s)
      (ra : A.rank u a = j) (rb : A.rank u b = j+1) :
      (row A u).take j ++ a :: b :: (row A u).drop (j+2) = row A u := by
    have h₁ : j < (row A u).length := by rw [row_length];omega
    have h₂ : j+1 < (row A u).length := by rw [row_length];omega
    rw [← row_get A hb h₂ rb, getElem_cons_drop h₂,← row_get A ha h₁ ra,
      getElem_cons_drop h₁,take_append_drop]
  refine ⟨⟨(row A t).take j,x,y,(row A t).drop (j+2)⟩,cut t x y hx hy rfl g,?_,rfl,rfl,?_⟩
  · simp only [Move.dst,pre,post]
    exact cut _ y x hy hx gy gx
  · simp only [Move.gate,length_take,row_length]
    unfold j
    omega

theorem row_idle (ht : t < A.len) (none : ¬ ∃ x y, A.step t x y) :
    row A t = row A (t+1) := by
  refine ext_getElem (by simp) ?_
  intro i h k
  exact (row_get A (row_at A h).1 k ((A.idle_rank ht none _).trans (row_at A h).2)).symm

theorem lift_leg :
    ∃ es, Run (row A 0) es (row A A.len) ∧
      ∀ F, tally F es = A.mass F := by
  unfold Leg.mass
  apply along (a:=0) (Nat.zero_le _) (fun t =>
    ∃ es, Run (row A 0) es (row A t) ∧ ∀ F, tally F es = span 0 t (A.atom F))
  · exact ⟨[],.nil _,by simp⟩
  intro t lo hi old
  obtain ⟨es,r,c⟩ := old
  by_cases h : ∃ x y, A.step t x y
  · obtain ⟨x,y,e⟩ := h
    obtain ⟨d,u,v,a,b,k⟩ := row_move A e
    refine ⟨es ++ [d],r.trans (by rw [← u,← v];exact Run.one d),?_⟩
    intro F
    rw [tally_add,c,tally_cons,tally_nil,span.succ lo,A.atom_step e,a,b,k,Nat.add_zero]
  · refine ⟨es,by rw [← row_idle A hi h];exact r,?_⟩
    intro F
    rw [c,span.succ lo,A.atom_idle h,Nat.add_zero]

end
end H28.Local
