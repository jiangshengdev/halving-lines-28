module

public import H28.Local.Front
public import H28.Translate

@[expose] public section

/-! Full physical column range and the optional first-column restriction.
The key ranges of the two sides are disjoint. Sorting by the key never
merges the last column on one side with the first on the other. -/
namespace H28.Local
open List Finite
noncomputable section
open scoped Classical

variable {α : Type} {s U : Finset α} {A B C : Leg s}
  {X : Arc A} {Y : Arc B} {Z : Arc C}
  {l r F : List α} {z : α} {e f : Move α} {es : List (Move α)}
  {k a b i lo cap : Nat} {j : Bool} {h : Hit}

def Move.mark (e : Move α) (U : Finset α) (second : Bool) : Hit :=
  ⟨second,e.gate,e.index U⟩

def marks (U : Finset α) (second : Bool) (es : List (Move α)) :=
  es.filterMap fun e => if e.inner U then some (e.mark U second) else none

theorem mem_marks : h ∈ marks U j es ↔ ∃ e ∈ es, e.inner U ∧ e.mark U j = h := by
  simp [marks,mem_filterMap]

theorem marks_keep (m : e.inner U) : marks U j (e::es) = e.mark U j :: marks U j es := by
  simp [marks,m]

theorem marks_skip (m : ¬e.inner U) : marks U j (e::es) = marks U j es := by
  simp [marks,m]

theorem marks_undo : marks U j (es.reverse.map Move.undo) = (marks U j es).reverse := by
  unfold marks
  rw [filterMap_map,filterMap_reverse]
  have eq : (fun e : Move α => if e.undo.inner U then some (e.undo.mark U j) else none) =
      (fun e => if e.inner U then some (e.mark U j) else none) := by
    funext e
    rw [show e.undo.inner U = e.inner U from propext and_comm]
    rfl
  exact congrArg List.reverse (congrArg (fun f => es.filterMap f) eq)

def fullKey (h : Hit) := if h.second then 51-(h.g-h.i) else h.g-h.i
def compatible (h q : Hit) := fullKey q < fullKey h → h.i+1 < q.i ∨ q.i+1 < h.i

structure Side (U : Finset α) (F l r : List α) (es : List (Move α)) : Prop where
  path : Run l es r
  flow : Flow U es
  size : l.length = 25
  group : (restrict U l).length = U.card
  left : F <+: l
  fixed : ∀ e ∈ es, F <+: e.l
  off : ∀ x ∈ F, x ∉ U

/-- A cap may be unrestricted, or come from the initial position of a
label outside the moving and permanent groups. -/
def Cap (U : Finset α) (F l : List α) (cap : Nat) :=
  cap = U.card ∨ ∃ z ∈ l, z ∉ F ∧ z ∉ U ∧ prior U l z = cap

namespace Side
variable (D : Side U F l r es)
include D

theorem range (he : e ∈ es) (m : e.inner U) :
    e.index U < U.card ∧ F.length ≤ e.shift U ∧ e.shift U + U.card < 26 := by
  have eq := (D.path.event_perm he).length_eq.symm.trans D.size
  have sz : (restrict U e.src).length = U.card :=
    ((D.path.event_perm he).filter _).length_eq.symm.trans D.group
  simp only [Move.src,length_append,length_cons] at eq
  rw [Move.src,restrict_append,restrict_cons,if_pos m.1,restrict_cons,if_pos m.2,
    length_append,length_cons,length_cons] at sz
  have tail := restrict_le U e.r
  obtain ⟨d,h⟩ := D.fixed e he
  have lead : F.length + (restrict U e.l).length ≤ e.l.length := by
    rw [← h,restrict_append,restrict_none D.off,nil_append,length_append]
    exact Nat.add_le_add_left (restrict_le _ _) _
  unfold Move.shift Move.index Move.gate
  omega

/-- At shift equal to the permanent length the two active slots are
already occupied by the moving group before any group outsider in l. -/
theorem first_cap (he : e ∈ es) (m : e.inner U) (start : e.shift U = F.length)
    (bound : Cap U F l cap) : e.index U < cap := by
  rcases bound with rfl|⟨z,hz,nf,nu,rfl⟩
  · exact (D.range he m).1
  have pos : l.idxOf z < l.length := idxOf_lt_length_iff.mpr hz
  have zafter : F.length ≤ l.idxOf z := by
    apply le_of_not_gt
    intro h
    apply nf
    rw [prefix_iff_eq_take.mp D.left]
    exact mem_take_iff_getElem.mpr ⟨_,lt_min_iff.mpr ⟨h,pos⟩,getElem_idxOf pos⟩
  have zero : front U F.length l = 0 := by
    rw [front,← prefix_iff_eq_take.mp D.left,restrict_none D.off];rfl
  have miss : front U (l.idxOf z+1) l = front U (l.idxOf z) l := by
    rw [front,front,take_succ_eq_append_getElem pos,getElem_idxOf pos,restrict_append,
      restrict_cons,if_neg nu]
    simp [restrict]
  have bound := D.path.decrease D.flow he (e.gate+1)
  rw [(e.inner_parts U m).2.2] at bound
  have g := e.shift_add U
  have earlier : e.gate+1 ≤ l.idxOf z := by
    by_contra! h
    have := front_gap U l zafter
    have := front_gap U l (i:=l.idxOf z+1) (j:=e.gate+1) (by omega)
    omega
  have := front_mono U l earlier
  unfold prior
  omega

theorem origin (small : ∀ e ∈ es, e.inner U → lo < e.gate) (b : Cap U F l cap)
    (hm : h ∈ marks U j es) :
    ∃ c ∈ side U.card F.length cap lo j, c.event h.i = h ∧ c.allows h.i = true ∧
      Transfer.columnKey c = fullKey h := by
  obtain ⟨e,m,t,rfl⟩ := mem_marks.mp hm
  obtain ⟨range,under,over⟩ := D.range m t
  let u := e.shift U - F.length
  have u_lt : u < 26 - F.length - U.card := by unfold u;omega
  have shift : F.length + u = e.shift U := Nat.add_sub_of_le under
  let c : Col := ⟨j,F.length + u,if u = 0 then cap else U.card,lo⟩
  refine ⟨c,mem_map.mpr ⟨u,mem_range.mpr u_lt,rfl⟩,?_,?_,?_⟩
  · simp only [c,Col.event,Move.mark,shift,e.shift_add]
  · unfold Col.allows
    apply decide_eq_true
    simp only [c,Move.mark,shift,e.shift_add]
    refine ⟨e.index_pos _,?_,small e m t⟩
    split
    · exact D.first_cap m t (by omega) b
    · exact range
  · simp only [Transfer.columnKey,c,shift,fullKey,Move.mark,Move.shift] <;> cases j <;> rfl

theorem order (second : Bool) :
    (marks U second es).Pairwise (fun a b => if second then compatible b a else compatible a b) := by
  apply pairwise_filterMap.mpr
  refine (D.path.earlier D.flow).imp_of_mem ?_
  intro e f he hf rel a ha b hb
  change (if e.inner U then some (e.mark U second) else none) = some a at ha
  change (if f.inner U then some (f.mark U second) else none) = some b at hb
  split at ha
  case isFalse => contradiction
  rename_i mi
  split at hb
  case isFalse => contradiction
  rename_i mj
  obtain rfl := Option.some.inj ha
  obtain rfl := Option.some.inj hb
  cases second
  · exact fun h => rel.separated mi mj h
  · have a := (D.range he mi).2.2
    have b := (D.range hf mj).2.2
    change compatible _ _
    intro h
    change 51 - e.shift U < 51 - f.shift U at h
    exact (rel.separated mi mj (by omega)).symm

end Side

namespace Cycle
variable (K : Cycle X Y Z)
include K

theorem first_side : Side B.team X.team X.start X.finish X.events := by
  refine ⟨X.run,fun _ h => K.right h,X.length_start.trans K.size,
    restrict_size X.nd (fun _ h => X.mem.mpr (B.team_sub h)),X.front,X.keep,?_⟩
  exact fun _ h => Finset.disjoint_left.mp (K.chain.ab.disjoint K.size) ((X.members _).mp h)

theorem second_side :
    Side B.team Z.team Z.finish Z.start (Z.events.reverse.map Move.undo) := by
  refine ⟨Z.run.undo,?_,Z.length_end.trans K.size,
    restrict_size Z.nd_end (fun _ h => Z.mem_end.mpr (B.team_sub h)),Z.back,?_,?_⟩
  · intro e h
    obtain ⟨f,hf,rfl⟩ := mem_map.mp h
    exact K.rot.rot.left (mem_reverse.mp hf)
  · intro e h
    obtain ⟨f,hf,rfl⟩ := mem_map.mp h
    exact Z.keep f (mem_reverse.mp hf)
  · exact fun _ h => Finset.disjoint_left.mp (K.chain.bc.disjoint K.size).symm ((Z.members _).mp h)

end Cycle
end
end H28.Local
