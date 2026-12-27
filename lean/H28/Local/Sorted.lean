module

public import H28.Local.Rows

@[expose] public section

/-! A sorted walk carries a witness column for each physical hit.
Some columns may be unused. Repeated hits in a column retain their order. -/
namespace H28.Local
open List Finite
noncomputable section
open scoped Classical

variable {α : Type} {s U : Finset α} {A B C : Leg s}
  {X : Arc A} {Y : Arc B} {Z : Arc C}
  {cs : List Col} {hs : List Hit} {v w : List Nat} {k a b lo : Nat}
  {p : Option Nat} {q t : Nat → Nat}

def Covered (cs : List Col) (hs : List Hit) :=
  ∀ h ∈ hs, ∃ c ∈ cs, c.event h.i = h ∧ c.allows h.i = true ∧ Transfer.columnKey c = fullKey h

theorem columns_order (k a b : Nat) (p : Option Nat) (lo : Nat) :
    (columns k a b p lo).Pairwise (fun c d => Transfer.columnKey c < Transfer.columnKey d) := by
  have eq : (columns k a b p lo).map Transfer.columnKey =
      (columns k a b none 0).map Transfer.columnKey := by
    simp [columns,side,map_reverse,map_map,Function.comp_def,Transfer.columnKey]
  change ((columns k a b p lo).Pairwise (fun c d => (· < ·) (Transfer.columnKey c) (Transfer.columnKey d)))
  exact pairwise_map.mp (eq ▸ (pairwise_map.mpr (Transfer.columns_strict k a b) :
    ((columns k a b none 0).map Transfer.columnKey).Pairwise (· < ·)))

theorem omit_columns (pre : List Col) (path : Finite.Walk cs v w hs) :
    Finite.Walk (pre ++ cs) v w hs := by
  induction pre with
  | nil => exact path
  | cons _ _ ih => exact .skip ih

theorem sorted_to_walk (path : Commute.Walk k Hit.i q hs t) (left : enc v = q)
    (right : enc w = t) (sv : v.length = k) (sw : w.length = k)
    (ord : hs.Pairwise (fun h j => fullKey h ≤ fullKey j))
    (strict : cs.Pairwise (fun c d => Transfer.columnKey c < Transfer.columnKey d))
    (cover : Covered cs hs) : Finite.Walk cs v w hs := by
  induction path generalizing v cs with
  | nil =>
    have eq := enc_ext (sv.trans sw.symm) (left.trans right.symm)
    simpa only [eq,append_nil] using omit_columns cs (Finite.Walk.stop w)
  | @cons p q e es lo hi rise _ ih =>
    obtain ⟨c,m,evt,legal,key⟩ := cover _ mem_cons_self
    obtain ⟨pre,post,rfl⟩ := append_of_mem m
    obtain ⟨_,tail,lt⟩ := pairwise_append.mp strict
    obtain ⟨before,after⟩ := pairwise_cons.mp ord
    have rest : Covered (c :: post) es := by
      intro h hh
      obtain ⟨d,hd,ed,ld,kd⟩ := cover h (mem_cons_of_mem e hh)
      refine ⟨d,(mem_append.mp hd).resolve_left ?_,ed,ld,kd⟩
      intro early
      have cmp := lt d early c mem_cons_self
      rw [key,kd] at cmp
      exact Nat.not_lt_of_ge (before h hh) cmp
    obtain ⟨u,asc,eq⟩ := enc_asc lo (hi.trans_eq sv.symm) (by rwa [left])
    have next := ih (eq.trans (congrArg (Commute.swap e.i) left)) right
      (asc.perm.length_eq.symm.trans sv) after tail rest
    have step := Finite.Walk.take asc legal next
    rw [evt] at step
    exact omit_columns pre step

theorem sorted_projection (path : Commute.Walk k Hit.i (enc (List.range k)) hs
    (enc (List.range k).reverse)) (indep : hs.Pairwise compatible)
    (cover : Covered (columns k a b p lo) hs) :
    ∃ fs, hs.Perm fs ∧ Commute.Stable fullKey hs fs ∧ Finite.Projection k a b p lo fs := by
  obtain ⟨fs,perm,ord,walk,stable⟩ := path.stable_sort (key:=fullKey) indep
  refine ⟨fs,perm,stable,sorted_to_walk walk rfl rfl (length_range) (by simp)
    ord (columns_order _ _ _ _ _) ?_⟩
  exact fun h m => cover h (perm.mem_iff.mpr m)

namespace Cycle
variable (K : Cycle X Y Z)
include K

theorem independent : (log X Z B.team).Pairwise compatible := by
  refine pairwise_append.mpr ⟨K.first_side.order false,?_,?_⟩
  · have h := K.second_side.order true
    rw [marks_undo,pairwise_reverse] at h
    exact h
  · intro h hh f hf
    obtain ⟨e,m,u,rfl⟩ := mem_marks.mp hh
    obtain ⟨d,n,v,rfl⟩ := mem_marks.mp hf
    have a := (K.first_side.range m u).2.2
    have undo : d.undo ∈ Z.events.reverse.map Move.undo :=
      mem_map.mpr ⟨d,mem_reverse.mpr n,rfl⟩
    have b := (K.second_side.range undo ⟨v.2,v.1⟩).2.2
    change d.shift B.team + B.team.card < 26 at b
    intro inv
    change 51 - d.shift B.team < e.shift B.team at inv
    omega

def MinGate (X : Arc A) (U : Finset α) (lo : Nat) :=
  ∀ e ∈ X.events, e.inner U → lo < e.gate

theorem cover (first : MinGate X B.team lo) (last : MinGate Z B.team lo)
    (cap : Cap B.team X.team X.start (p.elim B.team.card (B.team.card-·)))
    (cap' : Cap B.team Z.team Z.finish (p.getD B.team.card)) :
    Covered (columns B.team.card A.team.card C.team.card p lo) (log X Z B.team) := by
  rw [← X.team_size,← Z.team_size]
  intro h m
  rcases mem_append.mp m with a|b
  · obtain ⟨c,mc,info⟩ := K.first_side.origin first cap a
    exact ⟨c,mem_append.mpr (.inl mc),info⟩
  · have rev : ∀ e ∈ Z.events.reverse.map Move.undo, e.inner B.team → lo < e.gate := by
      intro e he hi
      obtain ⟨d,md,rfl⟩ := mem_map.mp he
      exact last d (mem_reverse.mp md) ⟨hi.2,hi.1⟩
    have mem : h ∈ marks B.team true (Z.events.reverse.map Move.undo) := by
      rw [marks_undo,mem_reverse]
      exact b
    obtain ⟨c,mc,info⟩ := K.second_side.origin rev cap' mem
    exact ⟨c,mem_append.mpr (.inr (mem_reverse.mpr mc)),info⟩

theorem project (first : MinGate X B.team lo) (last : MinGate Z B.team lo)
    (cap : Cap B.team X.team X.start (p.elim B.team.card (B.team.card-·)))
    (cap' : Cap B.team Z.team Z.finish (p.getD B.team.card)) :
    ∃ fs, (log X Z B.team).Perm fs ∧ Commute.Stable fullKey (log X Z B.team) fs ∧
      Finite.Projection B.team.card A.team.card C.team.card p lo fs :=
  sorted_projection K.scan K.independent (K.cover first last cap cap')

end Cycle
end
end H28.Local
