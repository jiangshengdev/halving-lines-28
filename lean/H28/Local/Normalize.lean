module

public import H28.Local.Trace

@[expose] public section

/-! Prefix normalization for an arbitrary finite run, including the empty run. -/
namespace H28.Local
open List
noncomputable section
open scoped Classical

variable {α : Type} {k : Nat} {R : α → α → Prop} {es : List (Move α)}
  {p q I E u v a b : List α}

theorem State.plan_length (s : State R p I E) (xs : List α) :
    (plan I xs ++ E).length = p.length :=
  (((plan_perm I xs).append_right _).trans s.rows.symm).length_eq

/-- Simulation of the core part of one arc. Below the cut the actual local
order is deliberately forgotten. The suffix is maintained slot for slot. -/
theorem simulate (r : Run u es v) (n : u.Nodup) (o : Oriented R es)
    (src : p ++ a = u) (dst : q ++ b = v)
    (pk : p.length = k) (qk : q.length = k) (s : State R p I E) :
    ∃ Z fs, State R q (fixed I (exits k es)) Z ∧
      Run ((plan I (exits k es) ++ E) ++ a) fs ((fixed I (exits k es) ++ Z) ++ b) ∧
      Oriented R fs ∧ Sim k E es fs := by
  induction r generalizing p a I E with
  | nil =>
    obtain ⟨rfl,rfl⟩ := append_inj (src.trans dst.symm) (pk.trans qk.symm)
    exact ⟨E,[],s,.nil _,by simp [Oriented],rfl,by simp⟩
  | @cons e es v rest ih =>
    have o' : Oriented R es := fun d hd => o d (mem_cons_of_mem _ hd)
    have oe := o e mem_cons_self
    have nn := e.perm.nodup_iff.mp n
    rcases Move.split_at src with ⟨d,rfl,rfl⟩|⟨rfl,rfl⟩|⟨d,rfl,rfl⟩
    · have lo : (d.frame [] a).gate < k := by
        have g := (Run.one d).gate_lt mem_cons_self
        change d.gate < k
        omega
      obtain ⟨Z,fs,h,t,hf,sim⟩ := ih nn o'
        (show d.dst ++ a = (d.frame [] a).dst by simp) dst
        (d.perm.length_eq.symm.trans pk) (s.inside rfl oe)
      rw [exits_skip (Nat.ne_of_lt lo)]
      exact ⟨Z,fs,h,t,hf,sim.skip lo⟩
    · have g : e.gate = k := by simpa [Move.gate] using pk
      have ns : (e.l ++ [e.y]).Nodup :=
        (nodup_parts (q:=e.x :: e.r) (by simpa [Move.dst] using nn)).1
      obtain ⟨Z,fs,h,t,hf,sim⟩ := ih nn o'
        (show (e.l ++ [e.y]) ++ e.x :: e.r = e.dst by simp [Move.dst]) dst
        (by simpa using pk) (s.cross ns)
      obtain ⟨A,B,pre,post,_,pass⟩ := s.prepare (exits k es)
      obtain ⟨gs,bub,info⟩ := Run.bubble A e.x B
      have len := s.plan_length (e.x :: exits k es)
      rw [pre,pk] at len
      let d : Move α := ⟨A ++ B,e.x,e.y,e.r⟩
      have dg : d.gate = k := by
        simp only [d,Move.gate,length_append,length_cons] at len ⊢
        omega
      let hs := gs.map (fun f => f.frame [] (e.y :: e.r))
      have path : Run ((A ++ e.x :: B) ++ e.y :: e.r) hs d.src := by
        simpa [hs,d,Move.src] using bub.frame [] (e.y :: e.r)
      have tail : Run d.dst fs ((fixed (I.erase e.x) (exits k es) ++ Z) ++ b) := by
        rw [← append_assoc (plan _ _) _ [e.y],post] at t
        simpa [d,Move.dst] using t
      have small : ∀ f ∈ hs, f.gate < k ∧ f.x = e.x ∧ f.y ∈ E := by
        intro f m
        obtain ⟨z,hz,rfl⟩ := mem_map.mp m
        exact ⟨show z.gate < k from len ▸ bub.gate_lt hz,(info _ hz).1,(pass _ (info _ hz).2).1⟩
      have ordered : Oriented R hs := by
        intro f m
        obtain ⟨z,hz,rfl⟩ := mem_map.mp m
        change R z.x z.y
        rw [(info z hz).1]
        exact (pass _ (info z hz).2).2
      rw [exits_keep g,pre,fixed]
      refine ⟨Z,hs ++ d::fs,h,path.trans (.cons d tail),oriented_append.mpr ⟨ordered,?_⟩,
        Sim.cross g sim dg rfl rfl small⟩
      intro z m
      rcases mem_cons.mp m with rfl|m
      · exact oe
      · exact hf _ m
    · have hi : k < (d.frame p []).gate := by
        simp only [Move.frame,Move.gate,length_append,pk]
        omega
      obtain ⟨Z,fs,h,t,hf,sim⟩ := ih nn o'
        (show p ++ d.dst = (d.frame p []).dst by simp) dst pk s
      let P := plan I (exits k es) ++ E
      have eq : P.length = k := (s.plan_length _).trans pk
      have dg : (d.frame P []).gate = (d.frame p []).gate := by
        simp only [Move.frame,Move.gate,length_append,eq,pk]
      rw [exits_skip (Nat.ne_of_gt hi)]
      refine ⟨Z,d.frame P [] :: fs,h,?_,?_,sim.high hi dg rfl rfl⟩
      · change Run (P ++ d.src) _ _
        rw [← append_nil (P ++ d.src),← d.frame_src]
        exact .cons _ (by rw [d.frame_dst,append_nil]; exact t)
      · intro z m
        rcases mem_cons.mp m with rfl|m
        · exact oe
        · exact hf _ m

/-- A protected prefix occurs even to the left of the moving pair at every
step. As a consequence no member of that prefix takes part in this run. -/
theorem Run.protect (r : Run u es v) (left : p <+: u)
    (guard : ∀ e ∈ es, e.gate ≤ p.length → e.x ∉ p) :
    ∀ e ∈ es, p <+: e.l := by
  induction r with
  | nil => simp
  | @cons e es v t ih =>
    have big : p.length < e.gate := by
      refine Nat.lt_of_not_ge ?_
      intro h
      apply guard e mem_cons_self h
      have g : e.l ++ [e.x] <+: p := by
        have q : e.l ++ [e.x] <+: e.src :=
          ⟨e.y :: e.r,by simp [Move.src]⟩
        exact prefix_of_prefix_length_le q left (by simpa [Move.gate] using h)
      exact g.subset (mem_append_right _ mem_cons_self)
    have le : p <+: e.l :=
      prefix_of_prefix_length_le left (prefix_append _ _) (by unfold Move.gate at big; omega)
    intro d hd
    rcases mem_cons.mp hd with rfl|hd
    · exact le
    · exact ih (le.trans (prefix_append _ _)) (fun f hf => guard f (mem_cons_of_mem _ hf)) _ hd

/-- The endpoint sorts are separate runs on the first k slots. They can
therefore be mirrored at the neighboring seams as independent blocks. -/
structure Normal (R : α → α → Prop) (k : Nat) (u v : List α) (es : List (Move α)) where
  p : List α
  a : List α
  q : List α
  b : List α
  lead : List α
  tail : List α
  init : List (Move α)
  body : List (Move α)
  last : List (Move α)
  src : p ++ a = u
  dst : q ++ b = v
  pk : p.length = k
  qk : q.length = k
  first : Run p init lead
  middle : Run (lead ++ a) body (tail ++ b)
  final : Run tail last q
  front : fixed p (exits k es) <+: lead
  back : fixed p (exits k es) <+: tail
  keep : ∀ e ∈ body, fixed p (exits k es) <+: e.l
  ordered : Oriented R (init ++ body ++ last)
  sim : Sim k [] es body

theorem Run.normalize (r : Run u es v) (n : u.Nodup)
    (fit : k ≤ u.length) (o : Oriented R es)
    (start : ∀ {x y}, Pre u x y → R x y) :
    Nonempty (Normal R k u v es) := by
  let p := u.take k
  let a := u.drop k
  let q := v.take k
  let b := v.drop k
  have su : p ++ a = u := take_append_drop _ _
  have sv : q ++ b = v := take_append_drop _ _
  have pk : p.length = k := by simp [p,Nat.min_eq_left fit]
  have qk : q.length = k := by simp [q,← r.perm.length_eq,Nat.min_eq_left fit]
  have nd : p.Nodup := n.sublist (take_sublist _ _)
  have init : ∀ {x y}, Pre p x y → R x y := fun h => start (h.mono (take_sublist _ _))
  obtain ⟨Z,fs,h,t,o',sim⟩ := simulate r n o su sv pk qk (State.start nd init)
  simp only [append_nil] at t
  obtain ⟨is,i,oi⟩ := Run.arrange (plan_perm p (exits k es)).symm
    (R:=R) (fun h _ => init h)
  obtain ⟨js,j,oj⟩ := Run.arrange h.rows.symm (R:=R) (fun x y => h.final x y)
  refine ⟨⟨p,a,q,b,_,_,is,fs,js,su,sv,pk,qk,i,t,j,fixed_plan _ _,prefix_append _ _,?_,
    oriented_append.mpr ⟨oriented_append.mpr ⟨oi,o'⟩,oj⟩,sim⟩⟩
  apply t.protect ((fixed_plan _ _).trans (prefix_append _ _))
  intro e he le hf
  have small := (fixed_sublist p (exits k es)).length_le
  exact (mem_fixed nd |>.mp hf).2 (sim.small e he (by omega)).1

end
end H28.Local
