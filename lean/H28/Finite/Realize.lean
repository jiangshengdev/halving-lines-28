module

public import H28.Finite.Sparse

@[expose] public section

/-! An independent forward interpreter for attainment witnesses.
A nibble 0 advances one column. A positive nibble exchanges the
corresponding adjacent increasing pair. Unused columns may be empty. -/
set_option autoImplicit false
namespace H28.Finite.Realize

def swap : Nat → List Nat → Option (List Nat)
  | 0, x::y::r => if x < y then some (y::x::r) else none
  | j+1, x::r => (swap j r).map (x::·)
  | _, _ => none

theorem swap_sound {j v u} (ok : swap j v = some u) : Asc v (j+1) u := by
  induction j generalizing v u with
  | zero =>
    cases v with
    | nil => contradiction
    | cons x v =>
      cases v with
      | nil => contradiction
      | cons y r =>
        simp only [swap] at ok
        split at ok
        next lt =>
          cases ok
          exact Asc.mk [] r lt
        next => contradiction
  | succ j ih =>
    cases v with
    | nil => contradiction
    | cons x v =>
      rw [swap,Option.map_eq_some_iff] at ok
      obtain ⟨z,hz,rfl⟩ := ok
      cases ih hz with
      | mk l r lt => exact Asc.mk (x::l) r lt

def decode : Nat → Nat → List Nat
  | 0, _ => []
  | t+1, w => if w == 0 then [] else w%16 :: decode t (w/16)

def execute : List Nat → List Col → List Nat → Option (List Nat × List Hit)
  | [], _, v => some (v,[])
  | _::_, [], _ => none
  | 0::xs, _::cs, v => execute xs cs v
  | (j+1)::xs, c::cs, v =>
    if c.allows (j+1) then
      match swap j v with
      | none => none
      | some u => (execute xs (c::cs) u).map fun z => (z.1,c.event (j+1)::z.2)
    else none

theorem execute_sound {xs cs v u hs}
    (ok : execute xs cs v = some (u,hs)) : Walk cs v u hs := by
  induction xs generalizing cs v u hs with
  | nil =>
    rw [execute] at ok
    cases ok
    induction cs with
    | nil => exact .stop _
    | cons c cs ih => exact .skip ih
  | cons j xs ih =>
    cases cs with
    | nil => simp [execute] at ok
    | cons c cs =>
      cases j with
      | zero => exact .skip (ih ok)
      | succ j =>
        rw [execute] at ok
        split at ok
        next allow =>
          cases h : swap j v with
          | none => simp [h] at ok
          | some b =>
            simp only [h,Option.map_eq_some_iff] at ok
            obtain ⟨⟨w,t⟩,run,e⟩ := ok
            cases e
            exact .take (swap_sound h) allow (ih run)
        next => contradiction

def run (cols : List Col) (start : List Nat) (code : Nat) : Option (List Hit) :=
  match execute (decode 96 code) cols start with
  | some (u,hs) => if u == start.reverse then some hs else none
  | none => none

theorem run_sound {cols start code hs} (ok : run cols start code = some hs) :
    Walk cols start start.reverse hs := by
  unfold run at ok
  split at ok
  next u p e =>
    split at ok
    next eq =>
      have := eq_of_beq eq
      cases ok
      rw [← this]
      exact execute_sound e
    next => contradiction
  next => contradiction

open Profile

def single (k a b w : Nat) (x : Nat × Nat) : Bool :=
  match run (columns k a b none 0) (List.range k) x.2 with
  | some hs => weight hs == w && mask hs == x.1
  | none => false

def Attained (k a b w : Nat) (ms : List Nat) : Prop :=
  ∀ m ∈ ms, ∃ hs, Projection k a b none 0 hs ∧ weight hs = w ∧ mask hs = m

theorem attained {k a b w ms} (pairs : List (Nat × Nat))
    (match_list : pairs.map Prod.fst = ms)
    (ok : pairs.all (single k a b w) = true) : Attained k a b w ms := by
  intro m hm
  rw [← match_list] at hm
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hm
  have h := List.all_eq_true.mp ok x hx
  unfold single at h
  split at h
  next hs p =>
    simp only [Bool.and_eq_true,beq_iff_eq] at h
    exact ⟨hs,run_sound p,h⟩
  next => contradiction

def Exact (k a b t : Nat) (bands : List Band) : Prop :=
  Included k a b t bands ∧
  ∀ u ∈ bands, u.tags.Nodup ∧
    ∀ m, m ∈ u.tags ↔ ∃ hs, Projection k a b none 0 hs ∧ weight hs = u.w ∧ mask hs = m

theorem exact_of {k a b t bands}
    (upper : Included k a b t bands)
    (distinct : ∀ u ∈ bands, ∀ v ∈ bands, u.w = v.w → u = v)
    (lower : ∀ u ∈ bands, t ≤ u.w ∧ u.tags.Nodup ∧ Attained k a b u.w u.tags) :
    Exact k a b t bands := by
  refine ⟨upper,?_⟩
  intro u hu
  obtain ⟨tu,nd,att⟩ := lower u hu
  refine ⟨nd,fun m => ⟨att m,?_⟩⟩
  rintro ⟨hs,hp,hw,rfl⟩
  obtain ⟨v,hv,eq,mv⟩ := upper hs hp (by omega)
  exact (distinct u hu v hv (hw.symm.trans eq)).symm ▸ mv

end H28.Finite.Realize
