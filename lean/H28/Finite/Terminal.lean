module

public import H28.Finite.Totals

@[expose] public section

/-!
The two remaining length triples need no assumptions about optimality or
the lookup tables. The hypotheses are precisely the three projections, 47
internal central events, and the three exclusions at complementary indices.
-/
set_option autoImplicit false
namespace H28.Finite

open Profile

private theorem one_band {k a b t tags hs}
    (data : Included k a b t [⟨t,tags⟩]) (p : Projection k a b none 0 hs) :
    weight hs ≤ t ∧ (t ≤ weight hs → mask hs ∈ tags) := by
  by_cases h : t ≤ weight hs
  · obtain ⟨u,hu,hw,hm⟩ := data hs p h
    rw [List.mem_singleton] at hu
    subst u
    exact ⟨Nat.le_of_eq hw,fun _ => hm⟩
  · exact ⟨by omega,fun q => (h q).elim⟩

private theorem two_bands {k a b t xs ys hs}
    (data : Included k a b t [⟨t,xs⟩,⟨t+1,ys⟩]) (p : Projection k a b none 0 hs) :
    weight hs ≤ t+1 ∧ (weight hs = t → mask hs ∈ xs) ∧
    (weight hs = t+1 → mask hs ∈ ys) := by
  by_cases h : t ≤ weight hs
  · obtain ⟨u,hu,hw,hm⟩ := data hs p h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl <;> simp only at hw hm
    · exact ⟨by omega, fun _ => hm, fun e => by omega⟩
    · exact ⟨by omega, fun e => by omega, fun _ => hm⟩
  · exact ⟨by omega, fun e => by omega, fun e => by omega⟩

private theorem terminal799 (p₀ p₁ p₂ : List Hit)
    (h₀ : Projection 7 9 9 none 0 p₀)
    (h₁ : Projection 9 7 9 none 0 p₁)
    (h₂ : Projection 9 9 7 none 0 p₂)
    (n : mid p₀ + mid p₁ + mid p₂ = 47)
    (a₀ : Avoid 7 p₁ p₂) (a₁ : Avoid 9 p₂ p₀) (a₂ : Avoid 9 p₀ p₁) : False := by
  have total := high (by decide) (by decide) (by decide) (by decide) h₀ h₁ h₂ n a₀ a₁ a₂
  obtain ⟨b₀,m₀⟩ := one_band (tags:=P799.band19) P799.included h₀
  obtain ⟨b₁,m₁⟩ := one_band (tags:=P979.band29) P979.included h₁
  obtain ⟨b₂,m₂⟩ := one_band (tags:=P997.band29) P997.included h₂
  exact reject (w:=77) (by rw [row799]; decide) (by omega) n a₀ a₁ a₂
    (m₀ (by omega)) (m₁ (by omega)) (m₂ (by omega))

private theorem terminal889 (p₀ p₁ p₂ : List Hit)
    (h₀ : Projection 8 9 8 none 0 p₀)
    (h₁ : Projection 8 8 9 none 0 p₁)
    (h₂ : Projection 9 8 8 none 0 p₂)
    (n : mid p₀ + mid p₁ + mid p₂ = 47)
    (a₀ : Avoid 8 p₁ p₂) (a₁ : Avoid 8 p₂ p₀) (a₂ : Avoid 9 p₀ p₁) : False := by
  have total := high (by decide) (by decide) (by decide) (by decide) h₀ h₁ h₂ n a₀ a₁ a₂
  obtain ⟨b₀,x₀,y₀⟩ := two_bands (xs:=P898.band23) (ys:=P898.band24) P898.included h₀
  obtain ⟨b₁,x₁,y₁⟩ := two_bands (xs:=P889.band23) (ys:=P889.band24) P889.included h₁
  obtain ⟨b₂,x₂,y₂⟩ := two_bands (xs:=P988.band29) (ys:=P988.band30) P988.included h₂
  by_cases q₀ : weight p₀ = 23
  · exact reject (w:=77) (by rw [row889_100]; decide) (by omega) n a₀ a₁ a₂
      (x₀ q₀) (y₁ (by omega)) (y₂ (by omega))
  by_cases q₁ : weight p₁ = 23
  · exact reject (w:=77) (by rw [row889_010]; decide) (by omega) n a₀ a₁ a₂
      (y₀ (by omega)) (x₁ q₁) (y₂ (by omega))
  by_cases q₂ : weight p₂ = 29
  · exact reject (w:=77) (by rw [row889_001]; decide) (by omega) n a₀ a₁ a₂
      (y₀ (by omega)) (y₁ (by omega)) (x₂ q₂)
  exact reject (w:=78) (by rw [row889_000]; decide) (by omega) n a₀ a₁ a₂
    (y₀ (by omega)) (y₁ (by omega)) (y₂ (by omega))

/-- Terminal exclusion in the orientation of the three arcs. -/
theorem terminal (k₀ k₁ k₂ : Nat) (p₀ p₁ p₂ : List Hit)
    (lengths : (k₀ = 7 ∧ k₁ = 9 ∧ k₂ = 9) ∨ (k₀ = 8 ∧ k₁ = 8 ∧ k₂ = 9))
    (h₀ : Projection k₀ k₂ k₁ none 0 p₀)
    (h₁ : Projection k₁ k₀ k₂ none 0 p₁)
    (h₂ : Projection k₂ k₁ k₀ none 0 p₂)
    (n : mid p₀ + mid p₁ + mid p₂ = 47)
    (a₀ : Avoid k₀ p₁ p₂) (a₁ : Avoid k₁ p₂ p₀) (a₂ : Avoid k₂ p₀ p₁) : False := by
  rcases lengths with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact terminal799 p₀ p₁ p₂ h₀ h₁ h₂ n a₀ a₁ a₂
  · exact terminal889 p₀ p₁ p₂ h₀ h₁ h₂ n a₀ a₁ a₂

end H28.Finite
