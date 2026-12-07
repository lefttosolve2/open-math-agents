import OMAStatements.S_mo_309449

-- Reduction mo-309449.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_309449_R1

open OMA.S_mo_309449

def H1 : Prop := ∀ (𝕜 : Type) [RCLike 𝕜], (∀ (f : Plane 𝕜 → 𝕜) (a : Plane 𝕜), AnalyticAt 𝕜 f a → ∀ j : ℕ,
        ∀ᶠ z : Plane 𝕜 in 𝓝 (0 : Plane 𝕜),
          HasSum (fun l : ℕ ↦ ∑ k ∈ Finset.range (l + 1),
            MvPowerSeries.coeff (exponents k (l - k)) (row f a j) *
              z 0 ^ k * z 1 ^ (l - k)) (f (a + z) ^ j))

def H2 : Prop := ∀ (𝕜 : Type) [RCLike 𝕜], (∀ j k m : ℕ, MvPowerSeries.coeff (exponents k m)
        (row (fun z : Plane 𝕜 ↦ z 0 + z 1) 0 j) =
          if k + m = j then (j.choose k : 𝕜) else 0)

def H3 : Prop := ∀ (𝕜 : Type) [RCLike 𝕜], (∀ (f : Plane 𝕜 → 𝕜) (G : Plane 𝕜 → Plane 𝕜),
        AnalyticAt 𝕜 G 0 → AnalyticAt 𝕜 f (G 0) → ∀ j (e : Fin 2 →₀ ℕ),
          (contractionTerm f G j e).HasFiniteSupport ∧
            MvPowerSeries.coeff e (row (f ∘ G) 0 j) =
              ∑ᶠ d : Fin 2 →₀ ℕ, contractionTerm f G j e d)

def H4 : Prop := ∀ (𝕜 : Type) [RCLike 𝕜], (∀ (g h : 𝕜 → 𝕜), AnalyticAt 𝕜 g 0 → AnalyticAt 𝕜 h 0 →
        ∀ d e : Fin 2 →₀ ℕ,
          MvPowerSeries.coeff e (d.prod fun i n ↦ innerSeries (separated g h) i ^ n) =
            PowerSeries.coeff (e 0) (oneVarTaylor (fun x ↦ g x - g 0) ^ d 0) *
            PowerSeries.coeff (e 1) (oneVarTaylor (fun x ↦ h x - h 0) ^ d 1))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_309449.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_309449_R1
