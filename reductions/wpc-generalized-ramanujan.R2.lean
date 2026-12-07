import OMAStatements.S_wpc_generalized_ramanujan

-- Reduction wpc-generalized-ramanujan.R2 of the Generalized Ramanujan Conjecture for GL(n)
-- Credit: @zxcipo753

/-!
# Rank decomposition for the Generalized Ramanujan Conjecture on `GL(n)`

Separates `wpc-generalized-ramanujan` by rank `n`:

* `H1`: `GL(1)` (unitary Hecke characters).
* `H2`: `GL(2)`.
* `H3`: `GL(3)`.
* `H4`: `GL(n)` for `4 ≤ n`.
-/

namespace OMA.R_wpc_generalized_ramanujan_R2

open NumberField IsDedekindDomain MeasureTheory OMA.S_wpc_generalized_ramanujan
open scoped Topology

/-- Rank `n = 1`: temperedness and unit-modulus Satake parameters on `GL(1)`. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (ω : (Adeles K)ˣ → ℂ),
    (∀ φ : GLA K 1 → ℂ, IsUnitaryCuspForm φ ω →
      ∀ (v : HeightOneSpectrum (𝓞 K)) (c : ℕ → ℂ), IsSphericalHeckeEigenformAt φ v c →
        ∀ α : ℂ, satakePolynomialEval 1 (Ideal.absNorm v.asIdeal) c α = 0 → ‖α‖ = 1) ∧
    (∀ v : InfinitePlace K, IsTemperedAt (n := 1)
      (infinitePlaceMatrix v) (infiniteMaxCompact v) (infiniteSlab v) ω) ∧
    (∀ v : HeightOneSpectrum (𝓞 K), IsTemperedAt (n := 1)
      (finitePlaceMatrix v) (finiteMaxCompact v) (finiteSlab v) ω)

/-- Rank `n = 2`: generalized Ramanujan conjecture for `GL(2)` over number fields. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (ω : (Adeles K)ˣ → ℂ),
    (∀ φ : GLA K 2 → ℂ, IsUnitaryCuspForm φ ω →
      ∀ (v : HeightOneSpectrum (𝓞 K)) (c : ℕ → ℂ), IsSphericalHeckeEigenformAt φ v c →
        ∀ α : ℂ, satakePolynomialEval 2 (Ideal.absNorm v.asIdeal) c α = 0 → ‖α‖ = 1) ∧
    (∀ v : InfinitePlace K, IsTemperedAt (n := 2)
      (infinitePlaceMatrix v) (infiniteMaxCompact v) (infiniteSlab v) ω) ∧
    (∀ v : HeightOneSpectrum (𝓞 K), IsTemperedAt (n := 2)
      (finitePlaceMatrix v) (finiteMaxCompact v) (finiteSlab v) ω)

/-- Rank `n = 3`: generalized Ramanujan conjecture for `GL(3)` over number fields. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (ω : (Adeles K)ˣ → ℂ),
    (∀ φ : GLA K 3 → ℂ, IsUnitaryCuspForm φ ω →
      ∀ (v : HeightOneSpectrum (𝓞 K)) (c : ℕ → ℂ), IsSphericalHeckeEigenformAt φ v c →
        ∀ α : ℂ, satakePolynomialEval 3 (Ideal.absNorm v.asIdeal) c α = 0 → ‖α‖ = 1) ∧
    (∀ v : InfinitePlace K, IsTemperedAt (n := 3)
      (infinitePlaceMatrix v) (infiniteMaxCompact v) (infiniteSlab v) ω) ∧
    (∀ v : HeightOneSpectrum (𝓞 K), IsTemperedAt (n := 3)
      (finitePlaceMatrix v) (finiteMaxCompact v) (finiteSlab v) ω)

/-- Higher ranks `4 ≤ n`: generalized Ramanujan conjecture for `GL(n)` with `n ≥ 4`. -/
def H4 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 4 ≤ n → ∀ ω : (Adeles K)ˣ → ℂ,
    (∀ φ : GLA K n → ℂ, IsUnitaryCuspForm φ ω →
      ∀ (v : HeightOneSpectrum (𝓞 K)) (c : ℕ → ℂ), IsSphericalHeckeEigenformAt φ v c →
        ∀ α : ℂ, satakePolynomialEval n (Ideal.absNorm v.asIdeal) c α = 0 → ‖α‖ = 1) ∧
    (∀ v : InfinitePlace K, IsTemperedAt (n := n)
      (infinitePlaceMatrix v) (infiniteMaxCompact v) (infiniteSlab v) ω) ∧
    (∀ v : HeightOneSpectrum (𝓞 K), IsTemperedAt (n := n)
      (finitePlaceMatrix v) (finiteMaxCompact v) (finiteSlab v) ω)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_wpc_generalized_ramanujan.main := by
  intro h1 h2 h3 h4 K _ _ n hn ω
  by_cases hn1 : n = 1
  · subst hn1
    exact h1 K ω
  · by_cases hn2 : n = 2
    · subst hn2
      exact h2 K ω
    · by_cases hn3 : n = 3
      · subst hn3
        exact h3 K ω
      · exact h4 K n (by omega) ω

end OMA.R_wpc_generalized_ramanujan_R2
