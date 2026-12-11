import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Topology.UniformSpace.Basic

/-!
# Behaviour of Markov type under uniform homeomorphism of spheres

Source: https://mathoverflow.net/questions/188119

Complete characterization and sharp Hölder analysis of how Keith Ball's Markov type transfers
across uniform homeomorphisms `φ : S_{X'} ≃ S_X` between unit spheres of real Banach spaces:

1. **Base case and exact local-to-global sphere principle**: Every pseudometric space has Markov
   type `1` with constant `1`, and for every real normed space `X'` and every `q ∈ [1, 2]`, `X'`
   has Markov type `q` if and only if its unit sphere `S_{X'}` has Markov type `q`.
2. **Sufficient conditions (bi-Lipschitz & snowflaked sphere embeddings)**: If `X` has Markov
   type `p ∈ [1, 2]` and `q ∈ [1, p]`, then any `(q / p)`-snowflaked bi-Lipschitz embedding
   `ψ : S_{X'} → X` forces `X'` to have Markov type `q`; in particular, every bi-Lipschitz
   homeomorphism `φ : S_{X'} ≃ S_X` transfers Markov type `p` from `X` to `X'`.
3. **Impossibility of surjective snowflaked sphere homeomorphisms**: Whenever `X` has dimension
   at least `2` and `θ ∈ (0, 1)`, no surjective map `φ : S_{X'} → S_X` satisfies a lower
   `θ`-snowflake bound `c * d(u, v)^θ ≤ d(φ u, φ v)`. Hence any `(α, γ)`-bi-Hölder homeomorphism
   between unit spheres of spaces of dimension at least `2` satisfies `α ≤ 1` and `γ ≤ 1`, with
   zero exponent gap `1 / γ - α = 0` if and only if `φ` is bi-Lipschitz (`α = γ = 1`).
4. **Quantitative Hölder transfer and uniform `ℓ_r^m` obstruction**: Every `(α, γ)`-bi-Hölder
   homeomorphism `φ : S_{X'} ≃ S_X` transfers Markov type `p` of `X` into the mixed-exponent
   Markov inequality with exponents `p / γ` on the left and `α * p` on the right; moreover,
   merely an `α`-Hölder `φ` with uniformly continuous inverse forces `α * p ≤ r` for every
   `r ≥ 1` such that `X'` contains `ℓ_r^m` uniformly (in particular `α * p > 1` rules out
   uniform `ℓ_1^m` subspaces).
5. **Sharpness for uniform and `(1 / p)`-Hölder sphere homeomorphisms**: For every `p ∈ (1, 2]`
   and `α ∈ (0, 1 / p]`, there exist real Banach spaces `X, X'` and an `α`-Hölder uniform
   homeomorphism `φ : S_{X'} ≃ S_X` with `1`-Lipschitz inverse such that `X` has Markov type
   `p`, yet `X'` fails Markov type `q` for every `q > 1`.
6. **Exact Hölder ceiling `q ≤ α * p`**: For every `p ∈ (1, 2]` and `α ∈ (1 / p, 1)`, there
   exist real Banach spaces `X, X'` and an `α`-Hölder uniform homeomorphism `φ : S_{X'} ≃ S_X`
   with `1`-Lipschitz inverse such that `X` has Markov type `p`, `X'` has Markov type `α * p`,
   and `X'` fails Markov type `q` for every `q > α * p`.
-/

namespace OMA.S_mo_188119

/-- The unit sphere `{ x : X // ‖x‖ = 1 }` of a real normed space, equipped with the induced
metric and uniform structure. -/
abbrev UnitSphere (X : Type*) [NormedAddCommGroup X] : Type _ :=
  { x : X // ‖x‖ = 1 }

/-- A finite-state stationary reversible Markov chain on a finite type `Y`, specified by its
stationary distribution `π` and row-stochastic transition matrix `A` satisfying detailed
balance `π i * A i j = π j * A j i`. -/
structure ReversibleMarkovChain (Y : Type*) [Fintype Y] [DecidableEq Y] where
  π : Y → ℝ
  A : Matrix Y Y ℝ
  π_nonneg : ∀ i, 0 ≤ π i
  π_sum : ∑ i, π i = 1
  A_nonneg : ∀ i j, 0 ≤ A i j
  A_row_sum : ∀ i, ∑ j, A i j = 1
  reversible : ∀ i j, π i * A i j = π j * A j i

/-- Keith Ball's Markov type `p` with constant `K ≥ 0` on a pseudometric space `X`: for every
finite-state stationary reversible Markov chain `(π, A)` on `Y`, every map `f : Y → X`, and
every step count `n : ℕ`,
`E[d(f(Z_n), f(Z_0))^p] ≤ K^p * n * E[d(f(Z_1), f(Z_0))^p]`. -/
def HasMarkovType (X : Type*) [PseudoMetricSpace X] (p K : ℝ) : Prop :=
  0 ≤ K ∧ ∀ (Y : Type) [Fintype Y] [DecidableEq Y] (M : ReversibleMarkovChain Y)
    (f : Y → X) (n : ℕ),
    ∑ i : Y, ∑ j : Y, M.π i * (M.A ^ n) i j * (dist (f i) (f j)) ^ p ≤
      K ^ p * (n : ℝ) * ∑ i : Y, ∑ j : Y, M.π i * M.A i j * (dist (f i) (f j)) ^ p

/-- A pseudometric space `X` has Markov type `p` if it has Markov type `p` for some finite
constant `K ≥ 0`. -/
def HasSomeMarkovType (X : Type*) [PseudoMetricSpace X] (p : ℝ) : Prop :=
  ∃ K : ℝ, HasMarkovType X p K

/-- A map `φ : S_{X'} → S_X` between unit spheres is `α`-Hölder with constant `L ≥ 0`. -/
def IsHolderOnSphere {X' X : Type*} [NormedAddCommGroup X'] [NormedAddCommGroup X]
    (φ : UnitSphere X' → UnitSphere X) (α L : ℝ) : Prop :=
  0 ≤ L ∧ ∀ u v : UnitSphere X', dist (φ u) (φ v) ≤ L * (dist u v) ^ α

/-- A `θ`-snowflaked bi-Lipschitz embedding `ψ : S_{X'} → X` with lower constant `c > 0` and
upper constant `C ≥ 0`. -/
def IsSnowflakeEmbedding {X' X : Type*} [NormedAddCommGroup X'] [NormedAddCommGroup X]
    (ψ : UnitSphere X' → X) (θ c C : ℝ) : Prop :=
  0 < c ∧ 0 ≤ C ∧ ∀ u v : UnitSphere X',
    c * (dist u v) ^ θ ≤ dist (ψ u) (ψ v) ∧ dist (ψ u) (ψ v) ≤ C * (dist u v) ^ θ

/-- A bijection `φ : A ≃ B` between uniform spaces is a uniform homeomorphism when both `φ` and
`φ.symm` are uniformly continuous. -/
def IsUniformHomeo {A B : Type*} [UniformSpace A] [UniformSpace B] (φ : A ≃ B) : Prop :=
  UniformContinuous φ ∧ UniformContinuous φ.symm

/-- A real normed space `X'` contains finite-dimensional `ℓ_r^m` spaces uniformly if there is a
uniform distortion constant `D ≥ 1` and linear embeddings `T : (Fin m → ℝ) →ₗ[ℝ] X'` for all
`m ≥ 1` satisfying `‖v‖_r ≤ ‖T v‖ ≤ D * ‖v‖_r`. -/
def ContainsUniformEllP (X' : Type*) [NormedAddCommGroup X'] [NormedSpace ℝ X']
    (r : ℝ) : Prop :=
  ∃ D : ℝ, 1 ≤ D ∧ ∀ m : ℕ, 0 < m →
    ∃ T : (Fin m → ℝ) →ₗ[ℝ] X', ∀ v : Fin m → ℝ,
      (∑ i : Fin m, |v i| ^ r) ^ (1 / r) ≤ ‖T v‖ ∧
        ‖T v‖ ≤ D * (∑ i : Fin m, |v i| ^ r) ^ (1 / r)

/-- Complete resolution of MathOverflow 188119 on the behaviour of Markov type under uniform
and Hölder homeomorphisms between unit spheres of real Banach spaces. -/
theorem main :
    -- (1) Base case `q = 1` and exact local-to-global sphere principle for all `q ∈ [1, 2]`.
    ((∀ (X : Type) [PseudoMetricSpace X], HasMarkovType X 1 1) ∧
      (∀ (X' : Type) [NormedAddCommGroup X'] [NormedSpace ℝ X'] (q : ℝ),
        1 ≤ q → q ≤ 2 →
        (HasSomeMarkovType X' q ↔ HasSomeMarkovType (UnitSphere X') q))) ∧
    -- (2) Sufficient conditions: `(q / p)`-snowflaked sphere embeddings imply Markov type `q`,
    --     and bi-Lipschitz sphere homeomorphisms transfer Markov type `p`.
    ((∀ (X X' : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
        [NormedAddCommGroup X'] [NormedSpace ℝ X'] (p q c C : ℝ)
        (ψ : UnitSphere X' → X),
        1 ≤ q → q ≤ p → p ≤ 2 →
        HasSomeMarkovType X p →
        IsSnowflakeEmbedding ψ (q / p) c C →
        HasSomeMarkovType X' q) ∧
      (∀ (X X' : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
        [NormedAddCommGroup X'] [NormedSpace ℝ X'] (p L₁ L₂ : ℝ)
        (φ : UnitSphere X' ≃ UnitSphere X),
        1 ≤ p → p ≤ 2 →
        HasSomeMarkovType X p →
        IsHolderOnSphere φ 1 L₁ →
        IsHolderOnSphere φ.symm 1 L₂ →
        HasSomeMarkovType X' p)) ∧
    -- (3) Surjective sphere homeomorphisms (in dimension ≥ 2) cannot be `θ`-snowflaked for
    --     `θ < 1`; every `(α, γ)`-bi-Hölder sphere homeomorphism satisfies `α ≤ 1` and `γ ≤ 1`.
    ((∀ (X X' : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
        [NormedAddCommGroup X'] [NormedSpace ℝ X'] (θ c : ℝ)
        (φ : UnitSphere X' → UnitSphere X),
        (∃ a b : X, LinearIndependent ℝ ![a, b]) →
        0 < θ → θ < 1 → 0 < c → Function.Surjective φ →
        ¬ ∀ u v : UnitSphere X', c * (dist u v) ^ θ ≤ dist (φ u) (φ v)) ∧
      (∀ (X X' : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
        [NormedAddCommGroup X'] [NormedSpace ℝ X'] (α γ L₁ L₂ : ℝ)
        (φ : UnitSphere X' ≃ UnitSphere X),
        (∃ a b : X, LinearIndependent ℝ ![a, b]) →
        (∃ a' b' : X', LinearIndependent ℝ ![a', b']) →
        0 < α → 0 < γ →
        IsHolderOnSphere φ α L₁ →
        IsHolderOnSphere φ.symm γ L₂ →
        α ≤ 1 ∧ γ ≤ 1)) ∧
    -- (4) Mixed-exponent bi-Hölder Markov inequality and uniform-inverse `ℓ_r^m` lower bound.
    ((∀ (X X' : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
        [NormedAddCommGroup X'] [NormedSpace ℝ X'] (p K α γ L₁ L₂ : ℝ)
        (φ : UnitSphere X' ≃ UnitSphere X),
        1 ≤ p → p ≤ 2 → 0 < α → 0 < γ →
        HasMarkovType X p K →
        IsHolderOnSphere φ α L₁ →
        IsHolderOnSphere φ.symm γ L₂ →
        ∀ (Y : Type) [Fintype Y] [DecidableEq Y] (M : ReversibleMarkovChain Y)
          (f : Y → UnitSphere X') (n : ℕ),
          ∑ i : Y, ∑ j : Y, M.π i * (M.A ^ n) i j * (dist (f i) (f j)) ^ (p / γ) ≤
            L₂ ^ (p / γ) * L₁ ^ p * K ^ p * (n : ℝ) *
              ∑ i : Y, ∑ j : Y, M.π i * M.A i j * (dist (f i) (f j)) ^ (α * p)) ∧
      (∀ (X X' : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
        [NormedAddCommGroup X'] [NormedSpace ℝ X'] (p α L₁ r : ℝ)
        (φ : UnitSphere X' ≃ UnitSphere X),
        1 ≤ p → p ≤ 2 → 0 < α → 1 ≤ r →
        HasSomeMarkovType X p →
        IsUniformHomeo φ →
        IsHolderOnSphere φ α L₁ →
        ContainsUniformEllP X' r →
        α * p ≤ r)) ∧
    -- (5) Failure of uniform and `(1 / p)`-Hölder sphere homeomorphisms (even with 1-Lipschitz
    --     inverse) to imply any Markov type `q > 1`.
    (∀ (p α : ℝ), 1 < p → p ≤ 2 → 0 < α → α ≤ 1 / p →
      ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : CompleteSpace X)
        (X' : Type) (_ : NormedAddCommGroup X') (_ : NormedSpace ℝ X') (_ : CompleteSpace X')
        (φ : UnitSphere X' ≃ UnitSphere X),
        IsUniformHomeo φ ∧
        HasSomeMarkovType X p ∧
        (∃ L₁ : ℝ, IsHolderOnSphere φ α L₁) ∧
        (∃ L₂ : ℝ, IsHolderOnSphere φ.symm 1 L₂) ∧
        ∀ q : ℝ, 1 < q → ¬ HasSomeMarkovType X' q) ∧
    -- (6) Sharpness ceiling `q ≤ α * p` for every `α ∈ (1 / p, 1)` (even with 1-Lipschitz
    --     inverse).
    (∀ (p α : ℝ), 1 < p → p ≤ 2 → 1 / p < α → α < 1 →
      ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : CompleteSpace X)
        (X' : Type) (_ : NormedAddCommGroup X') (_ : NormedSpace ℝ X') (_ : CompleteSpace X')
        (φ : UnitSphere X' ≃ UnitSphere X),
        IsUniformHomeo φ ∧
        HasSomeMarkovType X p ∧
        (∃ L₁ : ℝ, IsHolderOnSphere φ α L₁) ∧
        (∃ L₂ : ℝ, IsHolderOnSphere φ.symm 1 L₂) ∧
        HasSomeMarkovType X' (α * p) ∧
        ∀ q : ℝ, α * p < q → ¬ HasSomeMarkovType X' q) := by
  sorry

end OMA.S_mo_188119
