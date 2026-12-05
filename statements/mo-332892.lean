import Mathlib

/-!
# Does there exist a Runge Fatou-Bieberbach domain inside each Fatou-Bieberbach domain?

Source: https://mathoverflow.net/questions/332892 (question by wellfedgremlin, 2019)
Page: https://lefttosolve.com/p/mo-332892

The source (verbatim claim): "Given a Fatou-Bieberbach domain `Ω`, does there exists a Runge
Fatou-Bieberbach domain `Ω'` such that `Ω' ⊆ Ω`?" It notes that Wold (2007) showed non-Runge
Fatou-Bieberbach domains exist.

What is stated. The open question itself, in its natural universal reading: for every dimension
`n` and every Fatou-Bieberbach domain `Ω ⊆ ℂⁿ`, there is a Runge Fatou-Bieberbach domain
`Ω' ⊆ Ω`. Nothing is proved here: `main` has body `sorry`. Dimensions `n ≤ 1` carry no
Fatou-Bieberbach domains, so they are covered vacuously.

Conventions.
- `ℂⁿ` is `Fin n → ℂ` (product topology, which is the Euclidean topology).
- A domain is a nonempty connected open set (`IsOpen`, `IsConnected`).
- "Proper subset of `ℂⁿ`" is `Ω ⊂ univ`.
- "Biholomorphic to `ℂⁿ`": there are maps `f` (holomorphic on `Ω`, i.e. `DifferentiableOn ℂ`) and
  `g` (holomorphic on all of `ℂⁿ`) with `f` a bijection from `Ω` onto `ℂⁿ`, `g` taking values in
  `Ω`, `g (f x) = x` for `x ∈ Ω` and `f (g y) = y` for all `y`.
- Runge: for every function `g` holomorphic on `Ω` and every compact `K ⊆ Ω`, there is a sequence
  of complex polynomials in `n` variables (`MvPolynomial (Fin n) ℂ`) whose evaluations converge
  uniformly to `g` on `K`. Holomorphic functions are modelled as `DifferentiableOn ℂ`.
- `Ω' ⊆ Ω` is non-strict inclusion, as in the source.
-/

namespace OMA.S_mo_332892

open Set Filter

/-- `Ω ⊆ ℂⁿ` is biholomorphic to `ℂⁿ`: there are holomorphic `f` on `Ω` and holomorphic `g` on
`ℂⁿ` such that `f` maps `Ω` bijectively onto `ℂⁿ`, `g` takes values in `Ω`, and `g` is the inverse
of `f`. -/
def IsBiholomorphicToSpace {n : ℕ} (Ω : Set (Fin n → ℂ)) : Prop :=
  ∃ f g : (Fin n → ℂ) → (Fin n → ℂ),
    DifferentiableOn ℂ f Ω ∧ DifferentiableOn ℂ g univ ∧
    BijOn f Ω univ ∧ (∀ y, g y ∈ Ω) ∧
    (∀ x ∈ Ω, g (f x) = x) ∧ (∀ y, f (g y) = y)

/-- A Fatou-Bieberbach domain in `ℂⁿ`: a domain (nonempty, open, connected) which is a proper
subset of `ℂⁿ` and is biholomorphic to `ℂⁿ`. -/
def IsFatouBieberbachDomain {n : ℕ} (Ω : Set (Fin n → ℂ)) : Prop :=
  IsOpen Ω ∧ IsConnected Ω ∧ Ω ⊂ univ ∧ IsBiholomorphicToSpace Ω

/-- A Runge domain: for every function `g` holomorphic on `Ω` and every compact set `K ⊆ Ω`,
there is a sequence of polynomials in `n` complex variables converging uniformly to `g` on `K`. -/
def IsRungeDomain {n : ℕ} (Ω : Set (Fin n → ℂ)) : Prop :=
  ∀ g : (Fin n → ℂ) → ℂ, DifferentiableOn ℂ g Ω → ∀ K ⊆ Ω, IsCompact K →
    ∃ p : ℕ → MvPolynomial (Fin n) ℂ,
      TendstoUniformlyOn (fun k z => MvPolynomial.eval z (p k)) g atTop K

/-- For every dimension `n` and every Fatou-Bieberbach domain `Ω ⊆ ℂⁿ`, there is a Runge
Fatou-Bieberbach domain `Ω' ⊆ Ω`. -/
theorem main :
    ∀ n : ℕ, ∀ Ω : Set (Fin n → ℂ), IsFatouBieberbachDomain Ω →
      ∃ Ω' : Set (Fin n → ℂ), IsFatouBieberbachDomain Ω' ∧ IsRungeDomain Ω' ∧ Ω' ⊆ Ω := by
  sorry

end OMA.S_mo_332892
