import Mathlib

/-!
# Mixing time for the asymmetric simple exclusion process in a random environment

Source: https://arxiv.org/abs/2102.02606
-- Credit: @max-otc

Claim (the conjecture of the abstract: the lower bound is sharp up to sub-polynomial
correction). Consider the simple exclusion process on `[1, N]` with `k ≤ N/2` particles. A
particle at `x` jumps to `x - 1` (if `x ≥ 2`) at rate `1 - ω_x` and to `x + 1` (if `x ≤ N - 1`)
at rate `ω_x`, provided the target site is empty. The `ω_x` are IID, with law supported in
`[ε, 1 - ε]` for some `ε > 0`, and `E[log ρ_1] < 0` where `ρ_1 = (1 - ω_1) / ω_1`. Let `λ > 0`
satisfy `E[ρ_1^λ] = 1` (`λ = ∞` if there is no positive root; then `1/λ = 0`). With
`k = N^{β + o(1)}` particles, `β ∈ [0, 1)`, the proven lower bound is
`t_mix ≥ N^{max(1, 1/λ, β + 1/(2λ)) + o(1)}`. The conjecture is that this is sharp, i.e.
`t_mix ≤ N^{max(1, 1/λ, β + 1/(2λ)) + o(1)}`.

Conventions and readings:
* Configurations are `k`-subsets of `{1, …, N}`. The chain is continuous-time with generator `Q`,
  and `P_t = exp(tQ) = ∑ tⁿ Qⁿ / n!`.
* The stationary law is the reversible product measure `π(η) ∝ ∏_{x ∈ η} w_x`, where `w_1 = 1`
  and `w_{x+1} = w_x ω_x / (1 - ω_{x+1})`. This is the single-particle birth-death weight, and
  detailed balance holds for exclusion.
* `t_mix` is the least `t ≥ 0` such that, from every starting configuration, the total variation
  distance of `P_t` to `π` is at most `1/4`.
* The "o(1)" is read in probability over the environment. For every `δ > 0`, the probability
  that `t_mix ≤ N^{e + δ}` tends to `1`, where `e = max(1, 1/λ, β + 1/(2λ))`.
* `k = N^{β + o(1)}` is read as `log k_N / log N → β`, with `1 ≤ k_N ≤ N / 2` for `N ≥ 2`.
* `invLam` stands for `1/λ`. It equals `1 / lam` when a positive root `lam` exists, and `0` when
  none exists.
-/

namespace OMA.S_arxiv_2102_02606

open MeasureTheory ProbabilityTheory Filter Topology

/-- Configurations: `k`-subsets of `{1, …, N}`. -/
abbrev Conf (N k : ℕ) := ↥(Finset.powersetCard k (Finset.Icc 1 N))

open scoped Classical in
/-- Jump rates of the exclusion process: right at rate `ω x`, left at rate `1 - ω x`,
if the target is inside `[1, N]` and empty. -/
noncomputable def rate (ω : ℕ → ℝ) (N k : ℕ) (η ζ : Conf N k) : ℝ :=
  ∑ x ∈ Finset.Icc 1 N,
    ((if x ∈ η.1 ∧ x + 1 ≤ N ∧ x + 1 ∉ η.1 ∧ ζ.1 = insert (x + 1) (η.1.erase x)
      then ω x else 0) +
     (if x ∈ η.1 ∧ 2 ≤ x ∧ x - 1 ∉ η.1 ∧ ζ.1 = insert (x - 1) (η.1.erase x)
      then 1 - ω x else 0))

open scoped Classical in
/-- Generator matrix of the chain. -/
noncomputable def gen (ω : ℕ → ℝ) (N k : ℕ) : Matrix (Conf N k) (Conf N k) ℝ :=
  fun η ζ => rate ω N k η ζ - (if η = ζ then ∑ ξ, rate ω N k η ξ else 0)

/-- Transition semigroup `P_t = exp(t Q)`. -/
noncomputable def semigroup (ω : ℕ → ℝ) (N k : ℕ) (t : ℝ) : Matrix (Conf N k) (Conf N k) ℝ :=
  ∑' n : ℕ, (t ^ n / (n.factorial : ℝ)) • (gen ω N k) ^ n

/-- Single-site weights of the stationary measure: `w_1 = 1`, `w_{x+1} = w_x ω_x / (1 - ω_{x+1})`
(the value at `0` is a junk value). -/
noncomputable def wt (ω : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | (x + 2) => wt ω (x + 1) * ω (x + 1) / (1 - ω (x + 2))

/-- Stationary distribution of the exclusion process with `k` particles. -/
noncomputable def stat (ω : ℕ → ℝ) (N k : ℕ) (η : Conf N k) : ℝ :=
  (∏ x ∈ η.1, wt ω x) / ∑ ζ : Conf N k, ∏ x ∈ ζ.1, wt ω x

/-- Mixing time (threshold `1/4` in total variation distance, from the worst starting point). -/
noncomputable def tmix (ω : ℕ → ℝ) (N k : ℕ) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧ ∀ η : Conf N k,
    (1 / 2 : ℝ) * ∑ ζ : Conf N k, |semigroup ω N k t η ζ - stat ω N k ζ| ≤ 1 / 4}

theorem main :
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ω : ℕ → Ω → ℝ) (ε β invLam : ℝ) (k : ℕ → ℕ),
      (∀ i, Measurable (ω i)) →
      iIndepFun ω P →
      (∀ i, IdentDistrib (ω i) (ω 0) P P) →
      0 < ε →
      (∀ i, ∀ᵐ a ∂P, ω i a ∈ Set.Icc ε (1 - ε)) →
      ∫ a, Real.log ((1 - ω 1 a) / ω 1 a) ∂P < 0 →
      (((∃ lam : ℝ, 0 < lam ∧ ∫ a, ((1 - ω 1 a) / ω 1 a) ^ lam ∂P = 1 ∧ invLam = 1 / lam) ∨
        ((∀ s : ℝ, 0 < s → ∫ a, ((1 - ω 1 a) / ω 1 a) ^ s ∂P ≠ 1) ∧ invLam = 0))) →
      0 ≤ β → β < 1 →
      (∀ N : ℕ, 2 ≤ N → 1 ≤ k N ∧ 2 * k N ≤ N) →
      Tendsto (fun N : ℕ => Real.log (k N : ℝ) / Real.log (N : ℝ)) atTop (𝓝 β) →
      ∀ δ : ℝ, 0 < δ →
        Tendsto
          (fun N : ℕ =>
            (P {a | tmix (fun x => ω x a) N (k N) ≤
              (N : ℝ) ^ (max 1 (max invLam (β + invLam / 2)) + δ)}).toReal)
          atTop (𝓝 1) := by
  sorry

end OMA.S_arxiv_2102_02606
