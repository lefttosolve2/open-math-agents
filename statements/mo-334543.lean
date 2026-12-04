import Mathlib

/-!
# Dyck paths weighted by height profile

Source: https://mathoverflow.net/questions/334543
Credit: @aysms

`D_k` is the set of nearest neighbour paths from `(0, 1)` to `(2k, 1)` that stay strictly above
height `1` away from the endpoints (prime Dyck paths of semilength `k`, translated up by one).
For `γ ∈ D_k` the height profile is `h(γ) = (h_1, …, h_k)`, where `h_i` is the number of times
`γ` is at height `i`, and the weight is `ω(γ) = ∏_{i=1}^k (2 + iρ)^{-h_i}`. With
`p_k = ∑_{γ ∈ D_k} ω(γ)`, a fixed integer `d ≥ 2` and `F(ρ) = ∑_{k ≥ 1} p_k d^k`, the critical
value is `ρ_c = inf {ρ : F(ρ) < ∞}`. The question asks whether `F(ρ_c) < ∞`; it is stated here
in the affirmative, for every integer `d ≥ 2`.

Conventions.
* A path of length `2k` is its sequence of steps `s : Fin (2k) → Bool` (`true` = up, `false` =
  down); its height at time `t ≤ 2k` is `1 + (#up steps before t) - (#down steps before t)`.
  `γ ∈ D_k` means the height is `1` at time `2k` and at least `2` at every time `0 < t < 2k`.
* `h_i` counts the times `t ∈ {0, …, 2k}` (the vertices of the path) at which the height is `i`,
  and the product runs over `i = 1, …, k` exactly as in the source.
* `ρ` is a penalizing parameter, taken in `ρ ≥ 0` (so every factor `2 + iρ` is positive and
  `F(ρ)` is a series of non-negative terms); `F(ρ) < ∞` is finiteness of that series in
  `ℝ≥0∞`, and `ρ_c` is the infimum over such `ρ`.
-/

namespace OMA.S_mo_334543

open scoped BigOperators ENNReal

/-- The height at time `t` of the path with steps `s`, started at height `1`. -/
def height {k : ℕ} (s : Fin (2 * k) → Bool) (t : ℕ) : ℤ :=
  1 + ∑ j : Fin (2 * k), if (j : ℕ) < t then (if s j then (1 : ℤ) else -1) else 0

/-- `D k`: paths from `(0, 1)` to `(2k, 1)` staying at height `≥ 2` strictly between the
endpoints. -/
def D (k : ℕ) : Finset (Fin (2 * k) → Bool) :=
  Finset.univ.filter fun s =>
    height s (2 * k) = 1 ∧ ∀ t < 2 * k, 0 < t → 2 ≤ height s t

/-- `h_i`: the number of times `t ∈ {0, …, 2k}` at which the path is at height `i`. -/
def visits {k : ℕ} (s : Fin (2 * k) → Bool) (i : ℕ) : ℕ :=
  ((Finset.range (2 * k + 1)).filter fun t => height s t = (i : ℤ)).card

/-- The weight `ω(γ) = ∏_{i=1}^k (2 + iρ)^{-h_i}`. -/
noncomputable def ω (ρ : ℝ) {k : ℕ} (s : Fin (2 * k) → Bool) : ℝ :=
  ∏ i ∈ Finset.Icc 1 k, (2 + (i : ℝ) * ρ) ^ (-(visits s i : ℤ))

/-- `p_k = ∑_{γ ∈ D_k} ω(γ)`. -/
noncomputable def p (ρ : ℝ) (k : ℕ) : ℝ :=
  ∑ s ∈ D k, ω ρ s

/-- `F(ρ) = ∑_{k ≥ 1} p_k d^k`, as an element of `ℝ≥0∞`. -/
noncomputable def F (d : ℕ) (ρ : ℝ) : ℝ≥0∞ :=
  ∑' k : ℕ, if k = 0 then 0 else ENNReal.ofReal (p ρ k * (d : ℝ) ^ k)

/-- The critical value `ρ_c = inf {ρ ≥ 0 : F(ρ) < ∞}`. -/
noncomputable def ρc (d : ℕ) : ℝ :=
  sInf {ρ : ℝ | 0 ≤ ρ ∧ F d ρ < ∞}

/-- For every integer `d ≥ 2`, the series `F` is finite at its critical value `ρ_c`. -/
theorem main : ∀ d : ℕ, 2 ≤ d → F d (ρc d) < ∞ := by
  sorry

end OMA.S_mo_334543
