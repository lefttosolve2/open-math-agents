import Mathlib

/-!
# A minimizing problem involving Gauss hypergeometric functions

Source: https://mathoverflow.net/questions/291587
Credit: @SirMacke

Given `L < 0`, let `a ∈ [L/2, 0]` and `b = L - a`. For any `c > 0`, let `p, 1 - p` solve
`x² - x + c² = 0` and `q, 1 - q` solve `x² - x - c² = 0`. With Gauss hypergeometric functions
`F(α, β; γ; z)`, define
  `f_a(c) = (a² - a) (F(1+p,2-p;2;a)/F(p,1-p;1;a) + F(1+q,2-q;2;a)/F(q,1-q;1;a))`
        `+ (b² - b) (F(1+p,2-p;2;b)/F(p,1-p;1;b) + F(1+q,2-q;2;b)/F(q,1-q;1;b))`.
Let `c₀(a) > 0` be the first positive zero of `f_a`. Claim: `min_{a ∈ [L/2, 0]} c₀(a) = c₀(0)`.

Formalization notes:
* `F(α, β; γ; z)` at a real `z < 1` is the analytic continuation along the real axis of the
  Gauss series `₂F₁` (Mathlib's `ordinaryHypergeometric`, which converges for `|z| < 1`): the
  unique real-analytic `F : ℝ → ℂ` on `(-∞, 1)` that agrees with the series on `(-1, 1)` (unique
  by the identity theorem; it exists since `₂F₁` continues analytically to `ℂ ∖ [1, ∞)`). This
  is needed because `a, b ≤ 0` may be `≤ -1` (e.g. `b ≤ L/2 < -1` when `L < -2`).
* `p = 1/2 + √(1/4 - c²)` (complex when `c > 1/2`) and `q = 1/2 + √(1/4 + c²)`; every quotient
  above is symmetric under `p ↔ 1 - p` (resp. `q ↔ 1 - q`), so the choice of root is irrelevant.
  The values are computed in `ℂ`; `f_a(c)` is in fact real.
* `f_a(c)` is defined where all four denominators `F(p,1-p;1;·)`, `F(q,1-q;1;·)` at `a` and `b`
  are nonzero. A "first positive zero" `c₀` is a `c₀ > 0` where `f_a` is defined and vanishes,
  with no zero of `f_a` (where defined) in `(0, c₀)`.
* `min_{a ∈ [L/2,0]} c₀(a) = c₀(0)` is stated as: `c₀(0) ≤ c₀(a)` for every `a ∈ [L/2, 0]`
  (`a = 0` is in the range, so the minimum is then attained at `0`).
* Numerically (series after a Pfaff transformation) the claim holds for `L ∈ {-1/2,-1,-2,-4}`,
  e.g. `L = -2`: `c₀(0) ≈ 1.1912`, `c₀(-1/2) ≈ 1.2958`, `c₀(-1) ≈ 1.4781`.
-/

namespace OMA.S_mo_291587

open Set

open scoped Classical in
/-- The Gauss hypergeometric function `F(α, β; γ; x)` for real `x < 1`: the analytic
continuation along `(-∞, 1)` of the series `₂F₁ α β γ`. -/
noncomputable def hyp (α β γ : ℂ) (x : ℝ) : ℂ :=
  if h : ∃ F : ℝ → ℂ, AnalyticOnNhd ℝ F (Iio 1) ∧
      ∀ y ∈ Ioo (-1 : ℝ) 1, F y = ordinaryHypergeometric α β γ (y : ℂ) then
    h.choose x
  else 0

/-- A root of `x² - x + c² = 0`. -/
noncomputable def pRoot (c : ℝ) : ℂ := 1 / 2 + (((1 / 4 - c ^ 2 : ℝ) : ℂ)) ^ (1 / 2 : ℂ)

/-- A root of `x² - x - c² = 0`. -/
noncomputable def qRoot (c : ℝ) : ℂ := 1 / 2 + (((1 / 4 + c ^ 2 : ℝ) : ℂ)) ^ (1 / 2 : ℂ)

/-- `F(1+r, 2-r; 2; x) / F(r, 1-r; 1; x)`. -/
noncomputable def ratio (r : ℂ) (x : ℝ) : ℂ :=
  hyp (1 + r) (2 - r) 2 x / hyp r (1 - r) 1 x

/-- The four denominators of `f_a(c)` are nonzero. -/
def Defined (L a c : ℝ) : Prop :=
  ∀ x ∈ ({a, L - a} : Set ℝ),
    hyp (pRoot c) (1 - pRoot c) 1 x ≠ 0 ∧ hyp (qRoot c) (1 - qRoot c) 1 x ≠ 0

/-- `f_a(c)`, with `b = L - a`. -/
noncomputable def fval (L a c : ℝ) : ℂ :=
  ((a ^ 2 - a : ℝ) : ℂ) * (ratio (pRoot c) a + ratio (qRoot c) a) +
    (((L - a) ^ 2 - (L - a) : ℝ) : ℂ) * (ratio (pRoot c) (L - a) + ratio (qRoot c) (L - a))

/-- `c₀` is the first positive zero of `f_a`. -/
def IsFirstPosZero (L a c₀ : ℝ) : Prop :=
  0 < c₀ ∧ Defined L a c₀ ∧ fval L a c₀ = 0 ∧
    ∀ c ∈ Ioo 0 c₀, Defined L a c → fval L a c ≠ 0

theorem main : ∀ L : ℝ, L < 0 → ∀ a ∈ Icc (L / 2) 0, ∀ c₀a c₀0 : ℝ,
    IsFirstPosZero L a c₀a → IsFirstPosZero L 0 c₀0 → c₀0 ≤ c₀a := by
  sorry

end OMA.S_mo_291587
