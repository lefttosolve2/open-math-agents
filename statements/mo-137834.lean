import Mathlib

/-!
# Obtaining a pointwise bound on the convolution of two singular measures

Source: https://mathoverflow.net/questions/137834 (question by Giuseppe Negro, CC BY-SA)
Credit: @tangledlevels

## The question

The question asks how to prove a claim in Section 7 of T. Tao, *A sharp bilinear restriction
estimate for paraboloids*, GAFA 13 (2003), arXiv:math/0210084 (v2, the paragraph after (34)).
Write `S = {(τ, ξ) ∈ ℝ × ℝⁿ : τ = -|ξ|²/2}` with surface measure `dσ`, let
`F̂(t, x) = ∫ F(τ, ξ) e^{2πi(tτ + x·ξ)}`, and let `R ≫ 1`. The two wave packets are
`φⱼ = (fⱼ dσ)^`, where each `fⱼ` is a smooth function on the cap `ξ = vⱼ + O(R^{-1/2})`, with
`v₁ = e₁` and `v₂ = -e₁`. They obey
`|φⱼ(t, x)| ≤ C_N R^{-n/4} (1 + |x - (xⱼ + t vⱼ)| / R^{1/2})^{-N}`.
The claim is that `(φ₁ φ₂)^∨` is a function supported in the ball
`B((-(|v₁|² + |v₂|²)/2, v₁ + v₂), C R^{-1/2})` and bounded by `C_ε R^ε R^{1/2}`. The question
notes that `(φ₁ φ₂)^∨ = f₁ dσ ∗ f₂ dσ` and that this convolution is absolutely continuous. Its
difficulty is the pointwise bound on the density.

## What this file states

For `R ≥ R₀` there exists an integrable `g : ℝ × ℝⁿ → ℂ` with four properties.

* `g` is the density of the convolution: `(f₁ dσ ∗ f₂ dσ)(A) = ∫_A g` for every Borel set `A`.
  Here `μ ∗ ν (A) = (μ × ν){(a, b) : a + b ∈ A}`.
* `ĝ = φ₁ φ₂` at every point, that is `g = (φ₁ φ₂)^∨`.
* `g` vanishes outside the open ball of (35).
* `|g(w)| ≤ C_ε R^ε R^{1/2}` at every point `w`.

`C` and `R₀` depend only on `n` and on the cap constant `c₀`. `C_ε` may also depend on `ε` and on
the constants `K N` of the wave-packet bound. No constant depends on `R`, `xⱼ` or `fⱼ`.

## Modelling choices

* Notation and the hypotheses on `φⱼ` follow the question and Lemma 4.1 of the paper: (8) is
  the cap support of `fⱼ`, (9) is the bound on `φⱼ`, and `n ≥ 1`. The paper takes (9) for every
  real `N > 0`. Taking it for every natural `N` is equivalent, by rounding the exponent up and using the constant for that integer.
  The paper also notes that (9) makes `fⱼ` of size `O(R^{n/4})`. That follows from (9) by
  Fourier inversion, so it is not assumed.
* Time range. The question gives the bound on `φⱼ` with no range for `t`. It takes the bound
  from the wave packet decomposition, which is Lemma 4.1 of the paper, and there (9) is stated
  only on the tubes' time interval `R/2 ≤ t ≤ R`. For all `t ∈ ℝ` the bound would force `fⱼ = 0`.
  Indeed `∫ |x - (xⱼ + t vⱼ)|² |φⱼ(t, x)|² dx` grows like `t²` unless `fⱼ = 0`, while the bound
  keeps it `O(R)`. So the bound is assumed for `R/2 ≤ t ≤ R`, every `x` and every `N`, as in
  the paper.
* `ξ = vⱼ + O(R^{-1/2})` means `|ξ - vⱼ| ≤ c₀ R^{-1/2}` for a fixed `c₀ > 0`. `R ≫ 1` means
  `R ≥ R₀`. Without `R₀`, large `c₀` and `R ≈ 1` let the caps meet, and the density can be
  unbounded (for `n = 1`).
* Smoothness. The question asks for `fⱼ` smooth on the cap. Here `fⱼ` is smooth on all of `ℝⁿ`
  and vanishes outside the closed cap. This loses nothing. By (9), `φⱼ(t, ·)` decreases rapidly,
  so its Fourier transform, which is `fⱼ` times a smooth factor of modulus one, is smooth. So
  `fⱼ` agrees almost everywhere with such a function, and only the measure `fⱼ dσ` enters.
* Fourier convention. `e^{2πi(tτ + x·ξ)}` is used as in the paper; the question drops the `i`.
* Surface measure. `S` is parametrized by `ξ ↦ (-|ξ|²/2, ξ)` and `dσ` is the image of `dξ`.
  The Euclidean surface measure is `√(1 + |ξ|²) dξ`. This factor is smooth and positive, and
  the statement only uses the measures `fⱼ dσ`. Replacing `fⱼ` by `fⱼ √(1 + |ξ|²)` therefore
  gives the same statement for that normalization.
* Balls. `B(w, r)` is the open Euclidean ball of `ℝ¹⁺ⁿ`. Mathlib's norm on `ℝ × ℝⁿ` is the sup
  norm, so the Euclidean distance is written out.
* Bound. The question's form `C_ε R^ε R^{1/2}` is stated, for every `ε > 0`. The paper writes
  `O(R^{1/2})`, which is stronger.
* Velocities. The paper allows any velocities `v(Tⱼ)` near `±e₁`. The question takes
  `v₁ = e₁, v₂ = -e₁`, which is stated here.
-/

open MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace OMA.S_mo_137834

/-- `ℝⁿ` with its Euclidean norm and Lebesgue measure: the space of `x` and of `ξ`. -/
abbrev E (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- The first standard basis vector `e₁` of `ℝⁿ` (a unit vector when `n ≥ 1`). -/
noncomputable def e₁ (n : ℕ) : E n :=
  WithLp.toLp 2 (fun i => if (i : ℕ) = 0 then 1 else 0)

/-- The point `(-|ξ|²/2, ξ)` of the paraboloid `S`. -/
noncomputable def lift {n : ℕ} (ξ : E n) : ℝ × E n :=
  (-(‖ξ‖ ^ 2) / 2, ξ)

/-- `e^{2πi s}`. -/
noncomputable def expTwoPiI (s : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * s)

/-- The wave `φ = (f dσ)^`, where `dσ` is the image of `dξ` on `S`:
`φ(t, x) = ∫ f(ξ) e^{2πi(t(-|ξ|²/2) + x·ξ)} dξ`. -/
noncomputable def wave {n : ℕ} (f : E n → ℂ) (t : ℝ) (x : E n) : ℂ :=
  ∫ ξ, f ξ * expTwoPiI (t * (lift ξ).1 + ⟪x, ξ⟫)

/-- The spacetime Fourier transform `Ĝ(t, x) = ∫ G(τ, ξ) e^{2πi(tτ + x·ξ)} dτ dξ`. -/
noncomputable def stFourier {n : ℕ} (G : ℝ × E n → ℂ) (t : ℝ) (x : E n) : ℂ :=
  ∫ w, G w * expTwoPiI (t * w.1 + ⟪x, w.2⟫)

/-- The open Euclidean ball `B(w₀, r) = {w : |w - w₀| < r}` of `ℝ¹⁺ⁿ = ℝ × ℝⁿ`. -/
def stBall {n : ℕ} (w₀ : ℝ × E n) (r : ℝ) : Set (ℝ × E n) :=
  {w | Real.sqrt ((w.1 - w₀.1) ^ 2 + ‖w.2 - w₀.2‖ ^ 2) < r}

/-- The hypotheses on one wave packet, from the question and Lemma 4.1 of the paper.
`f` is smooth and supported in the cap `|ξ - v| ≤ c₀ R^{-1/2}`; this is (8). For every `N`,
every `x` and every `R/2 ≤ t ≤ R`, the bound (9) holds:
`|(f dσ)^(t, x)| ≤ K N · R^{-n/4} (1 + |x - (x₀ + t v)| / R^{1/2})^{-N}`. -/
def IsWavePacket {n : ℕ} (R c₀ : ℝ) (K : ℕ → ℝ) (v x₀ : E n) (f : E n → ℂ) : Prop :=
  ContDiff ℝ ∞ f ∧
  Function.support f ⊆ Metric.closedBall v (c₀ * R ^ (-(1 / 2 : ℝ))) ∧
  ∀ (N : ℕ), ∀ t ∈ Set.Icc (R / 2) R, ∀ x : E n,
    ‖wave f t x‖ ≤ K N * R ^ (-(n : ℝ) / 4) / (1 + ‖x - (x₀ + t • v)‖ / R ^ (1 / 2 : ℝ)) ^ N

theorem main :
    ∀ n : ℕ, 0 < n → ∀ c₀ : ℝ, 0 < c₀ →
    ∃ C : ℝ, 0 < C ∧ ∃ R₀ : ℝ, 1 ≤ R₀ ∧
    ∀ K : ℕ → ℝ, ∀ ε : ℝ, 0 < ε → ∃ Cε : ℝ, 0 < Cε ∧
    ∀ R : ℝ, R₀ ≤ R → ∀ (x₁ x₂ : E n) (f₁ f₂ : E n → ℂ),
      IsWavePacket R c₀ K (e₁ n) x₁ f₁ → IsWavePacket R c₀ K (-e₁ n) x₂ f₂ →
      ∃ g : ℝ × E n → ℂ, Integrable g ∧
        (∀ A : Set (ℝ × E n), MeasurableSet A →
          ∫ p in {p : E n × E n | lift p.1 + lift p.2 ∈ A}, f₁ p.1 * f₂ p.2 = ∫ w in A, g w) ∧
        (∀ (t : ℝ) (x : E n), stFourier g t x = wave f₁ t x * wave f₂ t x) ∧
        Function.support g ⊆ stBall (lift (e₁ n) + lift (-e₁ n)) (C * R ^ (-(1 / 2 : ℝ))) ∧
        ∀ w, ‖g w‖ ≤ Cε * R ^ ε * R ^ (1 / 2 : ℝ) := by
  sorry

end OMA.S_mo_137834
