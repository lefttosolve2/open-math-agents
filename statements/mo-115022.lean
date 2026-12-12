import Mathlib

/-!
# Is this extension of the Selberg class trivial?

Source: https://mathoverflow.net/questions/115022
Credit: @SirMacke

Question (rlo): let `L(s) = ∑_{n ≥ 1} a(n) n^{-s}` satisfy

1. the Dirichlet series and Euler product axioms of the Selberg class (in particular
   `a(n) = O(n^ε)`);
2. a functional equation `Λ(1 - s) = ε · Λ̄(s)`, `Λ̄(s) = conj(Λ(conj s))`, for
   `Λ(s) = L(s) Q^s ∏_{j=1}^k Γ(λ_j s + μ_j)^{a_j}` with *rational* exponents `a_j`
   (possibly negative, possibly non-integral), valid when `s` and `1 - s` are in the region
   of analyticity;
3. `L` continues analytically to all of `ℂ`, except possibly a simple pole at `s = 1` and the
   finitely many branch cuts `(-∞ + i y_j, 1/2 + i y_j)`, `y_j = Im μ_j`.

Must `L` lie in the Selberg class? `main` states the affirmative answer.

Formalization choices.
* Axiom 1 is taken verbatim from the Selberg class (`IsSelbergClass` below, same as in the
  statement `wp-is-selberg-class-of-dirichlet-series-equal-to-class-of-automorphic-l-functions`):
  `a 1 = 1`, absolute convergence on `Re s > 1`, Ramanujan `a(n) = O(n^ε)`, and
  `L = exp(∑ b(n) n^{-s})` with `b` supported on prime powers, `b(n) = O(n^θ)`, `θ < 1/2`.
  The Gamma data are standard: `Q > 0`, `λ_j > 0`, `Re μ_j ≥ 0`, `|ε| = 1`.
* Axiom 3: the cut `(-∞ + i y, 1/2 + i y)` is the closed horizontal ray
  `{z | Im z = y, Re z ≤ 1/2}` (the branch point itself cannot be a point of analyticity).
  `cutDomain μ` is `ℂ` minus these rays. "Continues with at most a simple pole at 1" is:
  `G(s) = (s - 1) L(s)` (on `Re s > 1`) extends holomorphically to `cutDomain μ`; then
  `L(s) = G(s) / (s - 1)` there. The source states no growth (finite order) condition in its
  modified axioms, so none is imposed here.
* `Γ(z)^{a}` for rational `a` is `exp(a · ℓ(z))` for a holomorphic logarithm `ℓ` of `Γ` on
  `Re z > 0` (`exp ∘ ℓ = Γ` there). Two such logarithms differ by a constant `2πik`, which
  changes the Gamma factor by a constant of modulus one and is absorbed by `ε`, so the
  existential choice of `ℓ` is no restriction.
* The functional equation is imposed for `0 < Re s < 1` with `1 - s` and `conj s` in the
  cut domain. There every Gamma argument has positive real part, `s ≠ 1 ≠ 1 - s`, and both
  sides are holomorphic; the strip minus finitely many horizontal segments is a nonempty
  open set, so by the identity theorem this is the functional equation on the whole region
  where both sides are analytic.
* The conclusion `IsSelbergClass a` is the usual Selberg class (pole of some order `m` at
  `s = 1`, `(s - 1)^m L(s)` entire of finite order, Selberg's functional equation with
  `Γ`-factors to the power one, Ramanujan and Euler product).
-/

namespace OMA.S_mo_115022

open Complex

/-- The closed horizontal ray `{z | Im z = y, Re z ≤ 1/2}`, i.e. the cut `(-∞ + iy, 1/2 + iy)`. -/
def cut (y : ℝ) : Set ℂ := {z | z.im = y ∧ z.re ≤ 1 / 2}

/-- `ℂ` minus the branch cuts at heights `Im μ_j`. -/
def cutDomain {k : ℕ} (mu : Fin k → ℂ) : Set ℂ := (⋃ j, cut (mu j).im)ᶜ

/-- `Λ(s) = Q^s ∏_j Γ(λ_j s + μ_j)^{a_j} L(s)` with `Γ(z)^{a} = exp(a ℓ(z))` and
`L(s) = G(s) / (s - 1)`. -/
noncomputable def extCompleted (Q : ℝ) {k : ℕ} (lam : Fin k → ℝ) (mu : Fin k → ℂ) (e : Fin k → ℚ)
    (ℓ G : ℂ → ℂ) (s : ℂ) : ℂ :=
  (Q : ℂ) ^ s * (∏ j, exp ((e j : ℂ) * ℓ ((lam j : ℂ) * s + mu j))) * (G s / (s - 1))

/-- Axiom 1 of the source: Dirichlet series with `a(1) = 1`, absolutely convergent on
`Re s > 1`, Ramanujan bound and Euler product, as in the Selberg class. -/
def DirichletEulerAxioms (a : ℕ → ℂ) : Prop :=
  a 1 = 1 ∧
  (∀ s : ℂ, 1 < s.re → LSeriesSummable a s) ∧
  (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ‖a n‖ ≤ C * (n : ℝ) ^ ε) ∧
  ∃ b : ℕ → ℂ, (∀ n, ¬ IsPrimePow n → b n = 0) ∧
    (∃ θ : ℝ, θ < 1 / 2 ∧ ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ‖b n‖ ≤ C * (n : ℝ) ^ θ) ∧
    ∀ s : ℂ, 1 < s.re → LSeriesSummable b s ∧ LSeries a s = exp (LSeries b s)

/-- The source's extended class: axioms 1, 2 (rational Gamma exponents) and 3 (continuation
to `ℂ` minus the cuts, with at most a simple pole at `1`). -/
def IsExtendedClass (a : ℕ → ℂ) : Prop :=
  DirichletEulerAxioms a ∧
  ∃ (Q : ℝ) (k : ℕ) (lam : Fin k → ℝ) (mu : Fin k → ℂ) (e : Fin k → ℚ) (ω : ℂ)
    (G ℓ : ℂ → ℂ),
    0 < Q ∧ (∀ j, 0 < lam j) ∧ (∀ j, 0 ≤ (mu j).re) ∧ ‖ω‖ = 1 ∧
    DifferentiableOn ℂ G (cutDomain mu) ∧
    (∀ s : ℂ, 1 < s.re → G s = (s - 1) * LSeries a s) ∧
    DifferentiableOn ℂ ℓ {z : ℂ | 0 < z.re} ∧
    (∀ z : ℂ, 0 < z.re → exp (ℓ z) = Gamma z) ∧
    ∀ s : ℂ, 0 < s.re → s.re < 1 → 1 - s ∈ cutDomain mu → starRingEnd ℂ s ∈ cutDomain mu →
      extCompleted Q lam mu e ℓ G (1 - s) =
        ω * starRingEnd ℂ (extCompleted Q lam mu e ℓ G (starRingEnd ℂ s))

/-- The function `Φ(s) = Q^s ∏_j Γ(λ_j s + μ_j) F(s)` of Selberg's functional equation, where
`F(s) = G(s) / (s - 1)^m` is the continuation of the Dirichlet series. -/
noncomputable def selbergCompleted (Q : ℝ) {k : ℕ} (lam : Fin k → ℝ) (mu : Fin k → ℂ) (m : ℕ) (G : ℂ → ℂ)
    (s : ℂ) : ℂ :=
  (Q : ℂ) ^ s * (∏ j, Gamma ((lam j : ℂ) * s + mu j)) * (G s / (s - 1) ^ m)

/-- `F(s) = ∑_{n ≥ 1} a(n) n^{-s}` belongs to the Selberg class: `a(1) = 1`, absolute
convergence on `Re s > 1`, `(s - 1)^m F(s)` entire of finite order, the functional equation
`Φ(s) = ω conj(Φ(1 - conj s))` (on the strip `0 < Re s < 1`, which determines it), the
Ramanujan hypothesis `a(n) = O(n^ε)`, and an Euler product `F = exp(∑ b(n) n^{-s})` with `b`
supported on prime powers and `b(n) = O(n^θ)` for some `θ < 1/2`. -/
def IsSelbergClass (a : ℕ → ℂ) : Prop :=
  a 1 = 1 ∧
  (∀ s : ℂ, 1 < s.re → LSeriesSummable a s) ∧
  (∃ (m : ℕ) (G : ℂ → ℂ), Differentiable ℂ G ∧
    (∃ C ρ : ℝ, ∀ s, ‖G s‖ ≤ C * Real.exp (‖s‖ ^ ρ)) ∧
    (∀ s : ℂ, 1 < s.re → G s = (s - 1) ^ m * LSeries a s) ∧
    ∃ (Q : ℝ) (k : ℕ) (lam : Fin k → ℝ) (mu : Fin k → ℂ) (ω : ℂ),
      0 < Q ∧ (∀ j, 0 < lam j) ∧ (∀ j, 0 ≤ (mu j).re) ∧ ‖ω‖ = 1 ∧
      ∀ s : ℂ, 0 < s.re → s.re < 1 →
        selbergCompleted Q lam mu m G s =
          ω * starRingEnd ℂ (selbergCompleted Q lam mu m G (1 - starRingEnd ℂ s))) ∧
  (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ‖a n‖ ≤ C * (n : ℝ) ^ ε) ∧
  ∃ b : ℕ → ℂ, (∀ n, ¬ IsPrimePow n → b n = 0) ∧
    (∃ θ : ℝ, θ < 1 / 2 ∧ ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ‖b n‖ ≤ C * (n : ℝ) ^ θ) ∧
    ∀ s : ℂ, 1 < s.re → LSeriesSummable b s ∧ LSeries a s = exp (LSeries b s)

/-- Every function in the extended class lies in the Selberg class. -/
theorem main : ∀ a : ℕ → ℂ, IsExtendedClass a → IsSelbergClass a := by
  sorry

end OMA.S_mo_115022
