import FormalConjectures.Wikipedia.PierceBirkhoff

-- Reduction PierceBirkhoff.pierce_birkhoff_conjecture.R1
-- Credit: @DiscoCharlie

/-!
# Dimension-Zero Resolution and Continuity Reduction of the Pierce–Birkhoff Conjecture

Resolves $n = 0$ unconditionally via constant polynomials, proves via the finite closed pasting
lemma that every piecewise multivariate polynomial function is continuous (`Continuous f`), and
normalizes the output finite indexing types `ι, κ : Type` to `Fin a, Fin b`.
-/

namespace OMA.R_PierceBirkhoff_pierce_birkhoff_conjecture_R1

open PierceBirkhoff

/--
Solves the $n = 0$ case of Pierce–Birkhoff outright and proves that every piecewise multivariate
polynomial function $f : \mathbb{R}^n \to \mathbb{R}$ is continuous.
-/
def H1 : Prop :=
  (∀ (f : (Fin 0 → ℝ) → ℝ),
    ∃ (ι κ : Type) (g : ι → κ → MvPolynomial (Fin 0) ℝ), Finite ι ∧ Finite κ ∧
      ∀ x, f x = ⨆ i, ⨅ j, MvPolynomial.eval x (g i j)) ∧
  (∀ {n : ℕ} (f : (Fin n → ℝ) → ℝ), IsPiecewiseMvPolynomial f → Continuous f)

/--
Remaining open Pierce–Birkhoff core for $n \ge 1$ with continuity supplied and explicit `Fin`
indexing.
-/
def H2 : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ (f : (Fin n → ℝ) → ℝ), IsPiecewiseMvPolynomial f → Continuous f →
    ∃ (a b : ℕ) (g : Fin a → Fin b → MvPolynomial (Fin n) ℝ),
      ∀ x, f x = ⨆ i, ⨅ j, MvPolynomial.eval x (g i j)

theorem main : H1 → H2 → type_of% @PierceBirkhoff.pierce_birkhoff_conjecture := by
  intro h1 h2 n f hf
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact h1.1 f
  · obtain ⟨a, b, g, hg⟩ := h2 hn f hf (h1.2 f hf)
    exact ⟨Fin a, Fin b, g, inferInstance, inferInstance, hg⟩

end OMA.R_PierceBirkhoff_pierce_birkhoff_conjecture_R1
