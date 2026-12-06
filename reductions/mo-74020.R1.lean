import OMAStatements.S_mo_74020

-- Reduction mo-74020.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_74020_R1

open OMA.S_mo_74020

def H1 : Prop := (∀ (a b c d : P → ℝ) (g : ℝ → ℝ) (X : P → P) (L : P → ℝ) (U : Set P),
      IsOpen U → Differentiable ℝ g → (∀ q ∈ U, DifferentiableAt ℝ L (X q)) →
      (∀ q ∈ U, L (X q) = q.1) →
      (∀ q ∈ U, HasDerivAt (fun t => X (q.1,t))
        (c (X q) * g q.1 + d (X q), -(a (X q) * g q.1 + b (X q))) q.2) →
      ∃ z : P → ℝ, (∀ s : ℝ, (s,0) ∈ U → z (X (s,0)) = g s) ∧
        ∀ q ∈ U, let p := X q; DifferentiableAt ℝ z p ∧ z p = g q.1 ∧
          (c p * z p + d p ≠ 0 → dy z p ≠ 0 → SolvesAt a b c d z p))

def H2 : Prop := -- Identical ratios even on the entire square need not determine any node.
    (∃ a b c d : P → ℝ, ContDiff ℝ ⊤ a ∧ ContDiff ℝ ⊤ b ∧
      ContDiff ℝ ⊤ c ∧ ContDiff ℝ ⊤ d ∧ ∀ K : ℝ, ∃ z w : P → ℝ,
      ContDiff ℝ ⊤ z ∧ ContDiff ℝ ⊤ w ∧ ∀ p : P,
        SolvesAt a b c d z p ∧ SolvesAt a b c d w p ∧
        ratio z p = ratio w p ∧ w p - z p = K)

def H3 : Prop := -- Uniformly small perturbations of the ratios (in particular at the boundary)
    -- can mask order-one changes at every grid node, even with invertible ratios.
    (∀ ε : ℝ, 0 < ε → ∃ a b c d z w : P → ℝ,
      ContDiff ℝ ⊤ a ∧ ContDiff ℝ ⊤ b ∧ ContDiff ℝ ⊤ c ∧ ContDiff ℝ ⊤ d ∧
      ContDiff ℝ ⊤ z ∧ ContDiff ℝ ⊤ w ∧
      ∀ p ∈ square, a p * d p - b p * c p ≠ 0 ∧
        SolvesAt a b c d z p ∧ SolvesAt a b c d w p ∧
        |ratio z p - ratio w p| < ε ∧ 1 ≤ |z p - w p|)

def H4 : Prop := -- An isolated singular node can make the original quotient unsolvable.
    (∃ a b c d z : P → ℝ, ContDiff ℝ ⊤ a ∧ ContDiff ℝ ⊤ b ∧
      ContDiff ℝ ⊤ c ∧ ContDiff ℝ ⊤ d ∧ ContDiff ℝ ⊤ z ∧
      (∀ p : P, p ≠ (0,0) → SolvesAt a b c d z p) ∧
      ∀ w : P → ℝ, ¬ SolvesAt a b c d w (0,0))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_74020.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_74020_R1
