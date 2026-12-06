import OMAStatements.S_mo_442057

-- Reduction mo-442057.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_442057_R1

open OMA.S_mo_442057

def H1 : Prop := -- (1) Exact Bernstein central moments (0, 1, 2, 3, 4), bounds, and contraction
    (∀ (n : ℕ) (x : ℝ), 1 ≤ n → x ∈ Set.Icc (0 : ℝ) 1 →
      bernsteinOp n (fun _ => 1) x = 1 ∧
      (∀ k : ℕ, 0 ≤ bernsteinBasis n k x) ∧
      (∀ (h : ℝ → ℝ) (M : ℝ), 0 ≤ M → (∀ y ∈ Set.Icc (0 : ℝ) 1, |h y| ≤ M) →
        |bernsteinOp n h x| ≤ M) ∧
      (∑ k ∈ Finset.range (n + 1), ((k : ℝ) / n - x) * bernsteinBasis n k x = 0) ∧
      (∑ k ∈ Finset.range (n + 1), ((k : ℝ) / n - x) ^ 2 * bernsteinBasis n k x =
        x * (1 - x) / n) ∧
      (∑ k ∈ Finset.range (n + 1), ((k : ℝ) / n - x) ^ 2 * bernsteinBasis n k x ≤
        1 / (4 * (n : ℝ))) ∧
      (∑ k ∈ Finset.range (n + 1), ((k : ℝ) / n - x) ^ 3 * bernsteinBasis n k x =
        x * (1 - x) * (1 - 2 * x) / (n : ℝ) ^ 2) ∧
      (|∑ k ∈ Finset.range (n + 1), ((k : ℝ) / n - x) ^ 3 * bernsteinBasis n k x| ≤
        1 / (8 * (n : ℝ) ^ 2)) ∧
      (∑ k ∈ Finset.range (n + 1), ((k : ℝ) / n - x) ^ 4 * bernsteinBasis n k x =
        3 * x ^ 2 * (1 - x) ^ 2 / (n : ℝ) ^ 2 +
          x * (1 - x) * (1 - 6 * x * (1 - x)) / (n : ℝ) ^ 3) ∧
      (∑ k ∈ Finset.range (n + 1), ((k : ℝ) / n - x) ^ 4 * bernsteinBasis n k x ≤
        3 / (16 * (n : ℝ) ^ 2)))

def H2 : Prop := -- (2) Popoviciu's explicit modulus-of-continuity bound (5/4)
    (∀ (f : ℝ → ℝ) (n : ℕ) (x : ℝ),
      ContinuousOn f (Set.Icc (0 : ℝ) 1) → 1 ≤ n → x ∈ Set.Icc (0 : ℝ) 1 →
      |bernsteinOp n f x - f x| ≤ (5 / 4 : ℝ) * modCont f (1 / Real.sqrt n))

def H3 : Prop := -- (3) Explicit sharp bounds for Lipschitz (r = 1) and C^{1,1} (r = 2)
    (∀ (f : ℝ → ℝ) (L : ℝ) (n : ℕ) (x : ℝ),
      0 ≤ L → (∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1, |f v - f u| ≤ L * |v - u|) →
      1 ≤ n → x ∈ Set.Icc (0 : ℝ) 1 →
      |bernsteinOp n f x - f x| ≤ L / (2 * Real.sqrt n))

def H4 : Prop := (∀ (f f' : ℝ → ℝ) (L : ℝ) (n : ℕ) (x : ℝ),
      0 ≤ L →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt f (f' t) (Set.Icc (0 : ℝ) 1) t) →
      (∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1, |f' v - f' u| ≤ L * |v - u|) →
      1 ≤ n → x ∈ Set.Icc (0 : ℝ) 1 →
      |bernsteinOp n f x - f x| ≤ L / (8 * (n : ℝ))) ∧ -- (4) Breaking O(1/n) saturation via Micchelli's U_{n, 2} for C^{3,1} (r = 4)
    (∀ (f : ℝ → ℝ) (n : ℕ) (x : ℝ),
      booleanSum2 n f x =
        bernsteinPoly n (fun k => 2 * f ((k : ℝ) / n) - bernsteinOp n f ((k : ℝ) / n)) x) ∧ (∀ (f f' f'' f''' : ℝ → ℝ) (M₂ M₃ L₃ : ℝ) (n : ℕ) (x : ℝ),
      0 ≤ M₂ → 0 ≤ M₃ → 0 ≤ L₃ →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt f (f' t) (Set.Icc (0 : ℝ) 1) t) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt f' (f'' t) (Set.Icc (0 : ℝ) 1) t) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt f'' (f''' t) (Set.Icc (0 : ℝ) 1) t) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, |f'' t| ≤ M₂) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, |f''' t| ≤ M₃) →
      (∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1, |f''' v - f''' u| ≤ L₃ * |v - u|) →
      1 ≤ n → x ∈ Set.Icc (0 : ℝ) 1 →
      |booleanSum2 n f x - f x| ≤
        M₂ / (8 * (n : ℝ) ^ 2) + M₃ / (6 * (n : ℝ) ^ 2) + L₃ / (32 * (n : ℝ) ^ 2)) ∧ -- (5) Exact quadratic comparison on f(x) = x^2
    (∀ (n : ℕ) (x : ℝ), 1 ≤ n →
      bernsteinOp n (fun t => t ^ 2) x - x ^ 2 = x * (1 - x) / (n : ℝ) ∧
      booleanSum2 n (fun t => t ^ 2) x - x ^ 2 = x * (1 - x) / (n : ℝ) ^ 2 ∧
      |bernsteinOp n (fun t => t ^ 2) (1 / 2) - (1 / 2 : ℝ) ^ 2| = 1 / (4 * (n : ℝ)) ∧
      |booleanSum2 n (fun t => t ^ 2) (1 / 2) - (1 / 2 : ℝ) ^ 2| = 1 / (4 * (n : ℝ) ^ 2))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_442057.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_442057_R1
