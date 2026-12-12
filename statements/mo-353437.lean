import Mathlib.Analysis.Convex.Birkhoff

/-!
# Discrete adversarial quadratic transport

Source: https://mathoverflow.net/questions/353437

For three equal-weight empirical measures with n atoms each, the first coupling
is a doubly stochastic matrix after multiplying masses by n. The second
coupling is a nonnegative three-index array with the indicated marginals.
For squared Euclidean distance use C i j k = ‖(xᵢ,yⱼ) - zₖ‖². The formula works
for arbitrary costs. Divide both total costs by n to recover probability units.
An upper bound holds precisely when each outer permutation admits an inner
assignment of that cost. Thus the outer maximum can be enumerated and each
inner problem is an ordinary minimum-cost assignment.
-/
namespace OMA.S_mo_353437

abbrev Plan (n : ℕ) := Fin n → Fin n → Fin n → ℝ

def Feasible {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (T : Plan n) : Prop :=
  (∀ i j k, 0 ≤ T i j k) ∧ (∀ i j, ∑ k, T i j k = M i j) ∧
    ∀ k, ∑ i, ∑ j, T i j k = 1

def cost {n : ℕ} (C T : Plan n) : ℝ := ∑ i, ∑ j, ∑ k, T i j k * C i j k

theorem main : ∀ (n : ℕ) (_ : 0 < n) (C : Plan n) (b : ℝ),
    (∀ M ∈ doublyStochastic ℝ (Fin n), ∃ T, Feasible M T ∧ cost C T ≤ b) ↔
      ∀ σ : Equiv.Perm (Fin n), ∃ τ : Equiv.Perm (Fin n), (∑ i, C i (σ i) (τ i)) ≤ b := by
  sorry

end OMA.S_mo_353437
