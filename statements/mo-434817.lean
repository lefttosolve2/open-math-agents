import Mathlib

/-!
# When two diffusion generators differ by a drift

Vladimir S Matveev answers the question about changing the Riemannian metric
by comparing the second-order symbols of the generators.
https://mathoverflow.net/questions/434817#434850

In coordinates A is the inverse metric (with any common normalization)
and b is the first-order coefficient, including the terms from
differentiating the metric. The criterion applies to all symmetric
second-order coefficient fields and hence also to inverse metrics.
-/

namespace OMA.S_mo_434817

open scoped BigOperators

def step {n : ℕ} (i j : Fin n) : ℝ := if i = j then 1 else 0

def along {n : ℕ} (x : Fin n → ℝ) (i : Fin n) (t : ℝ) : Fin n → ℝ :=
  fun j => x j + t * step i j

noncomputable def partialDeriv {n : ℕ} (i : Fin n) (f : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) : ℝ :=
  deriv (fun t => f (along x i t)) 0

noncomputable def drift {n : ℕ} (b : (Fin n → ℝ) → Fin n → ℝ)
    (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i, b x i * partialDeriv i f x

noncomputable def generator {n : ℕ} (A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (b : (Fin n → ℝ) → Fin n → ℝ) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  (∑ i, ∑ j, A x i j * partialDeriv i (partialDeriv j f) x) + drift b f x

theorem main :
    ∀ (n : ℕ) (A₁ A₂ : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
      (b₁ b₂ : (Fin n → ℝ) → Fin n → ℝ),
      (∀ x, (A₁ x).IsSymm) → (∀ x, (A₂ x).IsSymm) →
        ((∃ b : (Fin n → ℝ) → Fin n → ℝ,
            ∀ f : (Fin n → ℝ) → ℝ, ContDiff ℝ ⊤ f →
              ∀ x, generator A₂ b₂ f x = generator A₁ b₁ f x + drift b f x)
          ↔ A₁ = A₂) := by
  sorry

end OMA.S_mo_434817
