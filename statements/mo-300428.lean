import Mathlib

/-!
# The Ore commutation rule for differential operators

https://mathoverflow.net/questions/300428

On real vector-valued paths, differentiating after multiplication by
a time-dependent matrix gives multiplication by the derivative of the
matrix plus multiplication after differentiation. The same identity gives
the correction term when reversing the order in the implicit equation.
-/

namespace OMA.S_mo_300428

noncomputable def D {n : ℕ} (x : ℝ → Fin n → ℝ) (t : ℝ) (i : Fin n) : ℝ :=
  deriv (fun s ↦ x s i) t

def M {n : ℕ} (B : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (x : ℝ → Fin n → ℝ) (t : ℝ) : Fin n → ℝ :=
  (B t).mulVec (x t)

theorem main :
    ∀ (n : ℕ) (t : ℝ) (A B : ℝ → Matrix (Fin n) (Fin n) ℝ)
      (x : ℝ → Fin n → ℝ),
    (∀ i j, DifferentiableAt ℝ (fun s ↦ B s i j) t) →
    (∀ i, DifferentiableAt ℝ (fun s ↦ x s i) t) →
    let Bdot : Matrix (Fin n) (Fin n) ℝ := fun i j ↦ deriv (fun s ↦ B s i j) t
    D (M B x) t = Bdot.mulVec (x t) + M B (D x) t ∧
      (M B (D x) t + M A x t = 0 ↔
        D (M B x) t + M A x t = Bdot.mulVec (x t)) := by
  sorry

end OMA.S_mo_300428
