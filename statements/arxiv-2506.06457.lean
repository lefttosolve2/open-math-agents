import Mathlib

/-!
# Distinct normalized pointed hyperelliptic models

Thomas Bouchet, Erik Davis, Steven R. Groen, Zachary Porat, and Benjamin York,
*Heuristics for (ir)reducibility of p-rank strata of the moduli space of hyperelliptic
curves*, Corollary 3.3. https://arxiv.org/abs/2506.06457

A model is encoded by the monic separable polynomial on the right of the equation
y² = f(x). By the pointed change-of-coordinates criterion of Proposition 3.2,
geometric isomorphism is represented by rescaling x over the algebraic closure.
The equal, nonzero coefficients in degrees 2g−1 and 2g−2 distinguish the models.
-/

namespace OMA.S_arxiv_2506_06457

open Polynomial

def Normalized {F : Type*} [Field F] (g : ℕ) (f : F[X]) : Prop :=
  f.Monic ∧ f.Separable ∧ f.natDegree = 2 * g + 1 ∧ f.coeff (2 * g) = 0 ∧
    f.coeff (2 * g - 1) = f.coeff (2 * g - 2) ∧ f.coeff (2 * g - 1) ≠ 0

def GeometricallyIsomorphic {F : Type*} [Field F] (g : ℕ) (f h : F[X]) : Prop :=
  ∃ u : AlgebraicClosure F, u ≠ 0 ∧
    h.map (algebraMap F (AlgebraicClosure F)) =
      C (u ^ (2 * g + 1)) *
        (f.map (algebraMap F (AlgebraicClosure F))).comp (C u⁻¹ * X)

theorem main :
    ∀ (F : Type*) [Field F] [Finite F] (g : ℕ) (_ : 2 ≤ g)
    (_ : (2 : F) ≠ 0) (_ : ((2 * g + 1 : ℕ) : F) ≠ 0)
    (f h : F[X]) (hf : Normalized g f) (hh : Normalized g h) (hne : f ≠ h),
    ¬ GeometricallyIsomorphic g f h := by
  sorry

end OMA.S_arxiv_2506_06457
