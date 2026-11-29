import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Tactic

/-! The generalized cycle-index coefficients are simultaneous permutation
factorization counts. After translating the first permutation to the identity,
each remaining factor is determined by the first factor and the input offsets.

Source: https://mathoverflow.net/questions/228811
-/

namespace OMA.S_mo_228811

open Equiv

def cycles {n : ℕ} (π : Perm (Fin n)) : ℕ :=
  π.cycleType.card + (n - π.cycleType.sum)

noncomputable def cycleIndex {n m : ℕ} (π : Fin (m + 1) → Perm (Fin n)) :
    MvPolynomial (Fin (m + 1)) ℕ :=
  ∑ σ : Perm (Fin n), MvPolynomial.monomial
    (Finsupp.equivFunOnFinite.symm fun i => cycles (σ * π i)) 1

theorem main :
    (∀ (n m : ℕ) (π : Fin (m + 1) → Perm (Fin n)) (c : Fin (m + 1) → ℕ),
      (cycleIndex π).coeff (Finsupp.equivFunOnFinite.symm c) =
        ((Finset.univ : Finset (Fin (m + 1) → Perm (Fin n))).filter
          (fun ρ => (∀ i, cycles (ρ i) = c i) ∧
            ∀ i, (ρ 0)⁻¹ * ρ i = (π 0)⁻¹ * π i)).card) ∧
    (∀ (n : ℕ) (π : Fin 2 → Perm (Fin n)) (a b : ℕ),
      (cycleIndex (m := 1) π).coeff (Finsupp.equivFunOnFinite.symm ![a, b]) =
        ((Finset.univ : Finset (Perm (Fin n))).filter
          (fun σ => cycles σ = a ∧ cycles (σ * (π 0)⁻¹ * π 1) = b)).card) := by sorry

end OMA.S_mo_228811
