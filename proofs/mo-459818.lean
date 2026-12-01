import OMAStatements.S_mo_459818

/-!
Let `L = Dg(x)` and `D_s = L e_s`. By linearity, for vectors `a, b`,
`((L (g a)) b)_j = ∑_{k, i} a_i b_k T(i, j, k)` with `T(i, j, k) = ∑_s g_{s i} (D_s)_{j k}`.
The first condition says `T(i, j, k) = T(k, j, i)`. If it holds, exchanging the two summation
indices gives the second condition; conversely the second condition for `a = e_i`, `b = e_k`
is exactly `T(i, j, k) = T(k, j, i)`.
-/

open Matrix
open scoped Matrix.Norms.Elementwise
open OMA.S_mo_459818

namespace MO459818

variable {n : ℕ}

theorem single_eq (s : Fin n) :
    (fun j : Fin n => if s = j then (1 : ℝ) else 0) = Pi.single s 1 := by
  funext j
  rw [Pi.single_apply]
  simp only [eq_comm]

theorem expand (L : E n →L[ℝ] Mat n) (v : E n) : L v = ∑ s, v s • L (Pi.single s 1) := by
  have h := LinearMap.pi_apply_eq_sum_univ (L : E n →ₗ[ℝ] Mat n) v
  simpa [single_eq] using h

theorem mulVec_formula (g0 : Mat n) (L : E n →L[ℝ] Mat n) (a b : E n) (j : Fin n) :
    ((L (g0 *ᵥ a)) *ᵥ b) j
      = ∑ k, ∑ i, a i * b k * ∑ s, g0 s i * (L (Pi.single s 1)) j k := by
  rw [expand L (g0 *ᵥ a)]
  simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun s _ => by ring

theorem sum_single (p q : Fin n) (f : Fin n → Fin n → ℝ) :
    ∑ k, ∑ i, (Pi.single p (1 : ℝ) : E n) i * (Pi.single q (1 : ℝ) : E n) k * f i k = f p q := by
  rw [Finset.sum_eq_single q, Finset.sum_eq_single p]
  · simp
  · intro i _ hi
    simp [Pi.single_eq_of_ne hi]
  · intro h
    exact absurd (Finset.mem_univ p) h
  · intro k _ hk
    refine Finset.sum_eq_zero fun i _ => ?_
    simp [Pi.single_eq_of_ne hk]
  · intro h
    exact absurd (Finset.mem_univ q) h

end MO459818

open MO459818 in
theorem OMA.solution : type_of% @OMA.S_mo_459818.main := by
  intro n g _ _ x
  constructor
  · intro H a b
    funext j
    rw [mulVec_formula, mulVec_formula, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    have hT := H i j k
    rw [Finset.sum_sub_distrib, sub_eq_zero] at hT
    rw [hT]
    ring
  · intro H i j k
    have h := congrFun (H (Pi.single i 1) (Pi.single k 1)) j
    rw [mulVec_formula, mulVec_formula] at h
    have e1 := sum_single i k
      (fun i' k' => ∑ s, g x s i' * (fderiv ℝ g x (Pi.single s 1)) j k')
    have e2 := sum_single k i
      (fun i' k' => ∑ s, g x s i' * (fderiv ℝ g x (Pi.single s 1)) j k')
    rw [Finset.sum_sub_distrib, sub_eq_zero]
    exact (e1.symm.trans h).trans e2
