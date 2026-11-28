import OMAStatements.S_mo_208955
import Mathlib

-- Problem: mo-208955. The L2 operator norm of the circulant matrix with nonnegative first row a
-- equals the sum of the entries of a.
-- Upper bound: the matrix is the sum over k of a k times a permutation matrix, each of which is
-- unitary and so has norm one. Lower bound: the all-ones vector is an eigenvector with
-- eigenvalue the sum of the a k.

namespace OMA.P_mo_208955

open OMA.S_mo_208955
open Matrix Finset
open scoped BigOperators Matrix.Norms.L2Operator

/-- The cyclic shift permutation matrix. -/
def P {m : ℕ} (k : Fin (m + 1)) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
  fun i j => if j - i = k then 1 else 0

theorem P_unitary {m : ℕ} (k : Fin (m + 1)) :
    P k ∈ unitary (Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) := by
  rw [← Matrix.unitaryGroup, Matrix.mem_unitaryGroup_iff]
  ext i l
  simp only [Matrix.mul_apply, Matrix.star_apply, P, Matrix.one_apply, sub_eq_iff_eq_add]
  by_cases h : i = l
  · subst h
    simp
  · simp [h, Ne.symm h]

theorem norm_P {m : ℕ} (k : Fin (m + 1)) : ‖P k‖ = 1 :=
  CStarRing.norm_of_mem_unitary (P_unitary k)

theorem decomp {m : ℕ} (a : Fin (m + 1) → ℝ) : RowCirculant a = ∑ k, (a k : ℂ) • P k := by
  ext i j
  simp [Matrix.sum_apply, P, RowCirculant]

theorem upper {m : ℕ} (a : Fin (m + 1) → ℝ) (ha : ∀ j, 0 ≤ a j) :
    ‖RowCirculant a‖ ≤ ∑ j, a j := by
  rw [decomp]
  refine (norm_sum_le _ _).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [norm_smul, norm_P, mul_one, Complex.norm_real, Real.norm_of_nonneg (ha k)]

theorem lower {m : ℕ} (a : Fin (m + 1) → ℝ) (ha : ∀ j, 0 ≤ a j) :
    ∑ j, a j ≤ ‖RowCirculant a‖ := by
  have hs : 0 ≤ ∑ j, a j := Finset.sum_nonneg fun j _ => ha j
  let x : EuclideanSpace ℂ (Fin (m + 1)) := WithLp.toLp 2 fun _ => 1
  have hx : 0 < ‖x‖ := by
    rw [norm_pos_iff]
    intro h
    have := congrArg (fun v : EuclideanSpace ℂ (Fin (m + 1)) => v 0) h
    simp [x] at this
  have key := Matrix.l2_opNorm_mulVec (RowCirculant a) x
  have hmv : (EuclideanSpace.equiv (Fin (m + 1)) ℂ).symm (RowCirculant a *ᵥ x.ofLp)
      = ((∑ j, a j : ℝ) : ℂ) • x := by
    ext i
    simp [x, RowCirculant, Matrix.mulVec, dotProduct]
    exact (Equiv.sum_comp (Equiv.subRight i) fun j => (a j : ℂ))
  rw [hmv, norm_smul, Complex.norm_real, Real.norm_of_nonneg hs] at key
  exact le_of_mul_le_mul_right key hx

end OMA.P_mo_208955

theorem OMA.solution : type_of% @OMA.S_mo_208955.main := by
  intro n hn a ha
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact le_antisymm (OMA.P_mo_208955.upper a ha) (OMA.P_mo_208955.lower a ha)
