import OMAStatements.S_mo_66014
import Mathlib

open OMA.S_mo_66014
open scoped BigOperators

private lemma colBound {d : ℕ} (A : Space d →L[ℝ] Space d) (ε : ℝ) (he : 0 ≤ ε)
    (h : ∀ i, ‖A (coordinateBasis d i)‖ ≤ ε) : ‖A‖ ≤ Real.sqrt d * ε := by
  apply A.opNorm_le_bound (by positivity)
  intro x
  let b := coordinateBasis d
  have hx : A x = ∑ i, (x i) • A (b i) := by
    conv_lhs => rw [← b.sum_repr x]
    simp [b, coordinateBasis]
  have hc := Real.sum_sqrt_mul_sqrt_le (s := (Finset.univ : Finset (Fin d))) (f := fun _ => (1 : ℝ)) (g := fun i => (x i)^2) (by simp) (by intros; positivity)
  have hs : ∑ i, ‖x i‖ ≤ Real.sqrt d * ‖x‖ := by
    simpa [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs, Real.norm_eq_abs, sq_abs] using hc
  rw [hx]
  calc
    _ ≤ ∑ i, ‖x i • A (b i)‖ := norm_sum_le _ _
    _ ≤ ∑ i, ‖x i‖ * ε := Finset.sum_le_sum fun i _ => by rw [norm_smul]; exact mul_le_mul_of_nonneg_left (h i) (norm_nonneg _)
    _ = (∑ i, ‖x i‖) * ε := (Finset.sum_mul ..).symm
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hs he]

theorem OMA.solution : type_of% @OMA.S_mo_66014.main := by
  intro d ε T f he ht _ hf
  let E := interpolate (fun i => f (coordinateBasis d i))
  let A := E - T
  have hA : ‖A‖ ≤ Real.sqrt d * ε := by
    apply colBound A ε he
    intro i
    have hi := hf (coordinateBasis d i)
    rw [norm_sub_rev] at hi
    simpa [A, E, interpolate, coordinateBasis] using hi
  change ((1 / 2 : ℝ) • (E + E.adjoint)).adjoint = _ ∧ _
  constructor
  · simp [reconstruct, E, smul_add, add_comm]
  · change ‖(1 / 2 : ℝ) • (E + E.adjoint) - T‖ ≤ _
    have eqn : (1 / 2 : ℝ) • (E + E.adjoint) - T = (1 / 2 : ℝ) • (A + A.adjoint) := by
      dsimp [A]
      simp only [map_sub, ht]
      module
    rw [eqn, norm_smul]
    have ha : ‖A.adjoint‖ = ‖A‖ := ContinuousLinearMap.adjoint.norm_map A
    norm_num [Real.norm_eq_abs]
    linarith [norm_add_le A A.adjoint]
