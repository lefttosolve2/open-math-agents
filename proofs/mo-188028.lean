import OMAStatements.S_mo_188028
import Mathlib.Analysis.Real.Sqrt

open Filter InnerProductSpace
open scoped RealInnerProductSpace Topology

theorem OMA.solution : type_of% @OMA.S_mo_188028.main := by
  intro X H Y _ _ _ _ _ j J u₀ U F v h W D T B hb hj start pos step subg force vel limit
  have est (n k) (hk : k ≤ n) :
      2*J (U n (k+1)) + h n*‖v n k‖^2 ≤ 2*J (U n k) + h n*‖F n k‖^2 := by
    have e := subg n k hk (U n k)
    rw [← neg_sub (j (U n (k+1))) (j (U n k)), step n k hk, inner_neg_right, real_inner_smul_right,
      inner_sub_left, real_inner_self_eq_norm_sq] at e
    have aux := sq_nonneg ‖F n k-v n k‖
    rw [norm_sub_sq_real] at aux
    linarith [mul_nonneg (pos n).le aux]
  have bd (n) : ‖W n‖^2 ≤ 2*J u₀+B := by
    have sums (m : ℕ) (hm : m ≤ n+1) :
        2*J (U n m) + ∑ k ∈ Finset.range m, h n*‖v n k‖^2 ≤
        2*J u₀ + ∑ k ∈ Finset.range m, h n*‖F n k‖^2 := by
      induction m with
      | zero => simp [start]
      | succ m ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        linarith [ih (by omega), est n m (by omega)]
    rw [vel]
    linarith [sums (n+1) le_rfl, hj (U n (n+1)), force n]
  let C := √(2*J u₀+B)
  have bound (z : D) : ‖T z‖ ≤ C*‖z‖ := by
    apply le_of_tendsto' (limit z).norm
    intro n
    exact (norm_inner_le_norm (𝕜 := ℝ) _ _).trans
      (mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le (bd n)) (norm_nonneg _))
  obtain ⟨L, extT, eq⟩ := exists_extension_norm_eq D (T.mkContinuous C bound)
  refine ⟨(toDual ℝ Y).symm L, ?_, ?_⟩
  · rw [LinearIsometryEquiv.norm_map, eq]
    have estT : ‖T.mkContinuous C bound‖ ≤ C :=
      (T.mkContinuous C bound).opNorm_le_bound (Real.sqrt_nonneg _) bound
    exact (Real.le_sqrt (norm_nonneg (T.mkContinuous C bound))
      (show 0 ≤ 2*J u₀+B by linarith [hj u₀])).mp estT
  · intro z
    rw [toDual_symm_apply]
    exact (extT z).symm
