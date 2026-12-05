import OMAStatements.S_mo_281713
import Mathlib

open OMA.S_mo_281713 Finset Set
open scoped MatrixOrder Matrix.Norms.L2Operator

private theorem least_scale {n : ℕ} {A B : Mat n} (hA : 0 ≤ A) (hB : 1 ≤ B) :
    IsLeast (scales A B) (gamma A B) := by
  have hnorm : A ≤ ‖A‖ • (1 : Mat n) := by
    simpa only [Algebra.smul_def, mul_one] using hA.isSelfAdjoint.le_algebraMap_norm_self
  let d := max 1 ‖A‖
  have hd : d ∈ scales A B := by
    refine ⟨le_max_left _ _, hnorm.trans ?_⟩
    exact (smul_le_smul_of_nonneg_right (le_max_right _ _) zero_le_one).trans
      (smul_le_smul_of_nonneg_left hB ((show (0 : ℝ) ≤ 1 by norm_num).trans (le_max_left _ _)))
  apply IsClosed.isLeast_csInf
  · change IsClosed ({c : ℝ | 1 ≤ c} ∩ {c : ℝ | A ≤ c • B})
    refine isClosed_Ici.inter ?_
    have hc : Continuous (fun c : ℝ => c • B) := continuous_id.smul continuous_const
    exact isClosed_le continuous_const hc
  · exact ⟨d, hd⟩
  · exact ⟨1, fun _ hx => hx.1⟩

private theorem partial_ge_one {n : ℕ} {A : Mat n} (hA : 0 ≤ A) (t : ℕ) :
    1 ≤ partialSum A t := by
  unfold partialSum
  rw [sum_range_succ', pow_zero]
  simpa only [le_add_iff_nonneg_left] using
    (sum_nonneg fun i (_ : i ∈ range t) => CStarAlgebra.pow_nonneg hA (i + 1))

private theorem total_ge_one {n : ℕ} {A : Mat n} (hA : 0 ≤ A) (hA' : ‖A‖ < 1) :
    1 ≤ totalSum A := by
  have hs := (summable_geometric_of_norm_lt_one hA').sum_add_tsum_nat_add 1
  change (∑ k ∈ range 1, A ^ k) + (∑' k : ℕ, A ^ (k + 1)) = totalSum A at hs
  rw [← hs, sum_range_one, pow_zero]
  exact le_add_of_nonneg_right (tsum_nonneg fun k => CStarAlgebra.pow_nonneg hA (k + 1))

set_option maxHeartbeats 1000000 in
private theorem tail_order {n : ℕ} {A : Mat n} (hA : 0 ≤ A) (hA' : ‖A‖ < 1) (t : ℕ) :
    (1 - ‖A‖ ^ (t + 1)) • totalSum A ≤ partialSum A t ∧ partialSum A t ≤ totalSum A := by
  let k := t + 1
  have hS := summable_geometric_of_norm_lt_one hA'
  have hsum : partialSum A t + A ^ k * totalSum A = totalSum A := by
    have h := hS.sum_add_tsum_nat_add k
    change partialSum A t + (∑' j : ℕ, A ^ (j + k)) = totalSum A at h
    rw [show (∑' j : ℕ, A ^ (j + k)) = A ^ k * totalSum A by
      simp only [Nat.add_comm _ k, pow_add, totalSum, hS.tsum_mul_left]] at h
    exact h
  have hp : 0 ≤ A ^ k := CStarAlgebra.pow_nonneg hA k
  have ht : 0 ≤ totalSum A := zero_le_one.trans (total_ge_one hA hA')
  have hc : Commute (A ^ k) (totalSum A) :=
    Commute.tsum_right _ fun j => (Commute.refl A).pow_pow k j
  have hbound : A ^ k ≤ ‖A‖ ^ k • (1 : Mat n) := by
    have ha : A ^ k ≤ ‖A ^ k‖ • (1 : Mat n) := by
      simpa only [Algebra.smul_def, mul_one] using hp.isSelfAdjoint.le_algebraMap_norm_self
    exact ha.trans (smul_le_smul_of_nonneg_right (norm_pow_le' A (show 0 < k by dsimp [k]; omega)) zero_le_one)
  have hc' : Commute (‖A‖ ^ k • (1 : Mat n) - A ^ k) (totalSum A) :=
    ((Commute.one_left _).smul_left _).sub_left hc
  have hm := hc'.mul_nonneg (sub_nonneg.mpr hbound) ht
  rw [sub_mul, smul_mul_assoc, one_mul, sub_nonneg] at hm
  constructor
  · change (1 - ‖A‖ ^ k) • totalSum A ≤ partialSum A t
    calc
      (1 - ‖A‖ ^ k) • totalSum A = totalSum A - ‖A‖ ^ k • totalSum A := by
        rw [sub_smul, one_smul]
      _ = partialSum A t + (A ^ k * totalSum A - ‖A‖ ^ k • totalSum A) := by
        rw [← add_sub_assoc, hsum]
      _ ≤ partialSum A t := add_le_of_nonpos_right (sub_nonpos.mpr hm)
  · rw [← hsum]
    exact le_add_of_nonneg_right (hc.mul_nonneg hp ht)

private theorem rescale {n : ℕ} {A B : Mat n} {c d : ℝ}
    (hd : 0 < d) (h : d • A ≤ c • B) : A ≤ (c / d) • B := by
  have h' := smul_le_smul_of_nonneg_left h (inv_nonneg.mpr hd.le)
  rwa [smul_smul, smul_smul, inv_mul_cancel₀ hd.ne', one_smul, ← div_eq_inv_mul] at h'

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_281713.main := by
  intro n A B ε hA hB hAn hBn _ _ _ _ t
  have hat := tail_order hA hAn t
  have hbt := tail_order hB hBn t
  have hpt := least_scale (zero_le_one.trans (partial_ge_one hA t)) (partial_ge_one hB t)
  have htot := least_scale (zero_le_one.trans (total_ge_one hA hAn)) (total_ge_one hB hBn)
  refine ⟨hpt, htot, ?_, ?_⟩
  · let a := 1 - ‖A‖ ^ (t + 1)
    have ha : 0 < a := sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) hAn (by omega))
    have ha' : a ≤ 1 := by dsimp [a]; linarith [pow_nonneg (norm_nonneg A) (t + 1)]
    rw [mul_comm]
    apply (le_div_iff₀ ha).mp
    apply htot.2
    refine ⟨(le_div_iff₀ ha).2 (by linarith [hpt.1.1]), ?_⟩
    exact rescale ha (hat.1.trans (hpt.1.2.trans
      (smul_le_smul_of_nonneg_left hbt.2 (by linarith [hpt.1.1]))))
  · let b := 1 - ‖B‖ ^ (t + 1)
    have hb : 0 < b := sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) hBn (by omega))
    have hb' : b ≤ 1 := by dsimp [b]; linarith [pow_nonneg (norm_nonneg B) (t + 1)]
    apply hpt.2
    refine ⟨(le_div_iff₀ hb).2 (by linarith [htot.1.1]), ?_⟩
    apply rescale hb
    calc
      b • partialSum A t ≤ b • totalSum A := smul_le_smul_of_nonneg_left hat.2 hb.le
      _ ≤ b • (gamma (totalSum A) (totalSum B) • totalSum B) :=
        smul_le_smul_of_nonneg_left htot.1.2 hb.le
      _ = gamma (totalSum A) (totalSum B) • (b • totalSum B) := smul_comm _ _ _
      _ ≤ gamma (totalSum A) (totalSum B) • partialSum B t :=
        smul_le_smul_of_nonneg_left hbt.1 (by linarith [htot.1.1])
