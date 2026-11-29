import OMAReductions.R_Erdos101_erdos_101_R19_H2_R1_H3_R2_H2_R2

/-! Count ordered apex pairs by summing squared degrees over bases. -/

open Finset

set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R19_H2_R1_H3_R2_H2_R2.H1 := by
  classical
  intro δ hd
  obtain ⟨M, hM⟩ := exists_nat_gt (2 / δ ^ 2)
  refine ⟨δ ^ 2 / 2, by positivity, M, ?_⟩
  intro P T hsize hdense
  let n : ℝ := P.card
  let B := P ×ˢ P
  let I (u : ℝ × ℝ) (b : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ := if T (u,b) then 1 else 0
  let d b := ∑ u ∈ P, I u b
  have hB : (B.card : ℝ) = n ^ 2 := by simp [B, n, sq]
  have htotal : δ * n ^ 3 ≤ ∑ b ∈ B, d b := by
    unfold d
    rw [sum_comm]
    rw [← sum_product']
    exact hdense.trans_eq (by simp [I, B, sum_boole])
  let c u v := ∑ b ∈ B, I u b * I v b
  have hc u v : c u v = (((B.filter fun b => T (u,b) ∧ T (v,b)).card) : ℝ) := by
    unfold c
    rw [← sum_boole]
    apply sum_congr rfl
    intro b _
    simp only [I]
    split_ifs <;> simp_all
  have heq : (∑ b ∈ B, d b ^ 2) = ∑ u ∈ P, ∑ v ∈ P, c u v := by
    simp only [d, sq, sum_mul, mul_sum, c]
    rw [sum_comm]
    apply sum_congr rfl
    intro u _
    rw [sum_comm]
    simp only [mul_comm]
  have hl := sum_le_sum (s := B) (fun b _ =>
    show 2 * (δ*n) * d b - (δ*n)^2 ≤ d b ^ 2 by nlinarith [sq_nonneg (d b - δ*n)])
  rw [sum_sub_distrib, ← mul_sum] at hl
  simp only [sum_const, nsmul_eq_mul, hB] at hl
  have hnM : (M : ℝ) ≤ n := by simpa [n] using (Nat.cast_le (α := ℝ)).mpr hsize
  have hm := (div_lt_iff₀ (sq_pos_of_pos hd)).mp (hM.trans_le hnM)
  have hn : 0 < n := lt_of_lt_of_le ((by positivity : 0 < 2 / δ^2).trans hM) hnM
  have lower : δ^2 * n^4 ≤ ∑ u ∈ P, ∑ v ∈ P, c u v := by
    rw [← heq]
    nlinarith [mul_le_mul_of_nonneg_left htotal (show 0 ≤ 2*(δ*n) by positivity)]
  by_contra! bad
  have upper (u) (hu : u ∈ P) : ∑ v ∈ P, c u v ≤ n * (δ^2 / 2 * n^2) + n^2 := by
    calc
      _ ≤ ∑ v ∈ P, (δ^2 / 2 * n^2 + if u = v then n^2 else 0) := by
        apply sum_le_sum
        intro v hv
        by_cases h : u = v
        · simp only [if_pos h]
          have hh : c u v ≤ n^2 := by
            rw [hc, ← hB]
            exact_mod_cast card_filter_le _ _
          nlinarith [sq_nonneg (δ*n)]
        · simp only [if_neg h, add_zero]
          rw [hc]
          exact (bad u hu v hv h).le
      _ = _ := by simp [sum_add_distrib, hu, n, mul_comm]
  have hub := sum_le_sum upper
  simp only [sum_const, nsmul_eq_mul] at hub
  change _ ≤ n * _ at hub
  nlinarith [mul_pos (sub_pos.mpr hm) (pow_pos hn 3)]
