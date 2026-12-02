import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R1_H2_R1_H1_R2

-- Credit: @Oceanswave

/-!
Proof of `OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R1_H2_R1_H1_R2.H3`.

Split the total incidence sum `∑ p ∈ S, deg(p) = 4 * |A| ≥ 4 * δ * n²` into heavy vertices
`H = {p ∈ S | 2 * δ * n ≤ deg(p)}` and light vertices `S \ H`. Each light vertex contributes strictly
less than `2 * δ * n` and there are at most `|S| ≤ n` of them, so the light vertices contribute at
most `2 * δ * n²`. Hence `∑ p ∈ H, deg(p) ≥ 2 * δ * n²`. Since every vertex satisfies
`deg(p) ≤ |S| ≤ n`, this forces `|H| * n ≥ 2 * δ * n²`, whence `|H| ≥ 2 * δ * n`.
-/

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R1_H2_R1_H1_R2.H3 := by
  classical
  dsimp only [OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R1_H2_R1_H1_R2.H3]
  intro δ hδ n S A hSn hsum hdeg hA
  let deg : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun p => ((A.filter (fun L => p ∈ L)).card : ℝ)
  let H := S.filter (fun p => 2 * δ * (n : ℝ) ≤ deg p)
  change 2 * δ * (n : ℝ) ≤ (H.card : ℝ) ∧ 2 * δ * (n : ℝ) ^ 2 ≤ ∑ p ∈ H, deg p
  have hSnR : (S.card : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hSn
  have hsumR : ∑ p ∈ S, deg p = 4 * (A.card : ℝ) := by
    have hcast : ((∑ p ∈ S, (A.filter (fun L => p ∈ L)).card : ℕ) : ℝ) = ((4 * A.card : ℕ) : ℝ) :=
      congrArg Nat.cast hsum
    push_cast at hcast
    exact hcast
  have hsplit : (∑ p ∈ H, deg p) +
      (∑ p ∈ S.filter (fun p => ¬ 2 * δ * (n : ℝ) ≤ deg p), deg p) = ∑ p ∈ S, deg p :=
    Finset.sum_filter_add_sum_filter_not S (fun p => 2 * δ * (n : ℝ) ≤ deg p) deg
  have hlight : ∑ p ∈ S.filter (fun p => ¬ 2 * δ * (n : ℝ) ≤ deg p), deg p ≤
      2 * δ * (n : ℝ) ^ 2 := by
    calc
      ∑ p ∈ S.filter (fun p => ¬ 2 * δ * (n : ℝ) ≤ deg p), deg p
          ≤ ∑ _p ∈ S.filter (fun p => ¬ 2 * δ * (n : ℝ) ≤ deg p), (2 * δ * (n : ℝ)) := by
            refine Finset.sum_le_sum fun p hp => ?_
            exact le_of_not_ge (Finset.mem_filter.mp hp).2
      _ = ((S.filter (fun p => ¬ 2 * δ * (n : ℝ) ≤ deg p)).card : ℝ) * (2 * δ * (n : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (S.card : ℝ) * (2 * δ * (n : ℝ)) := by
            have hle : ((S.filter (fun p => ¬ 2 * δ * (n : ℝ) ≤ deg p)).card : ℝ) ≤ (S.card : ℝ) :=
              Nat.cast_le.mpr (Finset.card_filter_le _ _)
            exact mul_le_mul_of_nonneg_right hle (by positivity)
      _ ≤ (n : ℝ) * (2 * δ * (n : ℝ)) :=
            mul_le_mul_of_nonneg_right hSnR (by positivity)
      _ = 2 * δ * (n : ℝ) ^ 2 := by ring
  have hHsum : 2 * δ * (n : ℝ) ^ 2 ≤ ∑ p ∈ H, deg p := by linarith
  have hHupper : ∑ p ∈ H, deg p ≤ (H.card : ℝ) * (n : ℝ) := by
    calc
      ∑ p ∈ H, deg p ≤ ∑ _p ∈ H, (n : ℝ) := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hpS : p ∈ S := (Finset.mem_filter.mp hp).1
        have hle : deg p ≤ (S.card : ℝ) := Nat.cast_le.mpr (hdeg p hpS)
        exact hle.trans hSnR
      _ = (H.card : ℝ) * (n : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
  refine ⟨?_, hHsum⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, mul_zero]
    exact Nat.cast_nonneg _
  · have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    nlinarith
