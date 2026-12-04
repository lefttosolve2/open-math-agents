import OMAStatements.S_oeis_a093525

open OMA.S_oeis_a093525

theorem OMA.solution : type_of% @OMA.S_oeis_a093525.main := by
  let v : ℝ := 13 / 720 - Real.pi ^ 2 / 15015
  change 1 / 60 < v ∧ ∀ n : ℤ, n ≠ 0 → n ≠ 57 →
    |v - 1 / 57| < |v - 1 / (n : ℝ)|
  have hpi : Real.pi < (63 : ℝ) / 20 :=
    lt_of_lt_of_le Real.pi_lt_d2 (by norm_num)
  have hsq_lower : (3 : ℝ) ^ 2 < Real.pi ^ 2 :=
    (sq_lt_sq₀ (by norm_num : (0 : ℝ) ≤ 3) Real.pi_pos.le).2 Real.pi_gt_three
  have hsq_upper : Real.pi ^ 2 < ((63 : ℝ) / 20) ^ 2 :=
    (sq_lt_sq₀ Real.pi_pos.le (by norm_num : (0 : ℝ) ≤ 63 / 20)).2 hpi
  have hmid : 1 / 57 + 1 / 58 < 2 * v := by
    dsimp [v]
    nlinarith only [hsq_upper]
  have hv : v < 1 / 57 := by
    dsimp [v]
    nlinarith only [hsq_lower]
  refine ⟨?_, ?_⟩
  · linarith only [hmid]
  · intro n _ hn57
    rw [abs_of_neg (sub_neg.mpr hv)]
    have hfar (hrec : 1 / (n : ℝ) ≤ 1 / 58) :
        -(v - 1 / 57) < |v - 1 / (n : ℝ)| := by
      calc
        -(v - 1 / 57) < v - 1 / (n : ℝ) := by linarith only [hmid, hrec]
        _ ≤ |v - 1 / (n : ℝ)| := le_abs_self _
    by_cases hnpos : 0 < n
    · by_cases hnlt : n < 57
      · have hpos : 0 < (n : ℝ) := by exact_mod_cast hnpos
        have hlt : (n : ℝ) < 57 := by exact_mod_cast hnlt
        have hrec : (1 : ℝ) / 57 < 1 / (n : ℝ) :=
          one_div_lt_one_div_of_lt hpos hlt
        rw [abs_of_neg (sub_neg.mpr (hv.trans hrec))]
        linarith only [hrec]
      · have hnge : (58 : ℤ) ≤ n := by omega
        have hge : (58 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnge
        exact hfar (one_div_le_one_div_of_le (by norm_num) hge)
    · have hnle : n ≤ 0 := le_of_not_gt hnpos
      have hle : (n : ℝ) ≤ 0 := by exact_mod_cast hnle
      have hrec : 1 / (n : ℝ) ≤ 0 := one_div_nonpos.mpr hle
      exact hfar (hrec.trans (by norm_num))
