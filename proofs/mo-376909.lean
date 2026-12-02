import OMAStatements.S_mo_376909

namespace OMA.X_mo_376909

theorem s0 : HasSum (fun n : ℕ => ((1 : ℝ) / 2) ^ (n + 1)) 1 := by
  have := hasSum_geometric_two.mul_left (1 / 2)
  convert this using 1
  all_goals first | rfl | (funext n; ring) | norm_num

theorem s1 : HasSum (fun n : ℕ => (n : ℝ) * ((1 : ℝ) / 2) ^ (n + 1)) 1 := by
  have h := (hasSum_coe_mul_geometric_of_norm_lt_one (𝕜 := ℝ) (r := 1 / 2)
    (by norm_num)).mul_left (1 / 2)
  convert h using 1
  all_goals first | rfl | (funext n; ring) | norm_num

theorem s2 : HasSum (fun n : ℕ => (n : ℝ) ^ 2 * ((1 : ℝ) / 2) ^ (n + 1)) 3 := by
  have hs : Summable (fun n : ℕ => (n : ℝ) ^ 2 * ((1 : ℝ) / 2) ^ (n + 1)) := by
    have := (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 2 (r := 1 / 2)
      (by norm_num)).mul_left (1 / 2)
    convert this using 1
    all_goals first | rfl | (funext n; ring)
  set T := ∑' n : ℕ, (n : ℝ) ^ 2 * ((1 : ℝ) / 2) ^ (n + 1) with hT
  have hshift := hs.tsum_eq_zero_add
  have hsplit : (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ 2 * ((1 : ℝ) / 2) ^ (n + 1 + 1)) =
      fun n : ℕ => (1 / 2) * ((n : ℝ) ^ 2 * ((1 : ℝ) / 2) ^ (n + 1)) +
        (1 / 2) * (2 * ((n : ℝ) * ((1 : ℝ) / 2) ^ (n + 1)) + ((1 : ℝ) / 2) ^ (n + 1)) := by
    funext n; push_cast; ring
  have hsum2 : HasSum (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ 2 * ((1 : ℝ) / 2) ^ (n + 1 + 1))
      ((1 / 2) * T + (1 / 2) * (2 * 1 + 1)) := by
    rw [hsplit]
    exact (hs.hasSum.mul_left (1 / 2)).add ((((s1.mul_left 2)).add s0).mul_left (1 / 2))
  have hT' : T = 0 + ((1 / 2) * T + (1 / 2) * (2 * 1 + 1)) := by
    rw [← hsum2.tsum_eq]
    convert hshift using 2
    simp
  have h3 : T = 3 := by linarith
  rw [← h3]
  exact hs.hasSum

end OMA.X_mo_376909

open OMA.X_mo_376909 in
theorem OMA.solution : type_of% @OMA.S_mo_376909.main := by
  let p : ℕ → ℝ := fun n => (if n = 1 then 9 / 10 else 0) + 1 / 10 * ((1 : ℝ) / 2) ^ (n + 1)
  refine ⟨p, 1, 9 / 10 + 1 / 10 * 3, fun n => ?_, ?_, ?_, ?_, by norm_num⟩
  · have : (0 : ℝ) < 1 / 10 * ((1 : ℝ) / 2) ^ (n + 1) := by positivity
    have : (0 : ℝ) ≤ if n = 1 then 9 / 10 else 0 := by split_ifs <;> norm_num
    simp only [p]; linarith
  · have h := (hasSum_ite_eq 1 (9 / 10 : ℝ)).add (s0.mul_left (1 / 10))
    convert h using 1
    all_goals first | rfl | norm_num
  · have h := (hasSum_ite_eq 1 (9 / 10 : ℝ)).add (s1.mul_left (1 / 10))
    convert h using 1
    all_goals first | rfl | norm_num | skip
    funext n
    simp only [p]
    by_cases hn : n = 1
    · subst hn; norm_num
    · simp only [hn, if_false]; ring
  · have h := (hasSum_ite_eq 1 (9 / 10 : ℝ)).add (s2.mul_left (1 / 10))
    convert h using 1
    all_goals first | rfl | norm_num | skip
    funext n
    simp only [p]
    by_cases hn : n = 1
    · subst hn; norm_num
    · simp only [hn, if_false]; ring
