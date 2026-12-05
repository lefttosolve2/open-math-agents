import OMAStatements.S_mo_356892
import Mathlib

open Filter Set Topology OMA.S_mo_356892 in
theorem OMA.solution : type_of% @OMA.S_mo_356892.main := by
  intro choose r hr
  have hf : ∀ b, 0 < factor b ∧ factor b ≤ 1 / 2 := by
    intro b; unfold factor; split_ifs <;> norm_num
  have hb : ∀ n, 0 ≤ run choose r n ∧ run choose r n ≤ r * (1 / 2) ^ n := by
    intro n
    induction n with
    | zero => simp [run, hr.1]
    | succ n ih =>
      obtain ⟨h1, h2⟩ := hf (choose n)
      simp only [run, pow_succ]
      constructor
      · exact mul_nonneg h1.le ih.1
      · calc factor (choose n) * run choose r n ≤ 1 / 2 * run choose r n :=
              mul_le_mul_of_nonneg_right h2 ih.1
          _ ≤ 1 / 2 * (r * (1 / 2) ^ n) := by linarith [ih.2]
          _ = r * ((1 / 2) ^ n * (1 / 2)) := by ring
  refine ⟨fun n => ⟨(hb n).1, ?_⟩, ?_, ?_⟩
  · calc run choose r n ≤ r * (1 / 2) ^ n := (hb n).2
      _ ≤ 1 * 1 := mul_le_mul hr.2 (pow_le_one₀ (by norm_num) (by norm_num)) (by positivity)
          (by norm_num)
      _ = 1 := by norm_num
  · have hlim : Tendsto (fun n => r * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
        (by norm_num)).const_mul r
      simpa using this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun n => (hb n).1) (fun n => (hb n).2)
  · intro hr0 n
    induction n with
    | zero => simpa [run] using hr0
    | succ n ih => exact mul_pos (hf _).1 ih
