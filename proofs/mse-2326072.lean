import OMAStatements.S_mse_2326072
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2326072.main := by
  intro a b c ha hb hc h1 h2 h3
  have hs : ∀ n, a n + b n + c n ≤ (2 / 3 : ℝ) ^ n * (a 0 + b 0 + c 0) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have e1 := h1 n
      have e2 := h2 n
      have e3 := h3 n
      rw [pow_succ]
      nlinarith
  have hS : Filter.Tendsto (fun n => (2 / 3 : ℝ) ^ n * (a 0 + b 0 + c 0)) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num)).mul_const (a 0 + b 0 + c 0)
  refine ⟨?_, ?_, ?_⟩
  · exact squeeze_zero (fun n => (ha n).le) (fun n => by linarith [hs n, hb n, hc n]) hS
  · exact squeeze_zero (fun n => (hb n).le) (fun n => by linarith [hs n, ha n, hc n]) hS
  · exact squeeze_zero (fun n => (hc n).le) (fun n => by linarith [hs n, ha n, hb n]) hS
