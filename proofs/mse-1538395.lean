import OMAStatements.S_mse_1538395
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1538395.main := by
  intro a b A B ha hb he ho
  have h2 : Filter.Tendsto (fun n : ℕ => 2 * n) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun n => show n ≤ 2 * n by omega) Filter.tendsto_id
  have h3 : Filter.Tendsto (fun n : ℕ => 2 * n + 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun n => show n ≤ 2 * n + 1 by omega) Filter.tendsto_id
  have hle1 : A ≤ B := le_of_tendsto_of_tendsto' (ha.comp h2) (hb.comp h2)
    (fun n => he _ (even_two_mul n))
  have hle2 : B ≤ A := le_of_tendsto_of_tendsto' (hb.comp h3) (ha.comp h3)
    (fun n => ho _ (odd_two_mul_add_one n))
  linarith
