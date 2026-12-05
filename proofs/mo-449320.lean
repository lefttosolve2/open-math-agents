import OMAStatements.S_mo_449320
import Mathlib

open Matrix Filter
open OMA.S_mo_449320

theorem OMA.solution : type_of% @OMA.S_mo_449320.main := by
  let c : ℕ → ℝ := fun n => if Even n then 1 else 2
  have hc (n : ℕ) : 0 < c n := by unfold c; split <;> norm_num
  refine ⟨fun n => c n • (1 : Matrix (Cols n) (Cols n) ℝ), fun n => 1, ?_, ?_, ?_⟩
  · intro n
    refine ⟨Matrix.PosDef.one.smul (hc n), Matrix.PosDef.one, ?_⟩
    intro i j hij
    simp [hij]
  · intro n F hF
    unfold statistic
    rw [Matrix.mul_one, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.smul_mul, Matrix.mul_nonsing_inv _ hF, Matrix.trace_smul, Matrix.trace_one]
    change c n * (Fintype.card (Fin (n+1)) : ℝ) / _ = c n
    rw [Fintype.card_fin, Nat.cast_add, Nat.cast_one, mul_div_cancel_right₀ _ (by positivity)]
  · rintro ⟨l, hl⟩
    have h₀ : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
      tendsto_atTop_mono (fun n => by simp only [id_eq]; omega) tendsto_id
    have h₁ : Tendsto (fun n : ℕ => 2*n+1) atTop atTop :=
      tendsto_atTop_mono (fun n => by simp only [id_eq]; omega) tendsto_id
    have he (n : ℕ) : Even (2*n) := ⟨n, by omega⟩
    have ho (n : ℕ) : ¬ Even (2*n+1) := by rintro ⟨k, hk⟩; omega
    have hOne : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (nhds l) := by
      simpa [Function.comp_def, he] using hl.comp h₀
    have hTwo : Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (nhds l) := by
      simpa [Function.comp_def, ho] using hl.comp h₁
    have e₁ : l = (1 : ℝ) := tendsto_nhds_unique hOne tendsto_const_nhds
    have e₂ : l = (2 : ℝ) := tendsto_nhds_unique hTwo tendsto_const_nhds
    norm_num [e₁] at e₂
