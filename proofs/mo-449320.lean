import OMAStatements.S_mo_449320
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_449320.main := by
  refine ⟨fun n => (if Even n then (1 : ℝ) else 2) • (1 : Matrix _ _ ℝ), fun n => 1, ?_, ?_, ?_⟩
  · intro n
    have hc : (0 : ℝ) < (if Even n then (1 : ℝ) else 2) := by split_ifs <;> norm_num
    refine ⟨Matrix.PosDef.one.smul hc, Matrix.PosDef.one, ?_⟩
    intro i j hij
    simp [Matrix.smul_apply, Matrix.one_apply_ne hij]
  · intro n F hF
    unfold OMA.S_mo_449320.statistic
    beta_reduce
    have h1 : F * ((if Even n then (1 : ℝ) else 2) •
        (1 : Matrix (OMA.S_mo_449320.Cols n) (OMA.S_mo_449320.Cols n) ℝ)) * F.transpose
        = (if Even n then (1 : ℝ) else 2) • (F * F.transpose) := by
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    have h2 : F * (1 : Matrix (OMA.S_mo_449320.Cols n) (OMA.S_mo_449320.Cols n) ℝ) * F.transpose
        = F * F.transpose := by
      rw [Matrix.mul_one]
    rw [h1, h2, Matrix.smul_mul, Matrix.mul_nonsing_inv _ hF, Matrix.trace_smul, Matrix.trace_one]
    have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
    simp only [Fintype.card_fin, smul_eq_mul]
    push_cast
    field_simp
  · rintro ⟨l, hl⟩
    have he : Filter.Tendsto (fun k : ℕ => 2 * k) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.2 fun b => ⟨b, fun k hk => by omega⟩
    have ho : Filter.Tendsto (fun k : ℕ => 2 * k + 1) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.2 fun b => ⟨b, fun k hk => by omega⟩
    have h1 := hl.comp he
    have h2 := hl.comp ho
    have e1 : ((fun n : ℕ => if Even n then (1 : ℝ) else 2) ∘ fun k : ℕ => 2 * k)
        = fun _ => (1 : ℝ) := by
      funext k
      simp
    have e2 : ((fun n : ℕ => if Even n then (1 : ℝ) else 2) ∘ fun k : ℕ => 2 * k + 1)
        = fun _ => (2 : ℝ) := by
      funext k
      simp
    rw [e1] at h1
    rw [e2] at h2
    have hl1 : l = 1 := tendsto_nhds_unique h1 tendsto_const_nhds
    have hl2 : l = 2 := tendsto_nhds_unique h2 tendsto_const_nhds
    linarith
