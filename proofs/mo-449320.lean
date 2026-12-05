import OMAStatements.S_mo_449320
open OMA.S_mo_449320
namespace OMAAux_S_mo_449320
open Matrix
theorem main_aux :
    ∃ A B : (n : ℕ) → Matrix (Cols n) (Cols n) ℝ,
      (∀ n, (A n).PosDef ∧ (B n).PosDef ∧
        (∀ i j, i ≠ j → A n i j = 0 ∧ B n i j = 0)) ∧
      (∀ n (F : Matrix (Rows n) (Cols n) ℝ), IsUnit (F * F.transpose).det →
        statistic (A n) (B n) F = if Even n then 1 else 2) ∧
      ¬ ∃ l : ℝ, Filter.Tendsto (fun n : ℕ => if Even n then (1 : ℝ) else 2)
        Filter.atTop (nhds l)  := by
  let c : ℕ → ℝ := fun n => if Even n then 1 else 2
  have hc : ∀ n, 0 < c n := by
    intro n
    simp only [c]
    split_ifs <;> norm_num
  refine ⟨fun n => diagonal (fun _ => c n), fun n => 1, ?_, ?_, ?_⟩
  · intro n
    refine ⟨PosDef.diagonal (fun _ => hc n), PosDef.one, fun i j hij => ?_⟩
    exact ⟨diagonal_apply_ne _ hij, one_apply_ne hij⟩
  · intro n F hF
    have e : (diagonal (fun _ => c n) : Matrix (Cols n) (Cols n) ℝ) = c n • 1 := by
      rw [smul_one_eq_diagonal]
    unfold statistic
    dsimp only
    rw [e, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.smul_mul,
      mul_nonsing_inv _ hF, trace_smul, trace_one]
    have : ((n:ℝ)+1) ≠ 0 := by positivity
    rw [Fintype.card_fin, smul_eq_mul]
    push_cast
    field_simp
    rfl
  · rintro ⟨l, hl⟩
    have h1 : Filter.Tendsto (fun k : ℕ => (1:ℝ)) Filter.atTop (nhds l) := by
      have := hl.comp (Filter.tendsto_id.const_mul_atTop' (by norm_num : 0 < 2))
      refine this.congr (fun k => ?_)
      simp
    have h2 : Filter.Tendsto (fun k : ℕ => (2:ℝ)) Filter.atTop (nhds l) := by
      have := hl.comp ((Filter.tendsto_add_atTop_nat 1).comp
        (Filter.tendsto_id.const_mul_atTop' (by norm_num : 0 < 2)))
      refine this.congr (fun k => ?_)
      simp [Nat.even_add_one]
    have a := tendsto_nhds_unique h1 tendsto_const_nhds
    have b := tendsto_nhds_unique h2 tendsto_const_nhds
    rw [a] at b
    norm_num at b
end OMAAux_S_mo_449320

theorem OMA.solution : type_of% @OMA.S_mo_449320.main := by exact @OMAAux_S_mo_449320.main_aux
