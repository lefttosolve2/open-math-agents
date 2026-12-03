import OMAStatements.S_mo_304145

namespace OMA.P_mo_304145
open OMA.S_mo_304145 MeasureTheory

theorem solution : ∀ s : ℝ, 0 < s → s < 1 →
    ¬ MeasureTheory.MemLp (fun _ : ℝ => (1 : ℝ)) 2 MeasureTheory.volume ∧
    ¬ MeasureTheory.MemLp (fun _ : ℝ => (2 : ℝ)) 2 MeasureTheory.volume ∧
    MeasureTheory.Integrable (fun x => fracConst 1 s x * 2) ∧
    MeasureTheory.Integrable (fun x => fracConst 2 s x * 1) ∧
    (∫ x : ℝ, fracConst 1 s x * 2) = ∫ x : ℝ, fracConst 2 s x * 1 := by
  intro s _ _
  have hfrac : ∀ c x : ℝ, fracConst c s x = 0 := by
    intro c x
    dsimp only [fracConst]
    have h0 : ∀ y : ℝ, (2 * c - c - c) / |y| ^ (1 + 2 * s) = 0 := fun y => by ring
    simp_rw [h0]
    simp
  have hnot_mem : ∀ c : ℝ, c ≠ 0 → ¬ MemLp (fun _ : ℝ => c) 2 (volume : Measure ℝ) := by
    intro c hc h
    have hlt := h.eLpNorm_lt_top
    rw [eLpNorm_const' c (by norm_num : (2 : ENNReal) ≠ 0) (by norm_num : (2 : ENNReal) ≠ ⊤)] at hlt
    have hvol : (volume : Measure ℝ) Set.univ = ⊤ := Real.volume_univ
    rw [hvol] at hlt
    have hpos : (0 : ℝ) < 1 / ENNReal.toReal 2 := by norm_num
    rw [ENNReal.top_rpow_of_pos hpos, ENNReal.mul_top (by simp [hc])] at hlt
    exact lt_irrefl _ hlt
  refine ⟨hnot_mem 1 one_ne_zero, hnot_mem 2 two_ne_zero, ?_, ?_, ?_⟩
  · simp_rw [hfrac, zero_mul]
    exact integrable_zero _ _ _
  · simp_rw [hfrac, zero_mul]
    exact integrable_zero _ _ _
  · simp_rw [hfrac, zero_mul]

end OMA.P_mo_304145

theorem OMA.solution : type_of% @OMA.S_mo_304145.main := OMA.P_mo_304145.solution
