import OMAStatements.S_mo_150125

namespace OMA.P_mo_150125
open OMA.S_mo_150125

theorem solution : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (O : E ≃ₗᵢ[ℝ] E),
    ContDiff ℝ ⊤ (fun x : E => (2:ℝ) • x) ∧
    ContDiff ℝ ⊤ (fun x : E => (1/2:ℝ) • x) ∧
    (∀ x : E, (1<‖x‖ ∧ ‖x‖<2) ↔ (2<‖(2:ℝ) • x‖ ∧ ‖(2:ℝ) • x‖<4)) ∧
    (∀ x : E, (1/2:ℝ) • ((2:ℝ) • x) = x) ∧
    (∀ x : E, (2:ℝ) • ((1/2:ℝ) • x) = x) ∧
    (∀ x : E, O ((2:ℝ) • x) = (2:ℝ) • O x) := by
  intro E _ _ O
  refine ⟨contDiff_const.smul contDiff_id, contDiff_const.smul contDiff_id,
    fun x => ?_, fun x => ?_, fun x => ?_, fun x => map_smul O (2 : ℝ) x⟩
  · rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  · rw [smul_smul]; norm_num
  · rw [smul_smul]; norm_num

end OMA.P_mo_150125

theorem OMA.solution : type_of% @OMA.S_mo_150125.main := OMA.P_mo_150125.solution
