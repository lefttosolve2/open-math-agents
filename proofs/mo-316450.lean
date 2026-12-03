import OMAStatements.S_mo_316450

namespace OMA.P_mo_316450
open OMA.S_mo_316450

theorem solution :
  (Finset.univ.filter (fun p : Bool × Bool => 1 ≤ |sign p.1 * sign p.2|)).card = 4 ∧
  ∀ c : ℝ, 1 ≤ 2*Real.exp (-c) → c ≤ Real.log 2 := by
  refine ⟨by decide, fun c hc => ?_⟩
  have h1 : Real.exp c ≤ 2 := by
    have hpos : 0 < Real.exp c := Real.exp_pos c
    rw [Real.exp_neg] at hc
    have : Real.exp c * 1 ≤ Real.exp c * (2 * (Real.exp c)⁻¹) :=
      mul_le_mul_of_nonneg_left hc (le_of_lt hpos)
    have hcancel : Real.exp c * (2 * (Real.exp c)⁻¹) = 2 := by
      field_simp [ne_of_gt hpos]
    linarith
  have := Real.log_le_log (Real.exp_pos c) h1
  rwa [Real.log_exp] at this

end OMA.P_mo_316450

theorem OMA.solution : type_of% @OMA.S_mo_316450.main := OMA.P_mo_316450.solution
