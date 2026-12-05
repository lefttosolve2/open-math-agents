import OMAStatements.S_mo_467391

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_467391.main := by
  dsimp only
  have ha : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by
    rw [ae_iff]
    simp
  have hf : (fun x : ℝ => if x = 0 then (1 : ℝ) else 0) =ᵐ[volume] 0 := by
    filter_upwards [ha] with x hx
    simp [hx]
  constructor
  · intro ξ
    apply integral_eq_zero_of_ae
    filter_upwards [ha] with x hx
    simp [hx]
  · intro hc
    have he : (fun x : ℝ => if x = 0 then (1 : ℝ) else 0) = 0 :=
      (hc.ae_eq_iff_eq volume continuous_zero).mp hf
    have h0 := congrFun he 0
    norm_num at h0