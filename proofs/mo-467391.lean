import OMAStatements.S_mo_467391

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_467391.main := by
  dsimp only
  constructor
  · intro ξ
    calc
      _ = ∫ _ : ℝ, (0 : ℂ) := by
        apply integral_congr_ae
        filter_upwards [volume.ae_ne (0 : ℝ)] with x hx
        simp [hx]
      _ = 0 := integral_zero _ _
  · intro h
    have hpreimage :
        (fun x : ℝ => if x = 0 then (1 : ℝ) else 0) ⁻¹' Set.Ioi 0 = {0} := by
      ext x
      by_cases hx : x = 0 <;> simp [hx]
    apply not_isOpen_singleton (0 : ℝ)
    rw [← hpreimage]
    exact isOpen_Ioi.preimage h
