import OMAStatements.S_mo_204422
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_204422.main := by
  intro μ hμ hLaw hIndep hex
  obtain ⟨C, hC⟩ := hex
  have h := hC (fun _ => 1) (differentiable_const _)
  have e : ∀ x, fderiv ℝ (fun _ : MeasureTheory.Lp ℝ 2 OMA.S_mo_204422.dt => (1:ℝ)) x = 0 :=
    fun x => by simp
  simp [e] at h
  <;> first
    | exact absurd h (by norm_num)
    | exact absurd h (by simp)
    | (have h2 := (EReal.coe_le_coe_iff (x := 1) (y := 0)).1 (by simpa using h)
       norm_num at h2)
