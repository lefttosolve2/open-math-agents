import OMAStatements.S_mo_482125
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_482125.main) := by
  intro h
  apply h 1 one_pos
  let L : ℝ → ℝ := fun t => (1+t)⁻¹
  have hd (t : ℝ) (ht : 0 ≤ t) : HasDerivAt L (-1 / (1+t)^2) t := by
    have hx : 1+t ≠ 0 := by linarith
    simpa [L, Pi.add_def, Pi.inv_def, id_eq] using ((hasDerivAt_const t (1:ℝ)).add (hasDerivAt_id t)).inv hx
  refine ⟨L, ?_, by simp [L], by rw [(hd 0 le_rfl).deriv]; norm_num⟩
  intro t ht
  refine ⟨(hd t ht).differentiableAt,?_⟩
  rw [(hd t ht).deriv]
  dsimp [L]
  have ht' : 1+t ≠ 0 := by linarith
  field_simp
  <;> ring
