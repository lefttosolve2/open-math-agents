import OMAStatements.S_mo_482125
import Mathlib

theorem OMA.der482125 (θ : ℝ) (hne : 1 + θ ≠ 0) :
    HasDerivAt (fun θ : ℝ => 1 / (1 + θ)) (-(1 / (1 + θ) ^ 2)) θ := by
  have h1 : HasDerivAt (fun θ : ℝ => 1 + θ) 1 θ := by
    simpa using (hasDerivAt_id θ).const_add 1
  have h2 : HasDerivAt (fun θ : ℝ => (1 + θ)⁻¹) (-1 / (1 + θ) ^ 2) θ := h1.inv hne
  have h3 : (fun θ : ℝ => 1 / (1 + θ)) = fun θ : ℝ => (1 + θ)⁻¹ := by
    funext y
    rw [one_div]
  rw [h3]
  exact h2.congr_deriv (by ring)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_482125.main) := by
  intro h
  apply h 1 one_pos
  refine ⟨fun θ => 1 / (1 + θ), ?_, ?_, ?_⟩
  · intro θ hθ
    have hne : (1 + θ) ≠ 0 := by linarith
    have hd := OMA.der482125 θ hne
    refine ⟨hd.differentiableAt, ?_⟩
    rw [hd.deriv]
    field_simp
    ring
  · simp
  · have hd := OMA.der482125 0 (by norm_num)
    rw [hd.deriv]
    norm_num
