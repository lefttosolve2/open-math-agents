import OMAStatements.S_mse_1568644
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1568644.main := by
  have key : ∀ p : Polynomial ℝ, (∀ x, |p.eval x| ≤ 1) → ∀ x y, p.eval x = p.eval y := by
    intro p hp x y
    have hd : p.degree ≤ 0 := by
      by_contra h
      push_neg at h
      have ht := Polynomial.abs_tendsto_atTop p h
      obtain ⟨z, hz⟩ := (ht.eventually_gt_atTop 1).exists
      linarith [hp z]
    rw [Polynomial.eq_C_of_degree_le_zero hd]
    simp
  refine ⟨?_, ?_⟩
  · rintro ⟨p, hp⟩
    have h := key p (fun x => by rw [← hp]; exact Real.abs_sin_le_one x) 0 (Real.pi / 2)
    rw [← hp, ← hp, Real.sin_zero, Real.sin_pi_div_two] at h
    norm_num at h
  · rintro ⟨p, hp⟩
    have h := key p (fun x => by rw [← hp]; exact Real.abs_cos_le_one x) 0 Real.pi
    rw [← hp, ← hp, Real.cos_zero, Real.cos_pi] at h
    norm_num at h
