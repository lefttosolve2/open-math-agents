import OMAStatements.S_mo_486745
import Mathlib

-- Problem: mo-486745
-- Upstream: https://mathoverflow.net/questions/486745
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


open OMA.S_mo_486745 Set in
theorem OMA.solution : type_of% @OMA.S_mo_486745.main := by
  intro Q ρ π γ hγ0 hγ1 hQ hπ hd t ht
  have hv : ∀ s ∈ Ici (0:ℝ), HasDerivWithinAt (fun s => Real.exp s • (F (ρ s) - F π))
      (Real.exp s • (F (Q (ρ s)) - F π)) (Ici 0) s := by
    intro s hs
    have h := (Real.hasDerivAt_exp s).hasDerivWithinAt.smul ((hd s hs).sub_const (F π))
    refine h.congr_deriv ?_
    rw [← smul_add]
    congr 1
    abel
  have hb : ∀ s, ‖Real.exp s • (F (Q (ρ s)) - F π)‖ ≤ γ * ‖Real.exp s • (F (ρ s) - F π)‖ + 0 := by
    intro s
    have h := hQ (ρ s) π
    rw [hπ] at h
    unfold W₁ at h
    rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos s), add_zero]
    nlinarith [Real.exp_pos s]
  have hg := norm_le_gronwallBound_of_norm_deriv_right_le (a := 0) (b := t)
    (f := fun s => Real.exp s • (F (ρ s) - F π))
    (f' := fun s => Real.exp s • (F (Q (ρ s)) - F π)) (δ := ‖F (ρ 0) - F π‖) (K := γ) (ε := 0)
    (fun s hs => ((hv s hs.1).continuousWithinAt).mono Icc_subset_Ici_self)
    (fun s hs => (hv s hs.1).mono (Ici_subset_Ici.mpr hs.1))
    (by simp) (fun s _ => hb s) t ⟨ht, le_refl t⟩
  rw [gronwallBound_ε0, sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos t)] at hg
  unfold W₁
  have e : Real.exp ((γ - 1) * t) = Real.exp (γ * t) * Real.exp (-t) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e]
  have h1 : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
  have := mul_le_mul_of_nonneg_left hg (Real.exp_pos (-t)).le
  calc ‖F (ρ t) - F π‖ = Real.exp (-t) * (Real.exp t * ‖F (ρ t) - F π‖) := by
        rw [← mul_assoc, h1, one_mul]
    _ ≤ _ := this
    _ = _ := by ring
