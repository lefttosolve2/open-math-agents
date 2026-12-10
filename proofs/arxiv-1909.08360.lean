import OMAStatements.S_arxiv_1909_08360
import Mathlib

-- Problem: arxiv-1909.08360
-- Upstream: https://arxiv.org/abs/1909.08360
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux190908360
open OMA.S_arxiv_1909_08360

theorem V_deriv (ν lam w₀ forcing t : ℝ) :
    HasDerivAt (vorticityFormula ν lam w₀ forcing)
      (forcing * Real.exp (-lam * t) - ν * vorticityFormula ν lam w₀ forcing t) t := by
  have hn : HasDerivAt (fun s => Real.exp (-ν * s)) (Real.exp (-ν * t) * (-ν)) t := by
    have := ((hasDerivAt_id t).const_mul (-ν)).exp
    simpa using this
  have hl : HasDerivAt (fun s => Real.exp (-lam * s)) (Real.exp (-lam * t) * (-lam)) t := by
    have := ((hasDerivAt_id t).const_mul (-lam)).exp
    simpa using this
  by_cases h : ν = lam
  · subst h
    have h3 := (hn.mul_const w₀).add (((hasDerivAt_id t).mul hn).mul_const forcing)
    have e : vorticityFormula ν ν w₀ forcing =
        fun s => Real.exp (-ν * s) * w₀ + id s * Real.exp (-ν * s) * forcing := by
      funext s; simp [vorticityFormula]
    rw [e]
    refine h3.congr_deriv ?_
    simp only [id]; ring
  · have h3 := (hn.mul_const w₀).add ((hl.sub hn).const_mul (forcing / (ν - lam)))
    have e : vorticityFormula ν lam w₀ forcing =
        fun s => Real.exp (-ν * s) * w₀ +
          forcing / (ν - lam) * (Real.exp (-lam * s) - Real.exp (-ν * s)) := by
      funext s; simp [vorticityFormula, h]
    rw [e]
    refine h3.congr_deriv ?_
    have : ν - lam ≠ 0 := sub_ne_zero.mpr h
    field_simp
    ring

end OMA.Aux190908360

open OMA.S_arxiv_1909_08360 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1909_08360.main := by
  intro ν lam _ _ w₀ forcing W hW0 hW t ht
  set V := vorticityFormula ν lam w₀ forcing with hV
  let E : ℝ → ℝ := fun s => Real.exp (ν * s) * (W s - V s)
  have hE : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt E 0 (Set.Ici 0) s := by
    intro s hs
    have he : HasDerivAt (fun s => Real.exp (ν * s)) (Real.exp (ν * s) * ν) s := by
      have := ((hasDerivAt_id s).const_mul ν).exp
      simpa using this
    have h1 := he.hasDerivWithinAt (s := Set.Ici 0) |>.mul
      ((hW s hs).sub (OMA.Aux190908360.V_deriv ν lam w₀ forcing s).hasDerivWithinAt)
    have h2 := h1.congr_deriv (show _ = (0:ℝ) by simp only [Pi.sub_apply]; ring)
    exact h2
  have hcont : ContinuousOn E (Set.Icc 0 t) := by
    intro s hs
    exact ((hE s hs.1).continuousWithinAt).mono Set.Icc_subset_Ici_self
  have hconst := constant_of_has_deriv_right_zero hcont
    (fun x hx => (hE x hx.1).mono (Set.Ici_subset_Ici.mpr hx.1)) t ⟨ht, le_rfl⟩
  have hE0 : E 0 = 0 := by
    simp only [E, hW0, hV, vorticityFormula]; split_ifs <;> simp
  rw [hE0] at hconst
  have hpos : Real.exp (ν * t) ≠ 0 := (Real.exp_pos _).ne'
  have := (mul_eq_zero.mp hconst).resolve_left hpos
  linarith
