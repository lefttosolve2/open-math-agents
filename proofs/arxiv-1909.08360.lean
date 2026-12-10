import OMAStatements.S_arxiv_1909_08360
import Mathlib

open OMA.S_arxiv_1909_08360 Set

lemma OMA.P1909.hexp (c s : ℝ) :
    HasDerivAt (fun s => Real.exp (c * s)) (c * Real.exp (c * s)) s := by
  have := ((hasDerivAt_id s).const_mul c).exp
  simp only [id, mul_one] at this
  convert this using 1
  ring

lemma OMA.P1909.formula (ν lam w₀ forcing s : ℝ) :
    HasDerivAt (fun s => vorticityFormula ν lam w₀ forcing s)
      (forcing * Real.exp (-lam * s) - ν * vorticityFormula ν lam w₀ forcing s) s := by
  by_cases h : ν = lam
  · subst h
    have hfun : (fun s => vorticityFormula ν ν w₀ forcing s) =
        fun s => Real.exp (-ν * s) * w₀ + s * Real.exp (-ν * s) * forcing := by
      funext s
      simp [vorticityFormula]
    rw [hfun]
    have := ((OMA.P1909.hexp (-ν) s).mul_const w₀).add
      (((hasDerivAt_id s).mul (OMA.P1909.hexp (-ν) s)).mul_const forcing)
    refine this.congr_deriv ?_
    simp only [vorticityFormula, id, eq_self_iff_true, if_true, ite_true]
    ring
  · have hne : ν - lam ≠ 0 := sub_ne_zero.mpr h
    have hfun : (fun s => vorticityFormula ν lam w₀ forcing s) =
        fun s => Real.exp (-ν * s) * w₀ +
          forcing / (ν - lam) * (Real.exp (-lam * s) - Real.exp (-ν * s)) := by
      funext s
      simp [vorticityFormula, h]
    rw [hfun]
    have := ((OMA.P1909.hexp (-ν) s).mul_const w₀).add
      (((OMA.P1909.hexp (-lam) s).sub (OMA.P1909.hexp (-ν) s)).const_mul (forcing / (ν - lam)))
    refine this.congr_deriv ?_
    simp only [vorticityFormula, if_neg h]
    field_simp
    ring

theorem OMA.solution : type_of% @OMA.S_arxiv_1909_08360.main := by
  intro ν lam hν hlam w₀ forcing W hW0 hW t ht
  have hD : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt (fun s => (W s - vorticityFormula ν lam w₀ forcing s) * Real.exp (ν * s))
      0 (Ici 0) s := by
    intro s hs
    have := ((hW s hs).sub (OMA.P1909.formula ν lam w₀ forcing s).hasDerivWithinAt).mul
      (OMA.P1909.hexp ν s).hasDerivWithinAt
    refine this.congr_deriv ?_
    simp only [Pi.sub_apply]
    ring
  have hcont : ContinuousOn (fun s => (W s - vorticityFormula ν lam w₀ forcing s) * Real.exp (ν * s)) (Icc 0 t) := by
    intro s hs
    exact ((hD s hs.1).continuousWithinAt).mono Icc_subset_Ici_self
  have hconst := constant_of_has_deriv_right_zero hcont
    (fun x hx => (hD x hx.1).mono (Ici_subset_Ici.2 hx.1)) t ⟨ht, le_refl t⟩
  have hF0 : vorticityFormula ν lam w₀ forcing 0 = w₀ := by
    simp only [vorticityFormula]
    split_ifs <;> simp
  simp only [hF0, hW0, sub_self, zero_mul] at hconst
  have hpos : 0 < Real.exp (ν * t) := Real.exp_pos _
  have : W t - vorticityFormula ν lam w₀ forcing t = 0 := by
    rcases mul_eq_zero.1 hconst with h | h
    · exact h
    · exact absurd h hpos.ne'
  exact sub_eq_zero.1 this
