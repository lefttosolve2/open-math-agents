import OMAStatements.S_mo_278501
import Mathlib

-- Problem: mo-278501
-- Upstream: https://mathoverflow.net/questions/278501
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_278501

open OMA.S_mo_278501

private theorem exp_derivative (k t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.exp (k * s)) (k * Real.exp (k * t)) t := by
  simpa [mul_comm] using ((hasDerivAt_id' (x := t)).const_mul k).exp

private theorem exp_scaling {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℝ) (f : ℝ → E) (hf : ∀ t, HasDerivAt f (k • f t) t) (t : ℝ) :
    f t = Real.exp (k * t) • f 0 := by
  have hzero (s : ℝ) :
      HasDerivAt (fun r : ℝ => Real.exp (-k * r) • f r) 0 s := by
    have h := (exp_derivative (-k) s).smul (hf s)
    rw [smul_smul, mul_comm (Real.exp (-k * s)) k, neg_mul k (Real.exp (-k * s)), neg_smul,
      add_neg_cancel] at h
    exact h
  have hconst := is_const_of_deriv_eq_zero
    (fun s => (hzero s).differentiableAt) (fun s => (hzero s).deriv) t 0
  change Real.exp (-k * t) • f t = Real.exp (-k * 0) • f 0 at hconst
  have hcancel : Real.exp (k * t) * Real.exp (-k * t) = 1 := by
    rw [← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero]
  have h := congrArg (fun v => Real.exp (k * t) • v) hconst
  change Real.exp (k * t) • (Real.exp (-k * t) • f t) =
    Real.exp (k * t) • (Real.exp (-k * 0) • f 0) at h
  rw [smul_smul, hcancel, one_smul, mul_zero, Real.exp_zero, one_smul] at h
  exact h

private noncomputable def model : DeRhamOneComplex ℝ (ℝ × ℝ × ℝ) ℝ (ℝ × ℝ) where
  d0 := (ContinuousLinearMap.id ℝ ℝ).prod 0
  d1 := 0
  dStar := 0
  d1_comp_d0 := by simp
  cohom := ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)
  cohom_eq_zero_iff := by
    rintro ⟨x, y⟩ _
    change y = 0 ↔ ∃ z : ℝ, (x, y) = (z, 0)
    constructor
    · rintro rfl
      exact ⟨x, rfl⟩
    · rintro ⟨z, hz⟩
      exact congrArg Prod.snd hz

private theorem model_flow (k : ℝ) (v : ℝ × ℝ × ℝ) :
    IsKahlerEinsteinMCF model k (fun t => Real.exp (k * t) • v) := by
  refine ⟨fun _ => rfl, fun t => ?_⟩
  change HasDerivAt (fun s => Real.exp (k * s) • v)
    (-(0 : ℝ × ℝ × ℝ) + k • (Real.exp (k * t) • v)) t
  simpa [mul_smul] using (exp_derivative k t).smul_const v

end OMA.Aux_mo_278501

open OMA.S_mo_278501 OMA.Aux_mo_278501 in
theorem OMA.solution : type_of% @OMA.S_mo_278501.main := by
  constructor
  · intro C0 C1 C2 H1 _ _ _ _ _ _ _ _ D lam α hα
    have hexact (f : C0) : D.cohom (D.d0 f) = 0 :=
      (D.cohom_eq_zero_iff (D.d0 f) (D.d1_comp_d0 f)).2 ⟨f, rfl⟩
    have hderiv (t : ℝ) :
        HasDerivAt (fun s => D.cohom (α s)) (lam • D.cohom (α t)) t := by
      simpa [Function.comp_def, map_add, map_neg, map_smul, hexact] using
        D.cohom.hasFDerivAt.comp_hasDerivAt t (hα.2 t)
    have hscale := exp_scaling lam (fun s => D.cohom (α s)) hderiv
    have hzero (t : ℝ) : D.cohom (α t) = 0 ↔ IsExact D (α t) :=
      D.cohom_eq_zero_iff (α t) (hα.1 t)
    have hham : IsHamiltonianFlow D α ↔ D.cohom (α 0) = 0 := by
      constructor
      · intro h
        exact (hzero 0).2 (h 0)
      · intro h t
        exact (hzero t).1 (by rw [hscale t, h, smul_zero])
    exact ⟨hderiv, hscale, hham, hham.trans (hzero 0)⟩
  · refine ⟨model, fun lam => ?_⟩
    constructor
    · refine ⟨fun t => Real.exp (lam * t) • (1, 0, 0), model_flow lam (1, 0, 0), ?_, ?_⟩
      · intro t
        exact ⟨Real.exp (lam * t), by simp [model, Prod.smul_mk]⟩
      · intro h
        have hfirst := congrArg Prod.fst h
        change Real.exp (lam * 0) • (1 : ℝ) = 0 at hfirst
        simp at hfirst
    · have hnon (t : ℝ) :
          model.cohom (Real.exp (lam * t) • (0, 1, 0)) ≠ 0 := by
        intro h
        have hfirst := congrArg Prod.fst h
        change Real.exp (lam * t) • (1 : ℝ) = 0 at hfirst
        simp [smul_eq_mul] at hfirst
      refine ⟨fun t => Real.exp (lam * t) • (0, 1, 0), model_flow lam (0, 1, 0), hnon 0, ?_⟩
      intro t ht
      exact hnon t ((model.cohom_eq_zero_iff _ rfl).2 ht)
