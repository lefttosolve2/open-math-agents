import OMAStatements.S_mo_299381
import Mathlib

namespace OMA.P_mo_299381

open Filter Topology
open OMA.S_mo_299381

private lemma hasDerivAt_flow_time {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : ℝ × E → E} (hΦ : ContDiff ℝ 1 Φ) (t : ℝ) (x : E) :
    HasDerivAt (fun s => Φ (s, x)) (fderiv ℝ Φ (t, x) (1, 0)) t := by
  have h1 : HasFDerivAt Φ (fderiv ℝ Φ (t, x)) (t, x) :=
    (hΦ.differentiable one_ne_zero (t, x)).hasFDerivAt
  have h2 : HasDerivAt (fun s : ℝ => (s, x)) (1, (0 : E)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  exact h1.comp_hasDerivAt t h2

private lemma flowVec_eq_fderiv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : ℝ × E → E} (hΦ : ContDiff ℝ 1 Φ) (x : E) :
    flowVec Φ x = fderiv ℝ Φ (0, x) (1, 0) :=
  (hasDerivAt_flow_time hΦ 0 x).deriv

private lemma continuous_flowVec {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : ℝ × E → E} (hΦ : ContDiff ℝ 1 Φ) :
    Continuous (flowVec Φ) := by
  have h : flowVec Φ = fun x => fderiv ℝ Φ (0, x) (1, 0) :=
    funext (flowVec_eq_fderiv hΦ)
  rw [h]
  have hf : Continuous (fderiv ℝ Φ) := hΦ.continuous_fderiv one_ne_zero
  exact (hf.comp (continuous_const.prodMk continuous_id)).clm_apply continuous_const

private lemma hasFDerivAt_flow_space {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : ℝ × E → E} (hΦ : ContDiff ℝ 1 Φ) (t : ℝ) (x : E) :
    HasFDerivAt (fun y => Φ (t, y))
      ((fderiv ℝ Φ (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ E)) x := by
  have h1 : HasFDerivAt Φ (fderiv ℝ Φ (t, x)) (t, x) :=
    (hΦ.differentiable one_ne_zero (t, x)).hasFDerivAt
  have h2 : HasFDerivAt (fun y : E => (t, y)) (ContinuousLinearMap.inr ℝ ℝ E) x := by
    simpa [ContinuousLinearMap.inr] using (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
  exact h1.comp x h2

private lemma flowDeriv_eq_fderiv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : ℝ × E → E} (hΦ : ContDiff ℝ 1 Φ) (t : ℝ) (x : E) :
    flowDeriv Φ t x = (fderiv ℝ Φ (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ E) :=
  (hasFDerivAt_flow_space hΦ t x).fderiv

private lemma continuous_flowDeriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : ℝ × E → E} (hΦ : ContDiff ℝ 1 Φ) (t : ℝ) :
    Continuous (flowDeriv Φ t) := by
  have h : flowDeriv Φ t =
      fun x => (fderiv ℝ Φ (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ E) :=
    funext (flowDeriv_eq_fderiv hΦ t)
  rw [h]
  have hf : Continuous (fun x => fderiv ℝ Φ (t, x)) :=
    (hΦ.continuous_fderiv one_ne_zero).comp (continuous_const.prodMk continuous_id)
  exact hf.clm_comp continuous_const

private lemma flowDeriv_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : ℝ × E → E} (hΦ0 : ∀ x, Φ (0, x) = x) (x : E) :
    flowDeriv Φ 0 x = ContinuousLinearMap.id ℝ E := by
  have hfun : (fun y => Φ (0, y)) = id := funext hΦ0
  simp [flowDeriv, hfun, fderiv_id]

private lemma flowDeriv_add {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : ℝ × E → E} (hΦ : ContDiff ℝ 1 Φ)
    (hΦadd : ∀ s t x, Φ (s + t, x) = Φ (s, Φ (t, x))) (s t : ℝ) (x : E) :
    flowDeriv Φ (s + t) x = (flowDeriv Φ s (Φ (t, x))).comp (flowDeriv Φ t x) := by
  have h1 : HasFDerivAt (fun y => Φ (s, y)) (flowDeriv Φ s (Φ (t, x))) (Φ (t, x)) := by
    rw [flowDeriv_eq_fderiv hΦ]
    exact hasFDerivAt_flow_space hΦ s (Φ (t, x))
  have h2 : HasFDerivAt (fun y => Φ (t, y)) (flowDeriv Φ t x) x := by
    rw [flowDeriv_eq_fderiv hΦ]
    exact hasFDerivAt_flow_space hΦ t x
  have hcomp := h1.comp x h2
  have hfun : (fun y => Φ (s, Φ (t, y))) = fun y => Φ (s + t, y) :=
    funext fun y => (hΦadd s t y).symm
  rw [Function.comp_def, hfun] at hcomp
  exact hcomp.fderiv

private lemma flowDeriv_neg_cancel {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : ℝ × E → E} (hΦ : ContDiff ℝ 1 Φ)
    (hΦ0 : ∀ x, Φ (0, x) = x) (hΦadd : ∀ s t x, Φ (s + t, x) = Φ (s, Φ (t, x)))
    (t : ℝ) (x v : E) :
    flowDeriv Φ (-t) (Φ (t, x)) (flowDeriv Φ t x v) = v := by
  have h := flowDeriv_add hΦ hΦadd (-t) t x
  rw [neg_add_cancel, flowDeriv_zero hΦ0] at h
  have hv := congrArg (fun L : E →L[ℝ] E => L v) h.symm
  simpa using hv

private lemma flowDeriv_flowVec {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : ℝ × E → E} (hΦ : ContDiff ℝ 1 Φ)
    (hΦ0 : ∀ x, Φ (0, x) = x) (hΦadd : ∀ s t x, Φ (s + t, x) = Φ (s, Φ (t, x)))
    (t : ℝ) (x : E) :
    flowDeriv Φ t x (flowVec Φ x) = flowVec Φ (Φ (t, x)) := by
  have h1 : HasFDerivAt (fun y => Φ (t, y)) (flowDeriv Φ t x) (Φ (0, x)) := by
    rw [hΦ0 x, flowDeriv_eq_fderiv hΦ]
    exact hasFDerivAt_flow_space hΦ t x
  have h2 : HasDerivAt (fun s => Φ (s, x)) (flowVec Φ x) 0 := by
    rw [flowVec_eq_fderiv hΦ]
    exact hasDerivAt_flow_time hΦ 0 x
  have hleft : HasDerivAt (fun s => Φ (t, Φ (s, x))) (flowDeriv Φ t x (flowVec Φ x)) 0 := by
    simpa [Function.comp_def] using h1.comp_hasDerivAt 0 h2
  have hright : HasDerivAt (fun s => Φ (s, Φ (t, x))) (flowVec Φ (Φ (t, x))) 0 := by
    rw [flowVec_eq_fderiv hΦ]
    exact hasDerivAt_flow_time hΦ 0 (Φ (t, x))
  have hfun : (fun s => Φ (t, Φ (s, x))) = fun s => Φ (s, Φ (t, x)) := by
    ext s
    rw [← hΦadd t s x, add_comm, hΦadd s t x]
  rw [hfun] at hleft
  exact hleft.unique hright

private lemma isCompl_E0 {E : Type} [AddCommGroup E] [Module ℝ E]
    {E0 Es Eu : Submodule ℝ E}
    (hsum : (E0 ⊔ Es) ⊔ Eu = ⊤) (hdisj0 : Disjoint E0 (Es ⊔ Eu)) :
    IsCompl E0 (Es ⊔ Eu) := by
  refine ⟨hdisj0, codisjoint_iff.mpr ?_⟩
  rw [← sup_assoc, hsum]

private lemma isCompl_Es {E : Type} [AddCommGroup E] [Module ℝ E]
    {E0 Es Eu : Submodule ℝ E}
    (hsum : (E0 ⊔ Es) ⊔ Eu = ⊤) (hdisj0 : Disjoint E0 (Es ⊔ Eu)) (hdisjsu : Disjoint Es Eu) :
    IsCompl Es (E0 ⊔ Eu) := by
  refine ⟨?_, codisjoint_iff.mpr ?_⟩
  · rw [Submodule.disjoint_def]
    intro v hvEs hv0u
    rcases Submodule.mem_sup.mp hv0u with ⟨v0, hv0, vu, hvu, rfl⟩
    have hv0_mem : v0 ∈ Es ⊔ Eu := by
      have : v0 = (v0 + vu) + (-vu) := by abel
      rw [this]
      exact Submodule.add_mem_sup hvEs (Submodule.neg_mem _ hvu)
    have hv0_zero : v0 = 0 := Submodule.disjoint_def.mp hdisj0 v0 hv0 hv0_mem
    subst hv0_zero
    rw [zero_add] at hvEs ⊢
    exact Submodule.disjoint_def.mp hdisjsu vu hvEs hvu
  · calc
      Es ⊔ (E0 ⊔ Eu) = (E0 ⊔ Es) ⊔ Eu := by rw [← sup_assoc, sup_comm Es E0]
      _ = ⊤ := hsum

private lemma isCompl_Eu {E : Type} [AddCommGroup E] [Module ℝ E]
    {E0 Es Eu : Submodule ℝ E}
    (hsum : (E0 ⊔ Es) ⊔ Eu = ⊤) (hdisj0 : Disjoint E0 (Es ⊔ Eu)) (hdisjsu : Disjoint Es Eu) :
    IsCompl Eu (E0 ⊔ Es) := by
  refine ⟨?_, codisjoint_iff.mpr ?_⟩
  · rw [Submodule.disjoint_def]
    intro v hvEu hv0s
    rcases Submodule.mem_sup.mp hv0s with ⟨v0, hv0, vs, hvs, rfl⟩
    have hv0_mem : v0 ∈ Es ⊔ Eu := by
      have : v0 = (-vs) + (v0 + vs) := by abel
      rw [this]
      exact Submodule.add_mem_sup (Submodule.neg_mem _ hvs) hvEu
    have hv0_zero : v0 = 0 := Submodule.disjoint_def.mp hdisj0 v0 hv0 hv0_mem
    subst hv0_zero
    rw [zero_add] at hvEu ⊢
    exact Submodule.disjoint_def.mp hdisjsu vs hvs hvEu
  · rw [sup_comm, hsum]

private lemma unique_decomp {E : Type} [AddCommGroup E] [Module ℝ E]
    {E0 Es Eu : Submodule ℝ E}
    (hdisj0 : Disjoint E0 (Es ⊔ Eu)) (hdisjsu : Disjoint Es Eu)
    {v0 vs vu w0 ws wu : E}
    (hv0 : v0 ∈ E0) (hvs : vs ∈ Es) (hvu : vu ∈ Eu)
    (hw0 : w0 ∈ E0) (hws : ws ∈ Es) (hwu : wu ∈ Eu)
    (heq : v0 + vs + vu = w0 + ws + wu) :
    v0 = w0 ∧ vs = ws ∧ vu = wu := by
  have hd0 : v0 - w0 ∈ E0 := Submodule.sub_mem _ hv0 hw0
  have hdsu : v0 - w0 ∈ Es ⊔ Eu := by
    have : v0 - w0 = (ws - vs) + (wu - vu) := by
      have h1 : (v0 + vs + vu) - (w0 + vs + vu) = (w0 + ws + wu) - (w0 + vs + vu) := by rw [heq]
      abel_nf at h1 ⊢
      exact h1
    rw [this]
    exact Submodule.add_mem_sup (Submodule.sub_mem _ hws hvs) (Submodule.sub_mem _ hwu hvu)
  have h0 : v0 - w0 = 0 := Submodule.disjoint_def.mp hdisj0 _ hd0 hdsu
  have hv0w0 : v0 = w0 := sub_eq_zero.mp h0
  subst hv0w0
  have h2 : vs - ws = wu - vu := by
    have h1 : (v0 + vs + vu) - (v0 + ws + vu) = (v0 + ws + wu) - (v0 + ws + vu) := by rw [heq]
    abel_nf at h1 ⊢
    exact h1
  have hds : vs - ws ∈ Es := Submodule.sub_mem _ hvs hws
  have hdu : vs - ws ∈ Eu := by
    rw [h2]
    exact Submodule.sub_mem _ hwu hvu
  have hs0 : vs - ws = 0 := Submodule.disjoint_def.mp hdisjsu _ hds hdu
  have hvsws : vs = ws := sub_eq_zero.mp hs0
  subst hvsws
  have hvuwu : vu = wu := by
    rw [sub_self] at h2
    exact (sub_eq_zero.mp h2.symm).symm
  exact ⟨rfl, rfl, hvuwu⟩

private lemma exists_decomp {E : Type} [AddCommGroup E] [Module ℝ E]
    {E0 Es Eu : Submodule ℝ E} (hsum : (E0 ⊔ Es) ⊔ Eu = ⊤) (v : E) :
    ∃ v0 vs vu, v0 ∈ E0 ∧ vs ∈ Es ∧ vu ∈ Eu ∧ v0 + vs + vu = v := by
  have hv : v ∈ (E0 ⊔ Es) ⊔ Eu := by rw [hsum]; trivial
  rcases Submodule.mem_sup.mp hv with ⟨v0s, hv0s, vu, hvu, rfl⟩
  rcases Submodule.mem_sup.mp hv0s with ⟨v0, hv0, vs, hvs, rfl⟩
  exact ⟨v0, vs, vu, hv0, hvs, hvu, rfl⟩

private lemma finrank_sum_three {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    {E0 Es Eu : Submodule ℝ E}
    (hsum : (E0 ⊔ Es) ⊔ Eu = ⊤) (hdisj0 : Disjoint E0 (Es ⊔ Eu)) (hdisjsu : Disjoint Es Eu) :
    Module.finrank ℝ E0 + Module.finrank ℝ Es + Module.finrank ℝ Eu = Module.finrank ℝ E := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq E0 (Es ⊔ Eu)
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq Es Eu
  have hinf1 : E0 ⊓ (Es ⊔ Eu) = ⊥ := disjoint_iff.mp hdisj0
  have hinf2 : Es ⊓ Eu = ⊥ := disjoint_iff.mp hdisjsu
  have hsup1 : E0 ⊔ (Es ⊔ Eu) = ⊤ := by rw [← sup_assoc, hsum]
  rw [hsup1, hinf1, finrank_top, finrank_bot, add_zero] at h1
  rw [hinf2, finrank_bot, add_zero] at h2
  omega

private lemma mem_Es_of_decay {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : ℝ × E → E} {Λ : Set E} {Es Eu : E → Submodule ℝ E} {C lam m M : ℝ}
    (hΦ : ContDiff ℝ 1 Φ)
    (hΦ0 : ∀ x, Φ (0, x) = x) (hΦadd : ∀ s t x, Φ (s + t, x) = Φ (s, Φ (t, x)))
    (hΛinv : ∀ t : ℝ, ∀ x ∈ Λ, Φ (t, x) ∈ Λ)
    (hC : 0 < C) (hlam : 0 < lam) (hm : 0 < m) (hM : 0 < M)
    (hX_bounds : ∀ x ∈ Λ, m ≤ ‖flowVec Φ x‖ ∧ ‖flowVec Φ x‖ ≤ M)
    (hsum : ∀ x ∈ Λ, (Submodule.span ℝ {flowVec Φ x} ⊔ Es x) ⊔ Eu x = ⊤)
    (hEu_inv : ∀ (t : ℝ), ∀ x ∈ Λ, ∀ v ∈ Eu x, flowDeriv Φ t x v ∈ Eu (Φ (t, x)))
    (hEs_decay : ∀ x ∈ Λ, ∀ t : ℝ, 0 ≤ t → ∀ v ∈ Es x,
      ‖flowDeriv Φ t x v‖ ≤ C * Real.exp (-lam * t) * ‖v‖)
    (hEu_decay : ∀ x ∈ Λ, ∀ t : ℝ, 0 ≤ t → ∀ v ∈ Eu x,
      ‖flowDeriv Φ (-t) x v‖ ≤ C * Real.exp (-lam * t) * ‖v‖)
    {x : E} (hx : x ∈ Λ) {v : E}
    (hv : ∀ t : ℝ, 0 ≤ t → ‖flowDeriv Φ t x v‖ ≤ C * Real.exp (-lam * t) * ‖v‖) :
    v ∈ Es x := by
  rcases exists_decomp (hsum x hx) v with ⟨v0, vs, vu, hv0, hvs, hvu, rfl⟩
  have hE0_bound : ∀ t : ℝ, (m / M) * ‖v0‖ ≤ ‖flowDeriv Φ t x v0‖ ∧
      ‖flowDeriv Φ t x v0‖ ≤ (M / m) * ‖v0‖ := by
    intro t
    rcases Submodule.mem_span_singleton.mp hv0 with ⟨a, rfl⟩
    have hmap : flowDeriv Φ t x (a • flowVec Φ x) = a • flowVec Φ (Φ (t, x)) := by
      rw [map_smul, flowDeriv_flowVec hΦ hΦ0 hΦadd t x]
    rw [hmap, norm_smul, norm_smul]
    have hbx := hX_bounds x hx
    have hbt := hX_bounds (Φ (t, x)) (hΛinv t x hx)
    constructor
    · rw [div_mul_eq_mul_div, div_le_iff₀ hM]
      calc m * (‖a‖ * ‖flowVec Φ x‖)
          = ‖a‖ * (m * ‖flowVec Φ x‖) := by ring
        _ ≤ ‖a‖ * (‖flowVec Φ (Φ (t, x))‖ * M) := by
            gcongr
            exact hbt.1
            exact hbx.2
        _ = ‖a‖ * ‖flowVec Φ (Φ (t, x))‖ * M := by ring
    · rw [div_mul_eq_mul_div, le_div_iff₀ hm]
      calc ‖a‖ * ‖flowVec Φ (Φ (t, x))‖ * m
          = ‖a‖ * (‖flowVec Φ (Φ (t, x))‖ * m) := by ring
        _ ≤ ‖a‖ * (M * ‖flowVec Φ x‖) := by
            gcongr
            exact hbt.2
            exact hbx.1
        _ = M * (‖a‖ * ‖flowVec Φ x‖) := by ring
  have hvu_zero : vu = 0 := by
    by_contra hne
    have hvu_pos : 0 < ‖vu‖ := norm_pos_iff.mpr hne
    set B : ℝ := C * ‖v0 + vs + vu‖ + (M / m) * ‖v0‖ + C * ‖vs‖
    have hB_nonneg : 0 ≤ B := by positivity
    set t : ℝ := max 0 (Real.log (C * (B + 1) / ‖vu‖) / lam)
    have ht0 : 0 ≤ t := le_max_left _ _
    have h_lower : B + 1 ≤ C⁻¹ * Real.exp (lam * t) * ‖vu‖ := by
      have hlog : Real.log (C * (B + 1) / ‖vu‖) ≤ lam * t := by
        have h1 := (div_le_iff₀ hlam).mp (le_max_right (0 : ℝ) (Real.log (C * (B + 1) / ‖vu‖) / lam))
        linarith
      have hexp : C * (B + 1) / ‖vu‖ ≤ Real.exp (lam * t) := by
        have hpos : 0 < C * (B + 1) / ‖vu‖ := by positivity
        calc C * (B + 1) / ‖vu‖ = Real.exp (Real.log (C * (B + 1) / ‖vu‖)) :=
              (Real.exp_log hpos).symm
          _ ≤ Real.exp (lam * t) := Real.exp_le_exp.mpr hlog
      have hmul := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hexp (inv_nonneg.mpr hC.le)) hvu_pos.le
      have hsimp : C⁻¹ * (C * (B + 1) / ‖vu‖) * ‖vu‖ = B + 1 := by
        field_simp [hC.ne', hvu_pos.ne']
      linarith
    have h_u_growth : C⁻¹ * Real.exp (lam * t) * ‖vu‖ ≤ ‖flowDeriv Φ t x vu‖ := by
      have hback := hEu_decay (Φ (t, x)) (hΛinv t x hx) t ht0 (flowDeriv Φ t x vu)
        (hEu_inv t x hx vu hvu)
      rw [flowDeriv_neg_cancel hΦ hΦ0 hΦadd t x vu] at hback
      have hexp_pos : 0 < Real.exp (lam * t) := Real.exp_pos _
      have h1 : ‖vu‖ * Real.exp (lam * t) ≤ C * ‖flowDeriv Φ t x vu‖ := by
        calc ‖vu‖ * Real.exp (lam * t)
            ≤ C * Real.exp (-lam * t) * ‖flowDeriv Φ t x vu‖ * Real.exp (lam * t) :=
              mul_le_mul_of_nonneg_right hback hexp_pos.le
          _ = C * (Real.exp (-lam * t) * Real.exp (lam * t)) * ‖flowDeriv Φ t x vu‖ := by ring
          _ = C * ‖flowDeriv Φ t x vu‖ := by
              rw [← Real.exp_add, show -lam * t + lam * t = 0 by ring, Real.exp_zero, mul_one]
      calc C⁻¹ * Real.exp (lam * t) * ‖vu‖
          = C⁻¹ * (‖vu‖ * Real.exp (lam * t)) := by ring
        _ ≤ C⁻¹ * (C * ‖flowDeriv Φ t x vu‖) :=
            mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hC.le)
        _ = ‖flowDeriv Φ t x vu‖ := by field_simp [hC.ne']
    have h_upper : ‖flowDeriv Φ t x vu‖ ≤ B := by
      have hsplit : flowDeriv Φ t x vu =
          flowDeriv Φ t x (v0 + vs + vu) - flowDeriv Φ t x v0 - flowDeriv Φ t x vs := by
        simp only [map_add]
        abel
      have hle1 : ‖flowDeriv Φ t x vu‖ ≤
          ‖flowDeriv Φ t x (v0 + vs + vu)‖ + ‖flowDeriv Φ t x v0‖ + ‖flowDeriv Φ t x vs‖ := by
        rw [hsplit]
        calc ‖flowDeriv Φ t x (v0 + vs + vu) - flowDeriv Φ t x v0 - flowDeriv Φ t x vs‖
            ≤ ‖flowDeriv Φ t x (v0 + vs + vu) - flowDeriv Φ t x v0‖ + ‖flowDeriv Φ t x vs‖ :=
              norm_sub_le _ _
          _ ≤ ‖flowDeriv Φ t x (v0 + vs + vu)‖ + ‖flowDeriv Φ t x v0‖ + ‖flowDeriv Φ t x vs‖ := by
              gcongr; exact norm_sub_le _ _
      have hexp1 : Real.exp (-lam * t) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        nlinarith
      have h1 : ‖flowDeriv Φ t x (v0 + vs + vu)‖ ≤ C * ‖v0 + vs + vu‖ :=
        (hv t ht0).trans (by
          calc C * Real.exp (-lam * t) * ‖v0 + vs + vu‖
              ≤ C * 1 * ‖v0 + vs + vu‖ := by gcongr
            _ = C * ‖v0 + vs + vu‖ := by ring)
      have h2 : ‖flowDeriv Φ t x v0‖ ≤ (M / m) * ‖v0‖ := (hE0_bound t).2
      have h3 : ‖flowDeriv Φ t x vs‖ ≤ C * ‖vs‖ :=
        (hEs_decay x hx t ht0 vs hvs).trans (by
          calc C * Real.exp (-lam * t) * ‖vs‖
              ≤ C * 1 * ‖vs‖ := by gcongr
            _ = C * ‖vs‖ := by ring)
      linarith
    linarith
  subst hvu_zero
  rw [add_zero] at hv ⊢
  have hv0_zero : v0 = 0 := by
    by_contra hne
    have hv0_pos : 0 < ‖v0‖ := norm_pos_iff.mpr hne
    set K : ℝ := C * (‖v0 + vs‖ + ‖vs‖)
    have hK_nonneg : 0 ≤ K := by positivity
    set c0 : ℝ := (m / M) * ‖v0‖
    have hc0_pos : 0 < c0 := by positivity
    set t : ℝ := max 0 (Real.log ((K + 1) / c0) / lam)
    have ht0 : 0 ≤ t := le_max_left _ _
    have h_exp : Real.exp (-lam * t) ≤ c0 / (K + 1) := by
      have hlog : Real.log ((K + 1) / c0) ≤ lam * t := by
        have h1 := (div_le_iff₀ hlam).mp (le_max_right (0 : ℝ) (Real.log ((K + 1) / c0) / lam))
        linarith
      have h1 : (K + 1) / c0 ≤ Real.exp (lam * t) := by
        have hpos : 0 < (K + 1) / c0 := by positivity
        calc (K + 1) / c0 = Real.exp (Real.log ((K + 1) / c0)) := (Real.exp_log hpos).symm
          _ ≤ Real.exp (lam * t) := Real.exp_le_exp.mpr hlog
      rw [show -lam * t = -(lam * t) by ring, Real.exp_neg]
      have hinv := inv_anti₀ (by positivity : 0 < (K + 1) / c0) h1
      simpa [inv_div] using hinv
    have h_est : c0 ≤ K * Real.exp (-lam * t) := by
      have hsplit : flowDeriv Φ t x v0 = flowDeriv Φ t x (v0 + vs) - flowDeriv Φ t x vs := by
        simp only [map_add]
        abel
      have h1 : c0 ≤ ‖flowDeriv Φ t x v0‖ := (hE0_bound t).1
      have h2 : ‖flowDeriv Φ t x v0‖ ≤ ‖flowDeriv Φ t x (v0 + vs)‖ + ‖flowDeriv Φ t x vs‖ := by
        rw [hsplit]; exact norm_sub_le _ _
      have h3 := hv t ht0
      have h4 := hEs_decay x hx t ht0 vs hvs
      calc c0 ≤ ‖flowDeriv Φ t x (v0 + vs)‖ + ‖flowDeriv Φ t x vs‖ := h1.trans h2
        _ ≤ C * Real.exp (-lam * t) * ‖v0 + vs‖ + C * Real.exp (-lam * t) * ‖vs‖ := by linarith
        _ = K * Real.exp (-lam * t) := by ring
    have h_lt : K * Real.exp (-lam * t) < c0 := by
      calc K * Real.exp (-lam * t) ≤ K * (c0 / (K + 1)) :=
            mul_le_mul_of_nonneg_left h_exp hK_nonneg
        _ < (K + 1) * (c0 / (K + 1)) := by
            have : 0 < c0 / (K + 1) := by positivity
            nlinarith
        _ = c0 := by field_simp [show K + 1 ≠ 0 by linarith]
    linarith
  subst hv0_zero
  simpa using hvs

private lemma mem_Eu_of_decay {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : ℝ × E → E} {Λ : Set E} {Es Eu : E → Submodule ℝ E} {C lam m M : ℝ}
    (hΦ : ContDiff ℝ 1 Φ)
    (hΦ0 : ∀ x, Φ (0, x) = x) (hΦadd : ∀ s t x, Φ (s + t, x) = Φ (s, Φ (t, x)))
    (hΛinv : ∀ t : ℝ, ∀ x ∈ Λ, Φ (t, x) ∈ Λ)
    (hC : 0 < C) (hlam : 0 < lam) (hm : 0 < m) (hM : 0 < M)
    (hX_bounds : ∀ x ∈ Λ, m ≤ ‖flowVec Φ x‖ ∧ ‖flowVec Φ x‖ ≤ M)
    (hsum : ∀ x ∈ Λ, (Submodule.span ℝ {flowVec Φ x} ⊔ Es x) ⊔ Eu x = ⊤)
    (hEs_inv : ∀ (t : ℝ), ∀ x ∈ Λ, ∀ v ∈ Es x, flowDeriv Φ t x v ∈ Es (Φ (t, x)))
    (hEs_decay : ∀ x ∈ Λ, ∀ t : ℝ, 0 ≤ t → ∀ v ∈ Es x,
      ‖flowDeriv Φ t x v‖ ≤ C * Real.exp (-lam * t) * ‖v‖)
    (hEu_decay : ∀ x ∈ Λ, ∀ t : ℝ, 0 ≤ t → ∀ v ∈ Eu x,
      ‖flowDeriv Φ (-t) x v‖ ≤ C * Real.exp (-lam * t) * ‖v‖)
    {x : E} (hx : x ∈ Λ) {v : E}
    (hv : ∀ t : ℝ, 0 ≤ t → ‖flowDeriv Φ (-t) x v‖ ≤ C * Real.exp (-lam * t) * ‖v‖) :
    v ∈ Eu x := by
  let Ψ : ℝ × E → E := fun p => Φ (-p.1, p.2)
  have hΨ : ContDiff ℝ 1 Ψ := hΦ.comp (contDiff_fst.neg.prodMk contDiff_snd)
  have hΨ0 : ∀ y, Ψ (0, y) = y := fun y => by simp [Ψ, hΦ0]
  have hΨadd : ∀ s t y, Ψ (s + t, y) = Ψ (s, Ψ (t, y)) := fun s t y => by
    simp only [Ψ]
    rw [show -(s + t) = -s + -t by ring, hΦadd]
  have hΨΛ : ∀ t : ℝ, ∀ y ∈ Λ, Ψ (t, y) ∈ Λ := fun t y hy => hΛinv (-t) y hy
  have hΨvec : ∀ y, flowVec Ψ y = -flowVec Φ y := by
    intro y
    have h1 : HasDerivAt (fun s => Φ (s, y)) (flowVec Φ y) (-0) := by
      rw [neg_zero, flowVec_eq_fderiv hΦ]
      exact hasDerivAt_flow_time hΦ 0 y
    have h2 : HasDerivAt (fun s : ℝ => -s) (-1) 0 := (hasDerivAt_id 0).neg
    have hcomp := h1.scomp (0 : ℝ) h2
    have hfun : (fun s => Ψ (s, y)) = (fun s => Φ (s, y)) ∘ (fun s => -s) := rfl
    rw [flowVec, hfun, hcomp.deriv]
    simp
  have hΨspan : ∀ y, Submodule.span ℝ {flowVec Ψ y} = Submodule.span ℝ {flowVec Φ y} := by
    intro y
    rw [hΨvec]
    ext w
    simp only [Submodule.mem_span_singleton]
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨-a, by simp⟩
    · rintro ⟨a, rfl⟩
      exact ⟨-a, by simp⟩
  have hΨderiv : ∀ t y, flowDeriv Ψ t y = flowDeriv Φ (-t) y := fun t y => rfl
  have hΨsum : ∀ y ∈ Λ, (Submodule.span ℝ {flowVec Ψ y} ⊔ Eu y) ⊔ Es y = ⊤ := by
    intro y hy
    rw [hΨspan]
    calc (Submodule.span ℝ {flowVec Φ y} ⊔ Eu y) ⊔ Es y
        = (Submodule.span ℝ {flowVec Φ y} ⊔ Es y) ⊔ Eu y := by
          rw [sup_assoc, sup_comm (Eu y) (Es y), ← sup_assoc]
      _ = ⊤ := hsum y hy
  have hΨbounds : ∀ y ∈ Λ, m ≤ ‖flowVec Ψ y‖ ∧ ‖flowVec Ψ y‖ ≤ M := by
    intro y hy
    rw [hΨvec, norm_neg]
    exact hX_bounds y hy
  have hΨEs_inv : ∀ t : ℝ, ∀ y ∈ Λ, ∀ w ∈ Es y, flowDeriv Ψ t y w ∈ Es (Ψ (t, y)) :=
    fun t y hy w hw => hEs_inv (-t) y hy w hw
  have hΨEu_decay : ∀ y ∈ Λ, ∀ t : ℝ, 0 ≤ t → ∀ w ∈ Eu y,
      ‖flowDeriv Ψ t y w‖ ≤ C * Real.exp (-lam * t) * ‖w‖ :=
    fun y hy t ht w hw => hEu_decay y hy t ht w hw
  have hΨEs_decay : ∀ y ∈ Λ, ∀ t : ℝ, 0 ≤ t → ∀ w ∈ Es y,
      ‖flowDeriv Ψ (-t) y w‖ ≤ C * Real.exp (-lam * t) * ‖w‖ := by
    intro y hy t ht w hw
    simpa [hΨderiv] using hEs_decay y hy t ht w hw
  exact mem_Es_of_decay hΨ hΨ0 hΨadd hΨΛ hC hlam hm hM hΨbounds hΨsum
    hΨEs_inv hΨEu_decay hΨEs_decay hx hv

private lemma opNorm_tendsto_of_pointwise {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {T : ℕ → E →L[ℝ] E} {T₀ : E →L[ℝ] E}
    (hpt : ∀ v : E, Tendsto (fun n => T n v) atTop (𝓝 (T₀ v))) :
    Tendsto T atTop (𝓝 T₀) := by
  let b := Module.finBasis ℝ E
  let e : E →L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) := b.equivFun.toContinuousLinearMap
  have hbound : ∀ n, ‖T n - T₀‖ ≤ ‖e‖ * ∑ i, ‖T n (b i) - T₀ (b i)‖ := by
    intro n
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    have hv : v = ∑ i, b.repr v i • b i := (b.sum_repr v).symm
    have hTv : (T n - T₀) v = ∑ i, b.repr v i • (T n (b i) - T₀ (b i)) := by
      conv_lhs => rw [hv]
      simp only [FunLike.coe_sub, Pi.sub_apply, map_sum, map_smul, smul_sub,
        Finset.sum_sub_distrib]
    calc ‖(T n - T₀) v‖
        = ‖∑ i, b.repr v i • (T n (b i) - T₀ (b i))‖ := by rw [hTv]
      _ ≤ ∑ i, ‖b.repr v i • (T n (b i) - T₀ (b i))‖ := norm_sum_le _ _
      _ = ∑ i, ‖b.repr v i‖ * ‖T n (b i) - T₀ (b i)‖ := by simp [norm_smul]
      _ ≤ ∑ i, (‖e‖ * ‖v‖) * ‖T n (b i) - T₀ (b i)‖ := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hi : ‖b.repr v i‖ ≤ ‖e‖ * ‖v‖ := by
            calc ‖b.repr v i‖ = ‖(e v) i‖ := rfl
              _ ≤ ‖e v‖ := norm_le_pi_norm (e v) i
              _ ≤ ‖e‖ * ‖v‖ := e.le_opNorm v
          exact mul_le_mul_of_nonneg_right hi (norm_nonneg _)
      _ = ‖e‖ * (∑ i, ‖T n (b i) - T₀ (b i)‖) * ‖v‖ := by
          rw [← Finset.mul_sum]
          ring
  have hsum_zero : Tendsto (fun n => ‖e‖ * ∑ i, ‖T n (b i) - T₀ (b i)‖) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n => ∑ i, ‖T n (b i) - T₀ (b i)‖) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ fun i _ =>
        (tendsto_iff_norm_sub_tendsto_zero.mp (hpt (b i)))
    simpa using h0.const_mul ‖e‖
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun n => norm_nonneg _) hbound hsum_zero

private lemma finrank_le_eventually {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {Λ : Set E} {F : E → Submodule ℝ E}
    {π : Λ → E →L[ℝ] E} (hπ_cont : Continuous π)
    (hπ_mem : ∀ (x : Λ) (v : E), π x v ∈ F x.1)
    (hπ_id : ∀ (x : Λ) (v : E), v ∈ F x.1 → π x v = v)
    (x₀ : Λ) :
    ∀ᶠ x in 𝓝 x₀, Module.finrank ℝ (F x₀.1) ≤ Module.finrank ℝ (F x.1) := by
  by_contra hnot
  have hfreq : ∃ᶠ x in 𝓝 x₀, Module.finrank ℝ (F x.1) < Module.finrank ℝ (F x₀.1) := by
    simpa [Filter.not_eventually, not_le] using hnot
  rcases Filter.exists_seq_forall_of_frequently hfreq with ⟨x, hx_tend, hx_lt⟩
  let k := Module.finrank ℝ (F x₀.1)
  let b := Module.finBasis ℝ (F x₀.1)
  have hex_c : ∀ n, ∃ c : Fin k → ℝ, ‖c‖ = 1 ∧ ∑ i, c i • π (x n) (b i).1 = 0 := by
    intro n
    let f : (Fin k → ℝ) →ₗ[ℝ] F (x n).1 :=
      { toFun := fun c => ∑ i, c i • ⟨π (x n) (b i).1, hπ_mem (x n) (b i).1⟩
        map_add' := fun c d => by
          apply Subtype.ext
          simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun r c => by
          apply Subtype.ext
          simp [Finset.smul_sum, smul_smul] }
    have hker : LinearMap.ker f ≠ ⊥ := by
      intro hbot
      have hinj : Function.Injective f := LinearMap.ker_eq_bot.mp hbot
      have hle := LinearMap.finrank_le_finrank_of_injective hinj
      rw [Module.finrank_fin_fun] at hle
      exact absurd hle (not_le.mpr (hx_lt n))
    rcases Submodule.exists_mem_ne_zero_of_ne_bot hker with ⟨c, hc_mem, hc_ne⟩
    have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc_ne
    refine ⟨‖c‖⁻¹ • c, ?_, ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hc_pos.ne']
    · have hfc : f c = 0 := LinearMap.mem_ker.mp hc_mem
      have hval : (∑ i, c i • π (x n) (b i).1) = 0 := by
        have := congrArg Subtype.val hfc
        simpa [f] using this
      calc ∑ i, (‖c‖⁻¹ • c) i • π (x n) (b i).1
          = ‖c‖⁻¹ • ∑ i, c i • π (x n) (b i).1 := by
            simp [Finset.smul_sum, smul_smul]
        _ = 0 := by rw [hval, smul_zero]
  choose c hc_norm hc_sum using hex_c
  have hcomp : IsCompact (Metric.sphere (0 : Fin k → ℝ) 1) := isCompact_sphere 0 1
  have hc_mem : ∀ n, c n ∈ Metric.sphere (0 : Fin k → ℝ) 1 := fun n => by
    simp [hc_norm n]
  rcases hcomp.tendsto_subseq hc_mem with ⟨c₀, hc₀_mem, φ, hφ_mono, hφ_tend⟩
  have hzero : ∑ i, c₀ i • (b i).1 = 0 := by
    have htend_sum : Tendsto (fun n => ∑ i, c (φ n) i • π (x (φ n)) (b i).1) atTop
        (𝓝 (∑ i, c₀ i • π x₀ (b i).1)) := by
      refine tendsto_finsetSum Finset.univ fun i _ => ?_
      have hci : Tendsto (fun n => c (φ n) i) atTop (𝓝 (c₀ i)) :=
        (continuous_apply i).continuousAt.tendsto.comp hφ_tend
      have hπi : Tendsto (fun n => π (x (φ n)) (b i).1) atTop (𝓝 (π x₀ (b i).1)) := by
        have hxφ : Tendsto (x ∘ φ) atTop (𝓝 x₀) := hx_tend.comp hφ_mono.tendsto_atTop
        exact ((hπ_cont.clm_apply continuous_const).continuousAt.tendsto).comp hxφ
      exact hci.smul hπi
    have hconst : (fun n => ∑ i, c (φ n) i • π (x (φ n)) (b i).1) = fun _ => 0 :=
      funext fun n => hc_sum (φ n)
    rw [hconst] at htend_sum
    have heq := tendsto_nhds_unique htend_sum tendsto_const_nhds
    have hπb : ∀ i, π x₀ (b i).1 = (b i).1 := fun i => hπ_id x₀ (b i).1 (b i).2
    simpa [hπb] using heq
  have hzero_sub : ∑ i, c₀ i • b i = 0 := by
    apply Subtype.ext
    simpa using hzero
  have hc₀_zero : c₀ = 0 := by
    ext i
    exact Fintype.linearIndependent_iff.mp b.linearIndependent c₀ hzero_sub i
  rw [Metric.mem_sphere, dist_zero_right, hc₀_zero, norm_zero] at hc₀_mem
  norm_num at hc₀_mem

end OMA.P_mo_299381

theorem OMA.solution : type_of% @OMA.S_mo_299381.main := by
  intro E _ _ _ Φ Λ Es Eu C lam hΦ hΦ0 hΦadd hΛcomp hΛinv hXne hsum hdisj0 hdisjsu
    hEs_inv hEu_inv hC hlam hEs_decay hEu_decay
  open Filter Topology OMA.S_mo_299381 OMA.P_mo_299381 in
  by_cases hΛempty : Λ = ∅
  · subst hΛempty
    have : IsEmpty (∅ : Set E) := Set.isEmpty_coe_sort.mpr rfl
    refine ⟨⟨fun x => isEmptyElim x, fun x => isEmptyElim x, fun x => isEmptyElim x,
      continuous_of_discreteTopology, continuous_of_discreteTopology,
      continuous_of_discreteTopology, fun x => isEmptyElim x⟩,
      by rw [IsLocallyConstant.iff_eventually_eq]; intro x; exact isEmptyElim x,
      by rw [IsLocallyConstant.iff_eventually_eq]; intro x; exact isEmptyElim x⟩
  · have hΛne : Λ.Nonempty := Set.nonempty_iff_ne_empty.mpr hΛempty
    have hXcont : Continuous (flowVec Φ) := continuous_flowVec hΦ
    have hnorm_cont : ContinuousOn (fun x => ‖flowVec Φ x‖) Λ :=
      hXcont.norm.continuousOn
    rcases hΛcomp.exists_isMinOn hΛne hnorm_cont with ⟨xmin, hxmin, hmin⟩
    rcases hΛcomp.exists_isMaxOn hΛne hnorm_cont with ⟨xmax, hxmax, hmax⟩
    set m : ℝ := ‖flowVec Φ xmin‖
    set M : ℝ := ‖flowVec Φ xmax‖
    have hm : 0 < m := norm_pos_iff.mpr (hXne xmin hxmin)
    have hM : 0 < M := norm_pos_iff.mpr (hXne xmax hxmax)
    have hX_bounds : ∀ x ∈ Λ, m ≤ ‖flowVec Φ x‖ ∧ ‖flowVec Φ x‖ ≤ M :=
      fun x hx => ⟨hmin hx, hmax hx⟩
    let E0 : E → Submodule ℝ E := fun x => Submodule.span ℝ {flowVec Φ x}
    let π0 : Λ → E →L[ℝ] E := fun x =>
      ((E0 x.1).subtype.comp
        (Submodule.projectionOnto (E0 x.1) (Es x.1 ⊔ Eu x.1)
          (isCompl_E0 (hsum x.1 x.2) (hdisj0 x.1 x.2)))).toContinuousLinearMap
    let πs : Λ → E →L[ℝ] E := fun x =>
      ((Es x.1).subtype.comp
        (Submodule.projectionOnto (Es x.1) (E0 x.1 ⊔ Eu x.1)
          (isCompl_Es (hsum x.1 x.2) (hdisj0 x.1 x.2) (hdisjsu x.1 x.2)))).toContinuousLinearMap
    let πu : Λ → E →L[ℝ] E := fun x =>
      ((Eu x.1).subtype.comp
        (Submodule.projectionOnto (Eu x.1) (E0 x.1 ⊔ Es x.1)
          (isCompl_Eu (hsum x.1 x.2) (hdisj0 x.1 x.2) (hdisjsu x.1 x.2)))).toContinuousLinearMap
    have hπ0_mem : ∀ (x : Λ) (v : E), π0 x v ∈ E0 x.1 :=
      fun x v => (Submodule.projectionOnto _ _ _ v).2
    have hπs_mem : ∀ (x : Λ) (v : E), πs x v ∈ Es x.1 :=
      fun x v => (Submodule.projectionOnto _ _ _ v).2
    have hπu_mem : ∀ (x : Λ) (v : E), πu x v ∈ Eu x.1 :=
      fun x v => (Submodule.projectionOnto _ _ _ v).2
    have hπ_sum : ∀ (x : Λ) (v : E), π0 x v + πs x v + πu x v = v := by
      intro x v
      rcases exists_decomp (hsum x.1 x.2) v with ⟨v0, vs, vu, hv0, hvs, hvu, rfl⟩
      have h0 : π0 x (v0 + vs + vu) = v0 := by
        have h1 : v0 + vs + vu = v0 + (vs + vu) := by abel
        rw [h1, map_add]
        have hsu : vs + vu ∈ Es x.1 ⊔ Eu x.1 := Submodule.add_mem_sup hvs hvu
        have hl : π0 x v0 = v0 := by
          change ((E0 x.1).projectionOnto (Es x.1 ⊔ Eu x.1) _ (⟨v0, hv0⟩ : E0 x.1) : E) = v0
          rw [Submodule.projectionOnto_apply_left]
        have hr : π0 x (vs + vu) = 0 := by
          change ((E0 x.1).projectionOnto (Es x.1 ⊔ Eu x.1) _
            (⟨vs + vu, hsu⟩ : ↥(Es x.1 ⊔ Eu x.1)) : E) = 0
          rw [Submodule.projectionOnto_apply_right]
          rfl
        rw [hl, hr, add_zero]
      have hs : πs x (v0 + vs + vu) = vs := by
        have h1 : v0 + vs + vu = vs + (v0 + vu) := by abel
        rw [h1, map_add]
        have h0u : v0 + vu ∈ E0 x.1 ⊔ Eu x.1 := Submodule.add_mem_sup hv0 hvu
        have hl : πs x vs = vs := by
          change ((Es x.1).projectionOnto (E0 x.1 ⊔ Eu x.1) _ (⟨vs, hvs⟩ : Es x.1) : E) = vs
          rw [Submodule.projectionOnto_apply_left]
        have hr : πs x (v0 + vu) = 0 := by
          change ((Es x.1).projectionOnto (E0 x.1 ⊔ Eu x.1) _
            (⟨v0 + vu, h0u⟩ : ↥(E0 x.1 ⊔ Eu x.1)) : E) = 0
          rw [Submodule.projectionOnto_apply_right]
          rfl
        rw [hl, hr, add_zero]
      have hu : πu x (v0 + vs + vu) = vu := by
        have h1 : v0 + vs + vu = vu + (v0 + vs) := by abel
        rw [h1, map_add]
        have h0s : v0 + vs ∈ E0 x.1 ⊔ Es x.1 := Submodule.add_mem_sup hv0 hvs
        have hl : πu x vu = vu := by
          change ((Eu x.1).projectionOnto (E0 x.1 ⊔ Es x.1) _ (⟨vu, hvu⟩ : Eu x.1) : E) = vu
          rw [Submodule.projectionOnto_apply_left]
        have hr : πu x (v0 + vs) = 0 := by
          change ((Eu x.1).projectionOnto (E0 x.1 ⊔ Es x.1) _
            (⟨v0 + vs, h0s⟩ : ↥(E0 x.1 ⊔ Es x.1)) : E) = 0
          rw [Submodule.projectionOnto_apply_right]
          rfl
        rw [hl, hr, add_zero]
      rw [h0, hs, hu]
    have hπ0_id : ∀ (x : Λ) (v : E), v ∈ E0 x.1 → π0 x v = v := by
      intro x v hv
      have := unique_decomp (hdisj0 x.1 x.2) (hdisjsu x.1 x.2)
        (hπ0_mem x v) (hπs_mem x v) (hπu_mem x v) hv (Submodule.zero_mem _) (Submodule.zero_mem _)
        (by rw [hπ_sum, add_zero, add_zero])
      exact this.1
    have hπs_id : ∀ (x : Λ) (v : E), v ∈ Es x.1 → πs x v = v := by
      intro x v hv
      have := unique_decomp (hdisj0 x.1 x.2) (hdisjsu x.1 x.2)
        (hπ0_mem x v) (hπs_mem x v) (hπu_mem x v) (Submodule.zero_mem _) hv (Submodule.zero_mem _)
        (by rw [hπ_sum, zero_add, add_zero])
      exact this.2.1
    have hπu_id : ∀ (x : Λ) (v : E), v ∈ Eu x.1 → πu x v = v := by
      intro x v hv
      have := unique_decomp (hdisj0 x.1 x.2) (hdisjsu x.1 x.2)
        (hπ0_mem x v) (hπs_mem x v) (hπu_mem x v) (Submodule.zero_mem _) (Submodule.zero_mem _) hv
        (by rw [hπ_sum, zero_add, zero_add])
      exact this.2.2
    have hclosed_E0 : ∀ (x : ℕ → Λ) (x₀ : Λ) (v : ℕ → E) (v₀ : E),
        Tendsto x atTop (𝓝 x₀) → Tendsto v atTop (𝓝 v₀) →
        (∀ n, v n ∈ E0 (x n).1) → v₀ ∈ E0 x₀.1 := by
      intro x x₀ v v₀ hx hv hv_mem
      have ha : ∀ n, ∃ a : ℝ, a • flowVec Φ (x n).1 = v n := fun n =>
        Submodule.mem_span_singleton.mp (hv_mem n)
      choose a ha_eq using ha
      have hv_bdd : ∃ R : ℝ, ∀ n, ‖v n‖ ≤ R := by
        rcases Metric.tendsto_atTop.mp hv.norm 1 zero_lt_one with ⟨N, hN⟩
        refine ⟨max (‖v₀‖ + 1) (Finset.sup' (Finset.range (N + 1)) ⟨0, by simp⟩ (fun n => ‖v n‖)),
          fun n => ?_⟩
        by_cases hn : N ≤ n
        · have hdist := hN n hn
          rw [Real.dist_eq] at hdist
          have : ‖v n‖ ≤ ‖v₀‖ + 1 := by linarith [(abs_lt.mp hdist).2]
          exact this.trans (le_max_left _ _)
        · have hmem : n ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
          exact (Finset.le_sup' (fun k => ‖v k‖) hmem).trans (le_max_right _ _)
      rcases hv_bdd with ⟨R, hR⟩
      have ha_bdd : ∀ n, a n ∈ Set.Icc (-(R / m)) (R / m) := by
        intro n
        have hnorm : |a n| * ‖flowVec Φ (x n).1‖ = ‖v n‖ := by
          rw [← ha_eq n, norm_smul, Real.norm_eq_abs]
        have hle : |a n| * m ≤ R := by
          calc |a n| * m ≤ |a n| * ‖flowVec Φ (x n).1‖ :=
                mul_le_mul_of_nonneg_left (hX_bounds (x n).1 (x n).2).1 (abs_nonneg _)
            _ = ‖v n‖ := hnorm
            _ ≤ R := hR n
        have habs : |a n| ≤ R / m := (le_div_iff₀ hm).mpr hle
        exact abs_le.mp habs
      rcases isCompact_Icc.tendsto_subseq ha_bdd with ⟨a₀, _, φ, hφ_mono, hφ_tend⟩
      have hxφ : Tendsto (fun n => flowVec Φ (x (φ n)).1) atTop (𝓝 (flowVec Φ x₀.1)) :=
        (hXcont.comp continuous_subtype_val).continuousAt.tendsto.comp
          (hx.comp hφ_mono.tendsto_atTop)
      have hvφ : Tendsto (fun n => a (φ n) • flowVec Φ (x (φ n)).1) atTop (𝓝 v₀) :=
        (hv.comp hφ_mono.tendsto_atTop).congr fun n => (ha_eq (φ n)).symm
      have heq : a₀ • flowVec Φ x₀.1 = v₀ :=
        tendsto_nhds_unique (hφ_tend.smul hxφ) hvφ
      exact Submodule.mem_span_singleton.mpr ⟨a₀, heq⟩
    have hclosed_Es : ∀ (x : ℕ → Λ) (x₀ : Λ) (v : ℕ → E) (v₀ : E),
        Tendsto x atTop (𝓝 x₀) → Tendsto v atTop (𝓝 v₀) →
        (∀ n, v n ∈ Es (x n).1) → v₀ ∈ Es x₀.1 := by
      intro x x₀ v v₀ hx hv hv_mem
      refine mem_Es_of_decay hΦ hΦ0 hΦadd hΛinv hC hlam hm hM hX_bounds hsum hEu_inv
        hEs_decay hEu_decay x₀.2 fun t ht => ?_
      have hDcont : Continuous (flowDeriv Φ t) := continuous_flowDeriv hΦ t
      have hlhs : Tendsto (fun n => ‖flowDeriv Φ t (x n).1 (v n)‖) atTop
          (𝓝 ‖flowDeriv Φ t x₀.1 v₀‖) := by
        have h1 : Tendsto (fun n => flowDeriv Φ t (x n).1) atTop (𝓝 (flowDeriv Φ t x₀.1)) :=
          (hDcont.comp continuous_subtype_val).continuousAt.tendsto.comp hx
        have heval : Continuous (fun p : (E →L[ℝ] E) × E => p.1 p.2) :=
          continuous_fst.clm_apply continuous_snd
        exact (heval.continuousAt.tendsto.comp (h1.prodMk_nhds hv)).norm
      have hrhs : Tendsto (fun n => C * Real.exp (-lam * t) * ‖v n‖) atTop
          (𝓝 (C * Real.exp (-lam * t) * ‖v₀‖)) :=
        hv.norm.const_mul (C * Real.exp (-lam * t))
      exact le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall fun n =>
        hEs_decay (x n).1 (x n).2 t ht (v n) (hv_mem n))
    have hclosed_Eu : ∀ (x : ℕ → Λ) (x₀ : Λ) (v : ℕ → E) (v₀ : E),
        Tendsto x atTop (𝓝 x₀) → Tendsto v atTop (𝓝 v₀) →
        (∀ n, v n ∈ Eu (x n).1) → v₀ ∈ Eu x₀.1 := by
      intro x x₀ v v₀ hx hv hv_mem
      refine mem_Eu_of_decay hΦ hΦ0 hΦadd hΛinv hC hlam hm hM hX_bounds hsum hEs_inv
        hEs_decay hEu_decay x₀.2 fun t ht => ?_
      have hDcont : Continuous (flowDeriv Φ (-t)) := continuous_flowDeriv hΦ (-t)
      have hlhs : Tendsto (fun n => ‖flowDeriv Φ (-t) (x n).1 (v n)‖) atTop
          (𝓝 ‖flowDeriv Φ (-t) x₀.1 v₀‖) := by
        have h1 : Tendsto (fun n => flowDeriv Φ (-t) (x n).1) atTop (𝓝 (flowDeriv Φ (-t) x₀.1)) :=
          (hDcont.comp continuous_subtype_val).continuousAt.tendsto.comp hx
        have heval : Continuous (fun p : (E →L[ℝ] E) × E => p.1 p.2) :=
          continuous_fst.clm_apply continuous_snd
        exact (heval.continuousAt.tendsto.comp (h1.prodMk_nhds hv)).norm
      have hrhs : Tendsto (fun n => C * Real.exp (-lam * t) * ‖v n‖) atTop
          (𝓝 (C * Real.exp (-lam * t) * ‖v₀‖)) :=
        hv.norm.const_mul (C * Real.exp (-lam * t))
      exact le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall fun n =>
        hEu_decay (x n).1 (x n).2 t ht (v n) (hv_mem n))
    have hpt_seq : ∀ (x : ℕ → Λ) (x₀ : Λ) (v : E), Tendsto x atTop (𝓝 x₀) →
        Tendsto (fun n => (π0 (x n) v, πs (x n) v, πu (x n) v)) atTop
          (𝓝 (π0 x₀ v, πs x₀ v, πu x₀ v)) := by
      intro x x₀ v hx
      let a : ℕ → E × E × E := fun n => (π0 (x n) v, πs (x n) v, πu (x n) v)
      let a₀ : E × E × E := (π0 x₀ v, πs x₀ v, πu x₀ v)
      have ha_bdd : ∃ R : ℝ, ∀ n, ‖a n‖ ≤ R := by
        by_contra hunbdd
        push Not at hunbdd
        have hsub : ∀ k : ℕ, ∃ n : ℕ, k ≤ n ∧ (k : ℝ) + 1 < ‖a n‖ := by
          intro k
          by_contra hnone
          push Not at hnone
          have hfin : ∃ R0 : ℝ, ∀ n < k, ‖a n‖ ≤ R0 := by
            by_cases hk0 : k = 0
            · exact ⟨0, fun n hn => by omega⟩
            · refine ⟨Finset.sup' (Finset.range k) ⟨0, Finset.mem_range.mpr (by omega)⟩
                (fun n => ‖a n‖), fun n hn => ?_⟩
              exact Finset.le_sup' (fun n => ‖a n‖) (Finset.mem_range.mpr hn)
          rcases hfin with ⟨R0, hR0⟩
          rcases hunbdd (max R0 ((k : ℝ) + 1)) with ⟨n, hn⟩
          by_cases hnk : k ≤ n
          · linarith [hnone n hnk, le_max_right R0 ((k : ℝ) + 1)]
          · linarith [hR0 n (by omega), le_max_left R0 ((k : ℝ) + 1)]
        have hbuild : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k : ℕ, (k : ℝ) + 1 < ‖a (φ k)‖ := by
          let rec_fn : ℕ → ℕ := Nat.rec
            (Classical.choose (hsub 0))
            (fun k prev => Classical.choose (hsub (max (k + 1) (prev + 1))))
          have hstep : ∀ k : ℕ, k ≤ rec_fn k ∧ (k : ℝ) + 1 < ‖a (rec_fn k)‖ := by
            intro k
            cases k with
            | zero =>
              simpa [rec_fn] using Classical.choose_spec (hsub 0)
            | succ k =>
              have hs := Classical.choose_spec (hsub (max (k + 1) (rec_fn k + 1)))
              refine ⟨(le_max_left _ _).trans hs.1, ?_⟩
              have hle : ((k + 1 : ℕ) : ℝ) + 1 ≤ ((max (k + 1) (rec_fn k + 1) : ℕ) : ℝ) + 1 := by
                exact_mod_cast Nat.add_le_add_right (le_max_left _ _) 1
              simpa [rec_fn] using hle.trans_lt hs.2
          have hmono : StrictMono rec_fn := strictMono_nat_of_lt_succ fun k => by
            have hs := Classical.choose_spec (hsub (max (k + 1) (rec_fn k + 1)))
            have : rec_fn k + 1 ≤ rec_fn (k + 1) := (le_max_right _ _).trans hs.1
            omega
          exact ⟨rec_fn, hmono, fun k => (hstep k).2⟩
        rcases hbuild with ⟨φ, hφ_mono, hφ_gt⟩
        let u : ℕ → E × E × E := fun k => (‖a (φ k)‖)⁻¹ • a (φ k)
        have hu_mem : ∀ k, u k ∈ Metric.sphere (0 : E × E × E) 1 := by
          intro k
          have hpos : 0 < ‖a (φ k)‖ := by linarith [hφ_gt k, (Nat.cast_nonneg (α := ℝ) k)]
          simp [u, norm_smul, inv_mul_cancel₀ hpos.ne']
        rcases (isCompact_sphere (0 : E × E × E) 1).tendsto_subseq hu_mem with
          ⟨w, hw_mem, ψ, hψ_mono, hψ_tend⟩
        have hcomp_mono : StrictMono (φ ∘ ψ) := hφ_mono.comp hψ_mono
        have hxψ : Tendsto (x ∘ (φ ∘ ψ)) atTop (𝓝 x₀) := hx.comp hcomp_mono.tendsto_atTop
        have hw0 : w.1 ∈ E0 x₀.1 := hclosed_E0 _ _ (fun k => (u (ψ k)).1) w.1 hxψ
          (continuous_fst.continuousAt.tendsto.comp hψ_tend)
          (fun k => Submodule.smul_mem _ _ (hπ0_mem _ _))
        have hws : w.2.1 ∈ Es x₀.1 := hclosed_Es _ _ (fun k => (u (ψ k)).2.1) w.2.1 hxψ
          ((continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hψ_tend)
          (fun k => Submodule.smul_mem _ _ (hπs_mem _ _))
        have hwu : w.2.2 ∈ Eu x₀.1 := hclosed_Eu _ _ (fun k => (u (ψ k)).2.2) w.2.2 hxψ
          ((continuous_snd.comp continuous_snd).continuousAt.tendsto.comp hψ_tend)
          (fun k => Submodule.smul_mem _ _ (hπu_mem _ _))
        have hw_sum : w.1 + w.2.1 + w.2.2 = 0 := by
          have ht1 : Tendsto (fun k => (u (ψ k)).1 + (u (ψ k)).2.1 + (u (ψ k)).2.2) atTop
              (𝓝 (w.1 + w.2.1 + w.2.2)) :=
            ((continuous_fst.add (continuous_fst.comp continuous_snd)).add
              (continuous_snd.comp continuous_snd)).continuousAt.tendsto.comp hψ_tend
          have ht2 : Tendsto (fun k => (‖a (φ (ψ k))‖)⁻¹ • v) atTop (𝓝 0) := by
            have hinv0 : Tendsto (fun k => (‖a (φ (ψ k))‖)⁻¹) atTop (𝓝 0) := by
              refine squeeze_zero (fun k => inv_nonneg.mpr (norm_nonneg _)) (fun k => ?_)
                (tendsto_one_div_add_atTop_nhds_zero_nat)
              have hk : (k : ℝ) + 1 < ‖a (φ (ψ k))‖ := by
                have hψk : (k : ℝ) ≤ (ψ k : ℝ) := by exact_mod_cast hψ_mono.id_le k
                linarith [hφ_gt (ψ k)]
              rw [one_div]
              exact inv_anti₀ (by positivity) hk.le
            simpa using hinv0.smul (tendsto_const_nhds (x := v))
          have hfun : (fun k => (u (ψ k)).1 + (u (ψ k)).2.1 + (u (ψ k)).2.2) =
              fun k => (‖a (φ (ψ k))‖)⁻¹ • v := by
            ext k
            simp only [u, a, Prod.smul_fst, Prod.smul_snd]
            rw [← smul_add, ← smul_add, hπ_sum]
          rw [hfun] at ht1
          exact tendsto_nhds_unique ht1 ht2
        have hzero := unique_decomp (hdisj0 x₀.1 x₀.2) (hdisjsu x₀.1 x₀.2)
          hw0 hws hwu (Submodule.zero_mem _) (Submodule.zero_mem _) (Submodule.zero_mem _)
          (by simpa using hw_sum)
        have hw_zero : w = 0 := by
          rcases w with ⟨w1, w2, w3⟩
          simp only at hzero
          simp [hzero.1, hzero.2.1, hzero.2.2]
        rw [Metric.mem_sphere, dist_zero_right, hw_zero, norm_zero] at hw_mem
        norm_num at hw_mem
      rcases ha_bdd with ⟨R, hR⟩
      by_contra hnot
      rw [Metric.tendsto_atTop] at hnot
      push Not at hnot
      rcases hnot with ⟨ε, hε, hfreq⟩
      have hsub : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, ε ≤ dist (a (φ k)) a₀ := by
        let rec_fn : ℕ → ℕ := Nat.rec
          (Classical.choose (hfreq 0))
          (fun _ prev => Classical.choose (hfreq (prev + 1)))
        have hmono : StrictMono rec_fn := strictMono_nat_of_lt_succ fun k => by
          have hs := Classical.choose_spec (hfreq (rec_fn k + 1))
          exact Nat.lt_of_succ_le hs.1
        have hdist : ∀ k, ε ≤ dist (a (rec_fn k)) a₀ := by
          intro k
          cases k with
          | zero => exact (Classical.choose_spec (hfreq 0)).2
          | succ k => exact (Classical.choose_spec (hfreq (rec_fn k + 1))).2
        exact ⟨rec_fn, hmono, hdist⟩
      rcases hsub with ⟨φ, hφ_mono, hφ_dist⟩
      have ha_mem : ∀ k, a (φ k) ∈ Metric.closedBall (0 : E × E × E) R := fun k => by
        simp [Metric.mem_closedBall, hR (φ k)]
      rcases (isCompact_closedBall (0 : E × E × E) R).tendsto_subseq ha_mem with
        ⟨w, _, ψ, hψ_mono, hψ_tend⟩
      have hcomp_mono : StrictMono (φ ∘ ψ) := hφ_mono.comp hψ_mono
      have hxψ : Tendsto (x ∘ (φ ∘ ψ)) atTop (𝓝 x₀) := hx.comp hcomp_mono.tendsto_atTop
      have hw0 : w.1 ∈ E0 x₀.1 := hclosed_E0 _ _ (fun k => (a (φ (ψ k))).1) w.1 hxψ
        (continuous_fst.continuousAt.tendsto.comp hψ_tend) (fun k => hπ0_mem _ _)
      have hws : w.2.1 ∈ Es x₀.1 := hclosed_Es _ _ (fun k => (a (φ (ψ k))).2.1) w.2.1 hxψ
        ((continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hψ_tend) (fun k => hπs_mem _ _)
      have hwu : w.2.2 ∈ Eu x₀.1 := hclosed_Eu _ _ (fun k => (a (φ (ψ k))).2.2) w.2.2 hxψ
        ((continuous_snd.comp continuous_snd).continuousAt.tendsto.comp hψ_tend) (fun k => hπu_mem _ _)
      have hw_sum : w.1 + w.2.1 + w.2.2 = v := by
        have ht1 : Tendsto (fun k => (a (φ (ψ k))).1 + (a (φ (ψ k))).2.1 + (a (φ (ψ k))).2.2) atTop
            (𝓝 (w.1 + w.2.1 + w.2.2)) :=
          ((continuous_fst.add (continuous_fst.comp continuous_snd)).add
            (continuous_snd.comp continuous_snd)).continuousAt.tendsto.comp hψ_tend
        have hfun : (fun k => (a (φ (ψ k))).1 + (a (φ (ψ k))).2.1 + (a (φ (ψ k))).2.2) =
            fun _ => v := funext fun k => hπ_sum (x (φ (ψ k))) v
        rw [hfun] at ht1
        exact tendsto_nhds_unique ht1 tendsto_const_nhds
      have hwa : w = a₀ := by
        have huniq := unique_decomp (hdisj0 x₀.1 x₀.2) (hdisjsu x₀.1 x₀.2)
          hw0 hws hwu (hπ0_mem x₀ v) (hπs_mem x₀ v) (hπu_mem x₀ v)
          (by rw [hw_sum, hπ_sum])
        rcases w with ⟨w1, w2, w3⟩
        simp only [a₀] at huniq ⊢
        simp [huniq.1, huniq.2.1, huniq.2.2]
      rw [hwa] at hψ_tend
      have hdist_tend : Tendsto (fun k => dist (a (φ (ψ k))) a₀) atTop (𝓝 0) :=
        tendsto_iff_dist_tendsto_zero.mp hψ_tend
      have hge : ε ≤ 0 := ge_of_tendsto' hdist_tend fun k => hφ_dist (ψ k)
      linarith
    have hπ0_cont : Continuous π0 := continuous_iff_seqContinuous.mpr fun x x₀ hx =>
      opNorm_tendsto_of_pointwise fun v =>
        continuous_fst.continuousAt.tendsto.comp (hpt_seq x x₀ v hx)
    have hπs_cont : Continuous πs := continuous_iff_seqContinuous.mpr fun x x₀ hx =>
      opNorm_tendsto_of_pointwise fun v =>
        (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp (hpt_seq x x₀ v hx)
    have hπu_cont : Continuous πu := continuous_iff_seqContinuous.mpr fun x x₀ hx =>
      opNorm_tendsto_of_pointwise fun v =>
        (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp (hpt_seq x x₀ v hx)
    have hfin_eq : ∀ x₀ : Λ, ∀ᶠ x in 𝓝 x₀,
        Module.finrank ℝ (Es x.1) = Module.finrank ℝ (Es x₀.1) ∧
        Module.finrank ℝ (Eu x.1) = Module.finrank ℝ (Eu x₀.1) := by
      intro x₀
      have h0 := finrank_le_eventually hπ0_cont hπ0_mem hπ0_id x₀
      have hs := finrank_le_eventually hπs_cont hπs_mem hπs_id x₀
      have hu := finrank_le_eventually hπu_cont hπu_mem hπu_id x₀
      filter_upwards [h0, hs, hu] with x h0x hsx hux
      dsimp only [E0] at h0x
      have htot_x := finrank_sum_three (hsum x.1 x.2) (hdisj0 x.1 x.2) (hdisjsu x.1 x.2)
      have htot_0 := finrank_sum_three (hsum x₀.1 x₀.2) (hdisj0 x₀.1 x₀.2) (hdisjsu x₀.1 x₀.2)
      omega
    refine ⟨⟨π0, πs, πu, hπ0_cont, hπs_cont, hπu_cont,
      fun x v => ⟨hπ0_mem x v, hπs_mem x v, hπu_mem x v, hπ_sum x v⟩⟩, ?_, ?_⟩
    · rw [IsLocallyConstant.iff_eventually_eq]
      intro x₀
      exact (hfin_eq x₀).mono fun x hx => hx.1
    · rw [IsLocallyConstant.iff_eventually_eq]
      intro x₀
      exact (hfin_eq x₀).mono fun x hx => hx.2
