import OMAStatements.S_mo_341709
import Mathlib

/-!
The Koopman automorphisms are given by the action of the domain-multiplication group `Gᵈᵐᵃ`
on `Lp ℂ ⊤ μ`: `α g f = DomMulAct.mk g⁻¹ • f`. Being measure preserving, the action supplies the
instances `MeasurableConstSMul` and `SMulInvariantMeasure` used by Mathlib. The cylinder property
follows by composing the almost-everywhere equality with `x ↦ g⁻¹ • x` and the coordinate rule.
-/

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_341709.main := by
  intro G X _ _ _ μ _ pres m q a coord
  have i1 : MeasurableConstSMul G X := ⟨fun g => (pres g).measurable⟩
  have i2 : SMulInvariantMeasure G X μ :=
    ⟨fun g s hs => (pres g).measure_preimage hs.nullMeasurableSet⟩
  obtain ⟨α, hα⟩ : ∃ α : G → (Lp ℂ ⊤ μ ≃ₗᵢ[ℂ] Lp ℂ ⊤ μ),
      ∀ g f, α g f = DomMulAct.mk g⁻¹ • f :=
    ⟨fun g => LinearIsometryEquiv.mk
      (DistribMulAction.toLinearEquiv ℂ (Lp ℂ ⊤ μ) (DomMulAct.mk g⁻¹))
      (fun f => DomMulAct.norm_smul_Lp _ f), fun _ _ => rfl⟩
  have h1 : ∀ g f, (α g f : X → ℂ) =ᵐ[μ] fun x => f (g⁻¹ • x) := by
    intro g f
    rw [hα]
    exact DomMulAct.smul_Lp_ae_eq _ f
  refine ⟨α, h1, ?_, ?_, ?_⟩
  · intro f
    rw [hα, inv_one]
    exact one_smul _ f
  · intro g h f
    rw [hα, hα, hα, mul_inv_rev]
    exact mul_smul (DomMulAct.mk g⁻¹) (DomMulAct.mk h⁻¹) f
  · intro g n b f hf
    refine (h1 g f).trans (((pres g⁻¹).quasiMeasurePreserving.ae_eq_comp hf).trans
      (Filter.EventuallyEq.of_eq (funext fun x => ?_)))
    have hx : q n x = q n (g⁻¹ • x) + a g n := by
      rw [← coord g n (g⁻¹ • x), smul_inv_smul]
    simp only [Function.comp_apply, hx, add_left_inj]
