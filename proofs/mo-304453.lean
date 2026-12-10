import OMAStatements.S_mo_304453
import Mathlib

open MeasureTheory in
open scoped ENNReal in
theorem OMA.bd_iff_304453 {Y : Type*} [MeasurableSpace Y] (ν ρ : Measure Y) [SigmaFinite ν]
    [SigmaFinite ρ] (hac : ν ≪ ρ) :
    OMA.S_mo_304453.BoundedDerivative ν ρ ↔ OMA.S_mo_304453.Dominated ν ρ := by
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨C, ?_⟩
    rw [← Measure.withDensity_rnDeriv_eq ν ρ hac, ← withDensity_const]
    exact withDensity_mono hC
  · rintro ⟨C, hC⟩
    refine ⟨C, ?_⟩
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite₀ (ν.measurable_rnDeriv ρ).aemeasurable
      fun s _ _ => ?_
    rw [setLIntegral_const]
    refine (Measure.setLIntegral_rnDeriv_le s).trans ?_
    have := hC s
    rw [Measure.smul_apply, smul_eq_mul] at this
    exact this

open MeasureTheory in
open scoped ENNReal in
theorem OMA.dom_trans_304453 {Y : Type*} [MeasurableSpace Y] (a b c : Measure Y)
    (h1 : OMA.S_mo_304453.Dominated a b) (h2 : OMA.S_mo_304453.Dominated b c) :
    OMA.S_mo_304453.Dominated a c := by
  obtain ⟨C, hC⟩ := h1
  obtain ⟨D, hD⟩ := h2
  refine ⟨C * D, fun s => ?_⟩
  have e1 := hC s
  have e2 := hD s
  rw [Measure.smul_apply, smul_eq_mul] at e1 e2 ⊢
  calc a s ≤ C * b s := e1
    _ ≤ C * (D * c s) := by gcongr
    _ = ((C * D : NNReal) : ℝ≥0∞) * c s := by rw [ENNReal.coe_mul, mul_assoc]

open MeasureTheory in
open scoped ENNReal in
theorem OMA.dom_map_304453 {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (f : X → Y)
    (hf : Measurable f) (μ μ' : Measure X) (h : OMA.S_mo_304453.Dominated μ μ') :
    OMA.S_mo_304453.Dominated (μ.map f) (μ'.map f) := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C, ?_⟩
  rw [← Measure.map_smul]
  exact Measure.map_mono hC hf

theorem OMA.solution : type_of% @OMA.S_mo_304453.main := by
  intro X Y _ _ f hf μ μ' ν ν' _ _ _ _ hac hac' hμ hμ' hν hν'
  have k1 := OMA.bd_iff_304453 ν (μ.map f) hac
  have k2 := OMA.bd_iff_304453 ν' (μ'.map f) hac'
  refine ⟨k1, ?_⟩
  rw [k1, k2]
  constructor
  · intro h
    exact OMA.dom_trans_304453 _ _ _ hν' (OMA.dom_trans_304453 _ _ _ h
      (OMA.dom_map_304453 f hf μ μ' hμ))
  · intro h
    exact OMA.dom_trans_304453 _ _ _ hν (OMA.dom_trans_304453 _ _ _ h
      (OMA.dom_map_304453 f hf μ' μ hμ'))
