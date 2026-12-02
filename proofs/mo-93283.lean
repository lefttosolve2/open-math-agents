import OMAStatements.S_mo_93283
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
namespace OMA.S_mo_93283

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

theorem increments_law (hB : IsPreBrownianReal B P) :
    HasLaw (increments B) incrementsLaw P := by
  let := hB.isGaussianProcess.isProbabilityMeasure
  have h₁ := hB.hasLaw_eval 1
  have h₂ := hB.shift 1 |>.hasLaw_eval 1
  have h₂' : HasLaw (fun ω => B 2 ω-B 1 ω) γ P := by convert h₂ using 1 <;> norm_num
  have hi : IndepFun (B 1) (fun ω => B 2 ω-B 1 ω) P := by
    have H := (hB.indepFun_shift 1).symm.comp
      (measurable_pi_apply (⟨1,by simp⟩ : Iic (1:ℝ≥0))) (measurable_pi_apply (1:ℝ≥0))
    convert H using 1 <;> norm_num [Function.comp_def]
  exact ⟨h₁.aemeasurable.prodMk h₂'.aemeasurable,by
    unfold increments
    rw [hi.map_prod_eq_prod_map_map h₁.aemeasurable h₂'.aemeasurable,h₁.map_eq,h₂'.map_eq]⟩

theorem measurable_model {a : ℝ → ℝ} (ha : Measurable a) (s : ℝ) :
    Measurable (model a s) := by unfold model; fun_prop

theorem simple_law (hB : IsPreBrownianReal B P) {a : ℝ → ℝ} (ha : Measurable a) (s : ℝ) :
    HasLaw (model a s ∘ increments B) (incrementsLaw.map (model a s)) P :=
  (MeasurePreserving.hasLaw ⟨measurable_model ha s,rfl⟩).comp (increments_law hB)

theorem gate_measurable : Measurable gate := by
  change Measurable (fun x : ℝ => if x ∈ Ioi 0 then (1:ℝ) else 0)
  exact Measurable.ite measurableSet_Ioi measurable_const measurable_const

theorem separate :
    (incrementsLaw.map (model gate 1)) event = γ (Iio 0) ∧
    (incrementsLaw.map (model gate (-1))) event = 0 ∧ 0 < γ (Iio 0) := by
  have hm : MeasurableSet event := measurableSet_Iio.prod (measurableSet_singleton 1)
  have h1 : model gate 1 ⁻¹' event = Iio 0 ×ˢ (univ:Set ℝ) := by
    ext ⟨x,y⟩; by_cases h : 0<x <;> simp [event,model,gate,h] <;> linarith
  have h2 : model gate (-1) ⁻¹' event = ∅ := by
    ext ⟨x,y⟩; by_cases h : 0<x <;> simp [event,model,gate,h] <;> linarith
  rw [Measure.map_apply (measurable_model gate_measurable _) hm,
      Measure.map_apply (measurable_model gate_measurable _) hm,h1,h2,measure_empty,Measure.prod_prod]
  simp only [measure_univ,mul_one,true_and]
  by_contra! H
  have hz := (gaussianReal_absolutelyContinuous' 0 (by norm_num : (1:ℝ≥0) ≠ 0)) (nonpos_iff_eq_zero.mp H)
  exact (isOpen_Iio.measure_pos volume (nonempty_Iio : (Iio (0:ℝ)).Nonempty)).ne' hz

theorem gaussian_half : γ.real (Iio 0) = 1/2 := by
  have hg : γ.map (fun x : ℝ => -x) = γ := by simp [gaussianReal_map_neg]
  have hs : γ (Ioi 0) = γ (Iio 0) := by
    calc
      _ = (γ.map (fun x : ℝ => -x)) (Iio 0) := by
        rw [Measure.map_apply (by fun_prop) measurableSet_Iio]
        congr 1; ext x; simp
      _ = _ := by rw [hg]
  have hzero : γ ({0}:Set ℝ)=0 := gaussianReal_absolutelyContinuous 0 (by norm_num) (measure_singleton 0)
  have hi : γ.real (Iio 0) = γ.real (Iic 0) := measureReal_congr (Iio_ae_eq_Iic' hzero)
  have ho : γ.real (Ioi 0)=γ.real (Iio 0) := congrArg ENNReal.toReal hs
  have hh := measureReal_add_measureReal_compl (μ:=γ) (measurableSet_Iic (a:=(0:ℝ)))
  rw [compl_Iic,probReal_univ,ho,←hi] at hh; linarith

theorem distinct (hB : IsBrownianReal B P) :
    IsBrownianReal (-B) P ∧
    (∀ ω, (model gate 1 (increments B ω)).2 = (model gate (-1) (increments B ω)).2) ∧
    P.map (model gate 1 ∘ increments B) ≠ P.map (model gate (-1) ∘ increments B) := by
  refine ⟨hB.neg,fun _ => by simp [model],?_⟩
  rw [(simple_law hB.toIsPreBrownianReal gate_measurable 1).map_eq,
      (simple_law hB.toIsPreBrownianReal gate_measurable (-1)).map_eq]
  intro he
  have H := congrArg (fun μ : Measure (ℝ×ℝ) => μ event) he
  change (incrementsLaw.map (model gate 1)) event = (incrementsLaw.map (model gate (-1))) event at H
  rw [separate.1,separate.2.1] at H
  exact separate.2.2.ne' H

end OMA.S_mo_93283

open OMA.S_mo_93283 in
theorem OMA.solution : type_of% @OMA.S_mo_93283.main := by
  exact ⟨fun _ _ _ _ hB _ ha s => simple_law hB ha s,
    fun _ _ _ _ hB => distinct hB,separate.1,separate.2.1,gaussian_half⟩
