import OMAStatements.S_mo_340025
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace RN340025

lemma countably_generated (A X : Type) [MeasurableSpace A] [MeasurableSpace X]
    [MeasurableSpace.CountablyGenerated X] (ν μ : Kernel A X)
    [IsMarkovKernel ν] [IsMarkovKernel μ] (hac : ∀ a, ν a ≪ μ a) : OMA.S_mo_340025.JointDensity ν μ := by
  refine ⟨fun p => (ν.rnDeriv μ p.1 p.2).toReal, (ν.measurable_rnDeriv μ).ennreal_toReal,
    fun p => ENNReal.toReal_nonneg, ?_⟩
  intro a s hs
  have he : (fun x => ENNReal.ofReal ((ν.rnDeriv μ a x).toReal)) =ᵐ[μ a] ν.rnDeriv μ a := by
    filter_upwards [ν.rnDeriv_lt_top μ (a := a)] with x hx
    exact ENNReal.ofReal_toReal hx.ne
  rw [setLIntegral_congr_fun_ae hs (he.mono (fun x hx _ => hx))]
  exact Kernel.setLIntegral_rnDeriv (hac a) hs

def cc (E : Type) : MeasurableSpace E where
  MeasurableSet' s := s.Countable ∨ sᶜ.Countable
  measurableSet_empty := Or.inl countable_empty
  measurableSet_compl s hs := by
    rcases hs with h | h
    · exact Or.inr (by simpa using h)
    · exact Or.inl h
  measurableSet_iUnion f hf := by
    by_cases hh : ∀ n, (f n).Countable
    · exact Or.inl (countable_iUnion hh)
    · push_neg at hh
      obtain ⟨n,hn⟩ := hh
      have hc : (f n)ᶜ.Countable := (hf n).resolve_left hn
      apply Or.inr
      exact hc.mono (compl_subset_compl.mpr (subset_iUnion f n))
structure X where
  val : ℝ
instance : MeasurableSpace X := cc X
def emb (a : ℝ) : X := ⟨a⟩
lemma emb_inj : Function.Injective emb := by intro a b h; exact congrArg X.val h
lemma emb_meas : Measurable emb := by
  intro s hs
  rcases hs with h | h
  · exact (h.preimage emb_inj).measurableSet
  · have hh := (h.preimage emb_inj).measurableSet
    simpa only [preimage_compl,compl_compl] using hh.compl
instance : MeasurableSingletonClass X := ⟨fun x => Or.inl (countable_singleton x)⟩
noncomputable def base : Measure ℝ := gaussianReal 0 1
instance : IsProbabilityMeasure base := by unfold base; infer_instance
instance : NullSingletonClass base := by
  exact nullSingletonClass_gaussianReal (by norm_num)
noncomputable def m : Measure X := base.map emb
instance : IsProbabilityMeasure m := Measure.isProbabilityMeasure_map emb_meas.aemeasurable
lemma m_countable {s : Set X} (hs : s.Countable) : m s = 0 := by
  rw [m,Measure.map_apply emb_meas (show MeasurableSet s from Or.inl hs)]
  exact (hs.preimage emb_inj).measure_zero base
lemma m_cocountable {s : Set X} (hs : sᶜ.Countable) : m s = 1 := by
  have hc : m sᶜ = 0 := m_countable hs
  rw [← compl_compl s,measure_compl (show MeasurableSet sᶜ from Or.inl hs) (by finiteness),hc]
  simp
instance : NullSingletonClass m := ⟨fun x => m_countable (countable_singleton x)⟩
noncomputable def ν : Kernel ℝ X := Kernel.deterministic emb emb_meas
noncomputable def μ : Kernel ℝ X where
  toFun a := (1/2 : ENNReal) • (Measure.dirac (emb a)+m)
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    have hv : Measurable (fun a : ℝ => Measure.dirac (emb a) s) := by
      convert! (Kernel.deterministic emb emb_meas).measurable_coe hs using 1
    have hh := (measurable_const (a := (1/2 : ENNReal))).mul
      (hv.add (measurable_const (a := m s)))
    convert! hh using 1
instance : IsMarkovKernel ν := by unfold ν; infer_instance
lemma μ_apply (a : ℝ) : μ a = (1/2 : ENNReal) • (Measure.dirac (emb a)+m) := rfl
instance : IsMarkovKernel μ where
  isProbabilityMeasure a := ⟨by
    rw [μ_apply,Measure.smul_apply,Measure.add_apply]
    simp only [Measure.dirac_apply_of_mem (mem_univ _),measure_univ,smul_eq_mul]
    norm_num only [one_div,one_add_one_eq_two]
    exact ENNReal.inv_mul_cancel (by norm_num) (by simp)⟩
lemma ac (a : ℝ) : ν a ≪ μ a := by
  intro s hs
  have hh : (1/2 : ENNReal) * (Measure.dirac (emb a) s+m s) = 0 := by
    simpa only [μ_apply,Measure.smul_apply,Measure.add_apply,smul_eq_mul] using hs
  have hz : Measure.dirac (emb a) s + m s = 0 := (mul_eq_zero.mp hh).resolve_left (by norm_num)
  exact (add_eq_zero.mp hz).1
lemma diagonal_law : base.map (fun a => (a,emb a)) = base.prod m := by
  apply Measure.ext_prod
  intro s t hs ht
  have hd : Measurable (fun a : ℝ => (a,emb a)) := measurable_id.prodMk emb_meas
  rw [Measure.map_apply hd (hs.prod ht),Measure.prod_prod]
  change base (s ∩ emb ⁻¹' t) = base s * m t
  rcases ht with h | h
  · have hz : base (emb ⁻¹' t) = 0 := (h.preimage emb_inj).measure_zero base
    rw [m_countable h,mul_zero]
    exact measure_mono_null inter_subset_right hz
  · have hz : base (emb ⁻¹' tᶜ) = 0 := (h.preimage emb_inj).measure_zero base
    have ha : ∀ᵐ a ∂base, a ∈ emb ⁻¹' t := by
      rw [ae_iff]
      exact hz
    rw [m_cocountable h,mul_one]
    apply measure_congr
    filter_upwards [ha] with a ha
    change (a ∈ s ∧ emb a ∈ t) = (a ∈ s)
    simp only [show emb a ∈ t from ha,and_true]

lemma no_joint_density : ¬ OMA.S_mo_340025.JointDensity ν μ := by
  classical
  rintro ⟨f,hf,hn,hden⟩
  have hsingle (a : ℝ) : ENNReal.ofReal (f (a,emb a)) * (1/2 : ENNReal) = 1 := by
    have hh := hden a {emb a} (measurableSet_singleton _)
    simpa [lintegral_singleton,μ_apply,Measure.smul_apply,Measure.add_apply,
      smul_eq_mul,ν,Kernel.deterministic_apply,mul_comm] using hh
  have hdiag (a : ℝ) : ENNReal.ofReal (f (a,emb a)) = 2 := by
    have hh := congrArg ENNReal.toReal (hsingle a)
    simp only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (hn _),
      ENNReal.toReal_div,ENNReal.toReal_one,ENNReal.toReal_ofNat] at hh
    have hv : f (a,emb a) = 2 := by linarith
    rw [hv]
    norm_num
  have hzero (a : ℝ) : (∫⁻ x, ENNReal.ofReal (f (a,x)) ∂m) = 0 := by
    have hr : m.restrict {emb a}ᶜ = m := by
      apply Measure.restrict_eq_self_of_ae_mem
      rw [ae_iff]
      simpa using (measure_singleton (emb a) : m {emb a} = 0)
    have hh := hden a {emb a}ᶜ (measurableSet_singleton _).compl
    have hz : (1/2 : ENNReal) * (∫⁻ x, ENNReal.ofReal (f (a,x)) ∂m) = 0 := by
      simpa [μ_apply,Measure.restrict_smul,lintegral_smul_measure,
        Measure.restrict_add,lintegral_add_measure,setLIntegral_dirac,
        hr,smul_eq_mul,ν,Kernel.deterministic_apply] using hh
    exact (mul_eq_zero.mp hz).resolve_left (by norm_num)
  have hF : Measurable (fun p => ENNReal.ofReal (f p)) := hf.ennreal_ofReal
  have hprod : (∫⁻ p, ENNReal.ofReal (f p) ∂base.prod m) = 0 := by
    rw [lintegral_prod _ hF.aemeasurable]
    simp only [hzero,lintegral_zero]
  have hmap : (∫⁻ p, ENNReal.ofReal (f p) ∂base.prod m) = 2 := by
    have hd : Measurable (fun a : ℝ => (a,emb a)) := measurable_id.prodMk emb_meas
    rw [← diagonal_law,lintegral_map hF hd]
    simp only [hdiag,lintegral_const,measure_univ,mul_one]
  have : (0 : ENNReal) = 2 := hprod.symm.trans hmap
  norm_num at this
theorem whole :
    (∀ (A X : Type) [MeasurableSpace A] [MeasurableSpace X]
      [MeasurableSpace.CountablyGenerated X] (ν μ : Kernel A X)
      [IsMarkovKernel ν] [IsMarkovKernel μ],
      (∀ a, ν a ≪ μ a) → OMA.S_mo_340025.JointDensity ν μ) ∧
    ∃ (A X : Type) (mA : MeasurableSpace A) (mX : MeasurableSpace X),
      letI := mA
      letI := mX
      ∃ ν μ : Kernel A X, IsMarkovKernel ν ∧ IsMarkovKernel μ ∧
        (∀ a, ν a ≪ μ a) ∧ ¬ OMA.S_mo_340025.JointDensity ν μ := by
  refine ⟨countably_generated,ℝ,X,inferInstance,inferInstance,ν,μ,
    inferInstance,inferInstance,ac,no_joint_density⟩
end RN340025

theorem OMA.solution : type_of% @OMA.S_mo_340025.main := by
  exact RN340025.whole
