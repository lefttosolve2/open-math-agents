import OMAStatements.S_mo_298375
import Mathlib

namespace OMA.W205

open MeasureTheory ProbabilityTheory

instance pathBorel205 (E : Type) [TopologicalSpace E] :
    @BorelSpace C(Set.Icc (0 : ℝ) 1, E) _ (OMA.S_mo_298375.pathMeasurableSpace E) := ⟨rfl⟩

noncomputable def zc (θ : UnitAddCircle) : ℂ := (AddCircle.toCircle θ : ℂ)

lemma zc_cont : Continuous zc :=
  continuous_subtype_val.comp (AddCircle.continuous_toCircle)

noncomputable def Xf (θ : UnitAddCircle) : C(Set.Icc (0 : ℝ) 1, Fin 2 → ℝ) :=
  ⟨fun t => ![(1 - (t:ℝ)) * (zc θ).re + (t:ℝ) * (-(zc θ).im),
      (1 - (t:ℝ)) * (zc θ).im + (t:ℝ) * (zc θ).re], by fun_prop⟩

noncomputable def Yf (θ : UnitAddCircle) : C(Set.Icc (0 : ℝ) 1, Fin 2 → ℝ) :=
  ⟨fun t => ![(1 - (t:ℝ)) * (zc θ).re - (t:ℝ) * (zc θ).im,
      -((1 - (t:ℝ)) * (zc θ).im + (t:ℝ) * (zc θ).re)], by fun_prop⟩

lemma Xf_cont : Continuous Xf := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  have h1 := Complex.continuous_re.comp (zc_cont.comp (continuous_fst (X := UnitAddCircle) (Y := Set.Icc (0:ℝ) 1)))
  have h2 := Complex.continuous_im.comp (zc_cont.comp (continuous_fst (X := UnitAddCircle) (Y := Set.Icc (0:ℝ) 1)))
  have h3 : Continuous fun p : UnitAddCircle × Set.Icc (0:ℝ) 1 => (p.2 : ℝ) :=
    continuous_subtype_val.comp continuous_snd
  simp only [Function.comp_def] at h1 h2
  refine continuous_pi (fun i => ?_)
  fin_cases i <;> simp [Function.uncurry, Xf] <;> fun_prop

lemma Yf_cont : Continuous Yf := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  have h1 := Complex.continuous_re.comp (zc_cont.comp (continuous_fst (X := UnitAddCircle) (Y := Set.Icc (0:ℝ) 1)))
  have h2 := Complex.continuous_im.comp (zc_cont.comp (continuous_fst (X := UnitAddCircle) (Y := Set.Icc (0:ℝ) 1)))
  have h3 : Continuous fun p : UnitAddCircle × Set.Icc (0:ℝ) 1 => (p.2 : ℝ) :=
    continuous_subtype_val.comp continuous_snd
  simp only [Function.comp_def] at h1 h2
  refine continuous_pi (fun i => ?_)
  fin_cases i <;> simp [Function.uncurry, Yf] <;> fun_prop

lemma proj_cont (l : Fin 2 → ℝ) : Continuous (OMA.S_mo_298375.proj l) := by
  have : OMA.S_mo_298375.proj l = fun x =>
      (⟨fun v : Fin 2 → ℝ => ∑ i, l i * v i, by fun_prop⟩ : C(Fin 2 → ℝ, ℝ)).comp x := by
    funext x; ext t; rfl
  rw [this]
  exact ContinuousMap.continuous_postcomp _

lemma toCircle_surj (w : Circle) : ∃ β : UnitAddCircle, AddCircle.toCircle β = w := by
  obtain ⟨a, rfl⟩ := Circle.exp_surjective w
  refine ⟨((a / (2 * Real.pi) : ℝ) : UnitAddCircle), ?_⟩
  rw [AddCircle.toCircle_apply_mk]
  congr 1
  field_simp

lemma exists_u (a b : ℝ) : ∃ u : Circle, (u:ℂ).re * a + (u:ℂ).im * b = a ∧
    (u:ℂ).im * a - (u:ℂ).re * b = b := by
  by_cases hL : (⟨a, b⟩ : ℂ) = 0
  · have ha : a = 0 := congrArg Complex.re hL
    have hb : b = 0 := congrArg Complex.im hL
    exact ⟨1, by simp [ha, hb], by simp [ha, hb]⟩
  · have hc : (starRingEnd ℂ) (⟨a, b⟩ : ℂ) ≠ 0 := by simpa using hL
    refine ⟨Circle.ofConjDivSelf _ hc, ?_⟩
    have key : (Circle.ofConjDivSelf _ hc : ℂ) * (starRingEnd ℂ) (⟨a, b⟩ : ℂ) = ⟨a, b⟩ := by
      rw [Circle.ofConjDivSelf_coe, Complex.conj_conj]; field_simp
    have k1 := congrArg Complex.re key
    have k2 := congrArg Complex.im key
    simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im] at k1 k2
    constructor <;> linarith

lemma shift (l : Fin 2 → ℝ) : ∃ β : UnitAddCircle,
    (fun θ => OMA.S_mo_298375.proj l (Yf θ)) = fun θ => OMA.S_mo_298375.proj l (Xf (β + θ)) := by
  obtain ⟨u, h1, h2⟩ := exists_u (l 0) (l 1)
  obtain ⟨β, hβ⟩ := toCircle_surj u
  refine ⟨β, ?_⟩
  funext θ
  ext t
  have hz : zc (β + θ) = (u:ℂ) * zc θ := by
    simp [zc, AddCircle.toCircle_add, hβ]
  simp only [OMA.S_mo_298375.proj, Xf, Yf, ContinuousMap.coe_mk, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, hz, Complex.mul_re, Complex.mul_im]
  linear_combination -(1 - (t:ℝ)) * ((zc θ).re * h1 - (zc θ).im * h2)
    + (t:ℝ) * ((zc θ).re * h2 + (zc θ).im * h1)

end OMA.W205

open MeasureTheory ProbabilityTheory OMA.W205 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_298375.main) := by
  intro h
  have : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩
  have hX : Measurable Xf := Xf_cont.measurable
  have hY : Measurable Yf := Yf_cont.measurable
  have hid := h 2 le_rfl UnitAddCircle UnitAddCircle volume volume inferInstance inferInstance
    Xf Yf hX hY (fun l => by
      obtain ⟨β, hβ⟩ := shift l
      have hf : Measurable fun θ => OMA.S_mo_298375.proj l (Xf θ) :=
        ((proj_cont l).comp Xf_cont).measurable
      have hg : Measurable fun θ => OMA.S_mo_298375.proj l (Yf θ) :=
        ((proj_cont l).comp Yf_cont).measurable
      have hτ : MeasurePreserving (fun θ : UnitAddCircle => β + θ) volume volume :=
        measurePreserving_add_left volume β
      refine ⟨hf.aemeasurable, hg.aemeasurable, ?_⟩
      rw [hβ]
      have : (fun θ => OMA.S_mo_298375.proj l (Xf (β + θ))) =
          (fun θ => OMA.S_mo_298375.proj l (Xf θ)) ∘ (fun θ : UnitAddCircle => β + θ) := rfl
      rw [this, ← Measure.map_map hf hτ.measurable, hτ.map_eq])
  let t0 : Set.Icc (0:ℝ) 1 := ⟨0, by norm_num, by norm_num⟩
  let t1 : Set.Icc (0:ℝ) 1 := ⟨1, by norm_num, by norm_num⟩
  let D : C(Set.Icc (0 : ℝ) 1, Fin 2 → ℝ) → ℝ := fun w => w t0 0 * w t1 1 - w t0 1 * w t1 0
  have hD : Continuous D := by
    have e0 := (continuous_apply (A := fun _ : Fin 2 => ℝ) (0 : Fin 2)).comp (continuous_eval_const (F := C(Set.Icc (0 : ℝ) 1, Fin 2 → ℝ)) t0)
    have e1 := (continuous_apply (A := fun _ : Fin 2 => ℝ) (1 : Fin 2)).comp (continuous_eval_const (F := C(Set.Icc (0 : ℝ) 1, Fin 2 → ℝ)) t0)
    have e2 := (continuous_apply (A := fun _ : Fin 2 => ℝ) (0 : Fin 2)).comp (continuous_eval_const (F := C(Set.Icc (0 : ℝ) 1, Fin 2 → ℝ)) t1)
    have e3 := (continuous_apply (A := fun _ : Fin 2 => ℝ) (1 : Fin 2)).comp (continuous_eval_const (F := C(Set.Icc (0 : ℝ) 1, Fin 2 → ℝ)) t1)
    exact (e0.mul e3).sub (e1.mul e2)
  have hS : MeasurableSet {w | D w = 1} := (isClosed_eq hD continuous_const).measurableSet
  have hm := hid.measure_mem_eq hS
  have pX : Xf ⁻¹' {w | D w = 1} = Set.univ := by
    ext θ
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_univ, iff_true, D, Xf, t0, t1,
      ContinuousMap.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one]
    have := Complex.normSq_apply (zc θ)
    have hn : Complex.normSq (zc θ) = 1 := Circle.normSq_coe _
    norm_num
    nlinarith
  have pY : Yf ⁻¹' {w | D w = 1} = ∅ := by
    ext θ
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, D, Yf,
      t0, t1, ContinuousMap.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one]
    have := Complex.normSq_apply (zc θ)
    have hn : Complex.normSq (zc θ) = 1 := Circle.normSq_coe _
    norm_num
    nlinarith
  rw [pX, pY] at hm
  simp at hm
