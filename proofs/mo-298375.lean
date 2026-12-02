import OMAStatements.S_mo_298375
import Mathlib

namespace OMA.Aux_mo_298375
open MeasureTheory ProbabilityTheory OMA.S_mo_298375

abbrev Pl := Fin 2 → ℝ

def D : Set Pl := {z | 1/4 < z 0 ^ 2 + z 1 ^ 2 ∧ z 0 ^ 2 + z 1 ^ 2 < 1}

lemma isOpen_D : IsOpen D := by
  have h1 : IsOpen {z : Pl | 1/4 < z 0 ^ 2 + z 1 ^ 2} :=
    isOpen_lt continuous_const (by fun_prop)
  have h2 : IsOpen {z : Pl | z 0 ^ 2 + z 1 ^ 2 < 1} :=
    isOpen_lt (by fun_prop) continuous_const
  exact h1.inter h2

lemma measurableSet_D : MeasurableSet D := isOpen_D.measurableSet

lemma volume_D_ne_zero : volume D ≠ 0 :=
  (isOpen_D.measure_pos volume ⟨![3/4, 0], by norm_num [D]⟩).ne'

lemma volume_D_ne_top : volume D ≠ ⊤ := by
  have h : D ⊆ Metric.closedBall (0 : Pl) 1 := by
    intro z hz
    obtain ⟨h1, h2⟩ := hz
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Real.norm_eq_abs, abs_le]
    fin_cases i <;> simp <;> constructor <;> nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]
  exact ((Metric.isBounded_closedBall.subset h).measure_lt_top).ne

noncomputable def P : Measure Pl := (volume D)⁻¹ • volume.restrict D

lemma P_D : P D = 1 := by
  simp [P, Measure.restrict_apply measurableSet_D, ENNReal.inv_mul_cancel volume_D_ne_zero volume_D_ne_top]

lemma P_univ : P Set.univ = 1 := by
  simp [P, ENNReal.inv_mul_cancel volume_D_ne_zero volume_D_ne_top]

lemma P_prob : IsProbabilityMeasure P := ⟨P_univ⟩

noncomputable def M (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(a^2 - b^2)/(a^2+b^2), 2*a*b/(a^2+b^2); 2*a*b/(a^2+b^2), (b^2 - a^2)/(a^2+b^2)]

noncomputable def σ (a b : ℝ) : Pl → Pl := Matrix.toLin' (M a b)

lemma σ0 (a b : ℝ) (z : Pl) : σ a b z 0 = (a^2 - b^2)/(a^2+b^2) * z 0 + 2*a*b/(a^2+b^2) * z 1 := by
  simp [σ, M, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

lemma σ1 (a b : ℝ) (z : Pl) : σ a b z 1 = 2*a*b/(a^2+b^2) * z 0 + (b^2 - a^2)/(a^2+b^2) * z 1 := by
  simp [σ, M, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

lemma det_M {a b : ℝ} (h : a^2 + b^2 ≠ 0) : (M a b).det = -1 := by
  rw [M, Matrix.det_fin_two_of]
  field_simp
  ring

lemma σ_cont (a b : ℝ) : Continuous (σ a b) := by
  unfold σ
  exact LinearMap.continuous_of_finiteDimensional _

lemma map_σ_volume {a b : ℝ} (h : a^2 + b^2 ≠ 0) : Measure.map (σ a b) volume = volume := by
  have h1 : (M a b).det ≠ 0 := by rw [det_M h]; norm_num
  have := Real.map_matrix_volume_pi_eq_smul_volume_pi h1
  rw [det_M h] at this
  simpa [σ] using this

lemma σ_norm {a b : ℝ} (h : a^2 + b^2 ≠ 0) (z : Pl) :
    σ a b z 0 ^ 2 + σ a b z 1 ^ 2 = z 0 ^ 2 + z 1 ^ 2 := by
  rw [σ0, σ1]
  field_simp
  ring

lemma σ_preimage_D {a b : ℝ} (h : a^2 + b^2 ≠ 0) : σ a b ⁻¹' D = D := by
  ext z
  simp only [Set.mem_preimage, D, Set.mem_ofPred_eq, σ_norm h]

lemma map_σ_P {a b : ℝ} (h : a^2 + b^2 ≠ 0) : Measure.map (σ a b) P = P := by
  have hm := (σ_cont a b).measurable
  have : Measure.map (σ a b) (volume.restrict D) = volume.restrict D := by
    have := Measure.restrict_map (μ := (volume : Measure Pl)) hm measurableSet_D
    rw [map_σ_volume h, σ_preimage_D h] at this
    exact this.symm
  rw [P, Measure.map_smul, this]


noncomputable def Xp (z : Pl) : C(Set.Icc (0:ℝ) 1, Pl) :=
  ⟨fun t => ![Real.cos t * z 0 - Real.sin t * z 1, Real.sin t * z 0 + Real.cos t * z 1],
    continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop⟩

noncomputable def Yp (z : Pl) : C(Set.Icc (0:ℝ) 1, Pl) :=
  ⟨fun t => ![Real.cos t * z 0 + Real.sin t * z 1, -(Real.sin t) * z 0 + Real.cos t * z 1],
    continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop⟩

lemma Xp_apply (z : Pl) (t : Set.Icc (0:ℝ) 1) :
    Xp z t = ![Real.cos t * z 0 - Real.sin t * z 1, Real.sin t * z 0 + Real.cos t * z 1] := rfl

lemma Yp_apply (z : Pl) (t : Set.Icc (0:ℝ) 1) :
    Yp z t = ![Real.cos t * z 0 + Real.sin t * z 1, -(Real.sin t) * z 0 + Real.cos t * z 1] := rfl

lemma Xp_cont : Continuous Xp := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp [Function.uncurry, Xp] <;> fun_prop

lemma Yp_cont : Continuous Yp := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp [Function.uncurry, Yp] <;> fun_prop

lemma proj_Xp (a b : ℝ) (z : Pl) (t : Set.Icc (0:ℝ) 1) :
    proj ![a, b] (Xp z) t = a * (Real.cos t * z 0 - Real.sin t * z 1) + b * (Real.sin t * z 0 + Real.cos t * z 1) := by
  simp [proj, Xp_apply, Fin.sum_univ_two]

lemma proj_Yp (a b : ℝ) (z : Pl) (t : Set.Icc (0:ℝ) 1) :
    proj ![a, b] (Yp z) t = a * (Real.cos t * z 0 + Real.sin t * z 1) + b * (-(Real.sin t) * z 0 + Real.cos t * z 1) := by
  simp [proj, Yp_apply, Fin.sum_univ_two]

lemma proj_eq {a b : ℝ} (h : a^2 + b^2 ≠ 0) (z : Pl) :
    proj ![a, b] (Yp z) = proj ![a, b] (Xp (σ a b z)) := by
  ext t
  rw [proj_Xp, proj_Yp, σ0, σ1]
  field_simp
  ring


lemma cont_projX (a b : ℝ) : Continuous (fun z => proj ![a, b] (Xp z)) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  have : (Function.uncurry fun z t => proj ![a, b] (Xp z) t) =
      fun p : Pl × Set.Icc (0:ℝ) 1 => a * (Real.cos p.2 * p.1 0 - Real.sin p.2 * p.1 1)
        + b * (Real.sin p.2 * p.1 0 + Real.cos p.2 * p.1 1) := by
    funext p; exact proj_Xp a b p.1 p.2
  rw [this]; fun_prop

lemma cont_projY (a b : ℝ) : Continuous (fun z => proj ![a, b] (Yp z)) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  have : (Function.uncurry fun z t => proj ![a, b] (Yp z) t) =
      fun p : Pl × Set.Icc (0:ℝ) 1 => a * (Real.cos p.2 * p.1 0 + Real.sin p.2 * p.1 1)
        + b * (-(Real.sin p.2) * p.1 0 + Real.cos p.2 * p.1 1) := by
    funext p; exact proj_Yp a b p.1 p.2
  rw [this]; fun_prop

lemma ident_proj (a b : ℝ) :
    IdentDistrib (fun z => proj ![a, b] (Xp z)) (fun z => proj ![a, b] (Yp z)) P P := by
  haveI : BorelSpace C(Set.Icc (0:ℝ) 1, ℝ) := ⟨rfl⟩
  have hc := cont_projX a b
  have hc' := cont_projY a b
  by_cases h : a^2 + b^2 = 0
  · have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    subst ha hb
    have : (fun z => proj ![(0:ℝ), 0] (Yp z)) = fun z => proj ![(0:ℝ), 0] (Xp z) := by
      funext z; ext t; rw [proj_Xp, proj_Yp]; ring
    rw [this]
    exact IdentDistrib.refl hc.measurable.aemeasurable
  · refine ⟨hc.measurable.aemeasurable, hc'.measurable.aemeasurable, ?_⟩
    have : (fun z => proj ![a, b] (Yp z)) = (fun z => proj ![a, b] (Xp z)) ∘ σ a b :=
      funext (proj_eq h)
    rw [this, ← Measure.map_map hc.measurable (σ_cont a b).measurable, map_σ_P h]

noncomputable def Φ (γ : C(Set.Icc (0:ℝ) 1, Pl)) : ℝ :=
  γ ⟨0, by simp⟩ 0 * γ ⟨1, by simp⟩ 1 - γ ⟨0, by simp⟩ 1 * γ ⟨1, by simp⟩ 0

lemma Φ_cont : Continuous Φ := by
  unfold Φ; fun_prop

lemma Φ_X (z : Pl) : Φ (Xp z) = Real.sin 1 * (z 0 ^ 2 + z 1 ^ 2) := by
  simp [Φ, Xp_apply]; ring

lemma Φ_Y (z : Pl) : Φ (Yp z) = -(Real.sin 1) * (z 0 ^ 2 + z 1 ^ 2) := by
  simp [Φ, Yp_apply]; ring

end OMA.Aux_mo_298375

open OMA.Aux_mo_298375 MeasureTheory ProbabilityTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_298375.main) := by
  intro h
  haveI := P_prob
  haveI : BorelSpace C(Set.Icc (0:ℝ) 1, Pl) := ⟨rfl⟩
  have hproj : ∀ l : Fin 2 → ℝ, IdentDistrib (fun ω => OMA.S_mo_298375.proj l (Xp ω))
      (fun ω => OMA.S_mo_298375.proj l (Yp ω)) P P := by
    intro l
    obtain ⟨a, b, rfl⟩ : ∃ a b, l = ![a, b] := ⟨l 0, l 1, by ext i; fin_cases i <;> rfl⟩
    exact ident_proj a b
  have hid := h 2 le_rfl Pl Pl P P inferInstance inferInstance Xp Yp Xp_cont.measurable
    Yp_cont.measurable hproj
  have hΦ := (hid.comp Φ_cont.measurable).measure_mem_eq (measurableSet_Ioi (a := (0:ℝ)))
  have hsin : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
  have hR : (Φ ∘ Yp) ⁻¹' Set.Ioi 0 = ∅ := by
    ext z
    simp only [Set.mem_preimage, Function.comp, Set.mem_Ioi, Set.mem_empty_iff_false, iff_false,
      not_lt, Φ_Y]
    nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]
  have hL : D ⊆ (Φ ∘ Xp) ⁻¹' Set.Ioi 0 := by
    intro z hz
    simp only [Set.mem_preimage, Function.comp, Set.mem_Ioi, Φ_X]
    have := hz.1
    positivity
  rw [hR, measure_empty] at hΦ
  have h1 := measure_mono (μ := P) hL
  rw [P_D, hΦ] at h1
  simp at h1
