import OMAStatements.S_mo_304896

open MeasureTheory Filter Set Finset
open scoped Topology ENNReal

namespace OMA.X_mo_304896

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

private noncomputable def mixture (w : Fin 3 → ℝ) (x : Fin 3 → X)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) : ProbabilityMeasure X :=
  ⟨∑ i, ENNReal.ofReal (w i) • Measure.dirac (x i), ⟨by
    rw [Measure.finsetSum_apply]
    simp only [Measure.smul_apply, Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul,mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hw i),hs,ENNReal.ofReal_one]⟩⟩

private theorem mixture_integral (w : Fin 3 → ℝ) (x : Fin 3 → X)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (f : X → ℝ) :
    (∫ z, f z ∂(mixture w x hw hs : Measure X)) = ∑ i, w i*f (x i) := by
  change (∫ z, f z ∂(∑ i, ENNReal.ofReal (w i) • Measure.dirac (x i))) = _
  rw [integral_finsetSum_measure]
  · apply sum_congr rfl
    intro i _
    rw [integral_smul_measure,ENNReal.toReal_ofReal (hw i),integral_dirac,smul_eq_mul]
  · intro i _
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

private theorem closed_mass_one (A : Set X) (hA : IsClosed A) :
    IsClosed {μ : ProbabilityMeasure X | (μ : Measure X) A = 1} := by
  rw [isClosed_iff_clusterPt]
  intro μ hc
  let S := {ν : ProbabilityMeasure X | (ν : Measure X) A = 1}
  let L := 𝓝[S] μ
  haveI : L.NeBot := hc
  have ht : Tendsto (fun ν : ProbabilityMeasure X => ν) L (𝓝 μ) := nhdsWithin_le_nhds
  have h := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto ht hA
  have he : (fun ν : ProbabilityMeasure X => (ν : Measure X) A) =ᶠ[L] fun _ => 1 :=
    self_mem_nhdsWithin
  rw [limsup_congr he,limsup_const] at h
  exact (measure_mono (subset_univ A) |>.trans_eq measure_univ).antisymm h

private theorem continuous_of_signed {f : X → ℝ} (B : ℝ) (hB : ∀ x, |f x| ≤ B)
    (p q : X) (hp : f p < 0) (hq : 0 < f q)
    (hclosed : IsClosed {μ : ProbabilityMeasure X | ∫ x, f x ∂(μ : Measure X) = 0}) :
    Continuous f := by
  let D := Set.Icc (-B) B
  have hD : IsCompact D := isCompact_Icc
  letI : CompactSpace ↥D := isCompact_iff_compactSpace.mp hD
  let a := f p
  let b := f q
  let m := min (-a) b
  have hm : 0 < m := lt_min (neg_pos.mpr hp) hq
  have hB0 : 0 ≤ B := (abs_nonneg (f p)).trans (hB p)
  let k := m/(B+1)
  have hk : 0 < k := div_pos hm (by linarith)
  let d := 1+k
  have hd : 0 < d := by dsimp [d]; positivity
  have hmul : k*B ≤ m := by
    have he : k*(B+1) = m := div_mul_cancel₀ _ (by positivity)
    have h := mul_le_mul_of_nonneg_left (show B ≤ B+1 by linarith) hk.le
    rwa [he] at h
  have hall (x : X) : f x ∈ D := abs_le.mp (hB x)
  let t (y : ℝ) := (-k*y-a)/(b-a)
  have hba : 0 < b-a := sub_pos.mpr (hp.trans hq)
  have ht (y : D) : t y.val ∈ Set.Icc (0:ℝ) 1 := by
    have hmin := min_le_left (-a) b
    have hmax := min_le_right (-a) b
    have h₁ := mul_le_mul_of_nonneg_left y.property.1 hk.le
    have h₂ := mul_le_mul_of_nonneg_left y.property.2 hk.le
    refine ⟨div_nonneg (by linarith) hba.le,(div_le_iff₀ hba).mpr (by linarith)⟩
  let w (y : D) : Fin 3 → ℝ := ![k/d,(1-t y.val)/d,t y.val/d]
  let x (z : X) : Fin 3 → X := ![z,p,q]
  have hw (y : D) (i : Fin 3) : 0 ≤ w y i := by
    fin_cases i
    · exact div_nonneg hk.le hd.le
    · exact div_nonneg (sub_nonneg.mpr (ht y).2) hd.le
    · exact div_nonneg (ht y).1 hd.le
  have hsum (y : D) : ∑ i, w y i = 1 := by
    simp [Fin.sum_univ_succ,w,d]
    field_simp [show 1+k ≠ 0 by positivity]
    ring
  let T (z : X × D) : ProbabilityMeasure X := mixture (w z.2) (x z.1) (hw _) (hsum _)
  have hcontinuous : Continuous T := by
    apply ProbabilityMeasure.continuous_iff_forall_continuous_integral.mpr
    intro g
    simp_rw [T,mixture_integral]
    apply continuous_finset_sum
    intro i _
    apply Continuous.mul
    · fin_cases i <;> simp only [w,Matrix.cons_val_zero,Matrix.cons_val_one,
        Matrix.cons_val_two,t] <;> fun_prop
    · fin_cases i
      · change Continuous (fun z : X × D => g z.1)
        exact g.continuous.comp continuous_fst
      · change Continuous (fun _ : X × D => g p)
        exact continuous_const
      · change Continuous (fun _ : X × D => g q)
        exact continuous_const
  have htest (z : X × D) :
      (∫ y, f y ∂(T z : Measure X)) = (k/d)*(f z.1-z.2.val) := by
    dsimp only [T]
    rw [mixture_integral]
    have he : t z.2.val*(b-a) = -k*z.2.val-a := div_mul_cancel₀ _ hba.ne'
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,w,x,Matrix.cons_val_zero,
      Matrix.cons_val_succ,Matrix.empty_val']
    change k/d*f z.1 + ((1-t z.2.val)/d*a+t z.2.val/d*b) = _
    field_simp [hd.ne']
    linear_combination he
  have hgraph : IsClosed {z : X × D | f z.1 = z.2.val} := by
    convert hclosed.preimage hcontinuous using 1
    ext z
    change f z.1 = z.2.val ↔ (∫ y, f y ∂(T z : Measure X)) = 0
    rw [htest,mul_eq_zero]
    exact ⟨fun h => Or.inr (sub_eq_zero.mpr h),fun h =>
      sub_eq_zero.mp (h.resolve_left (div_pos hk hd).ne')⟩
  apply continuous_iff_isClosed.mpr
  intro A hA
  let S := {z : X × D | f z.1 = z.2.val} ∩ (fun z : X × D => z.2.val) ⁻¹' A
  have he : f ⁻¹' A = Prod.fst '' S := by
    ext z
    constructor
    · intro hz
      exact ⟨(z,⟨f z,hall z⟩),⟨rfl,hz⟩,rfl⟩
    · rintro ⟨⟨w,y⟩,⟨he,hy⟩,rfl⟩
      change f w ∈ A
      change f w = y.val at he
      rwa [he]
  rw [he]
  exact isClosedMap_fst_of_compactSpace _ (hgraph.inter (hA.preimage
    (continuous_subtype_val.comp continuous_snd)))

end OMA.X_mo_304896

open OMA.X_mo_304896

theorem OMA.solution : type_of% @OMA.S_mo_304896.main := by
  intro X _ _ _ _ f hf hbounded
  obtain ⟨B,hB⟩ := hbounded
  let Z := {x | f x = 0}
  let S := {μ : ProbabilityMeasure X | ∫ x, f x ∂(μ : Measure X) = 0}
  have hfi (μ : ProbabilityMeasure X) : Integrable f (μ : Measure X) :=
    Integrable.of_bound hf.aestronglyMeasurable B (Eventually.of_forall fun x => by simpa using hB x)
  have hZ : MeasurableSet Z := hf (measurableSet_singleton 0)
  have hnon (μ : ProbabilityMeasure X) (hh : (∀ x, 0 ≤ f x) ∨ (∀ x, f x ≤ 0)) :
      μ ∈ S ↔ (μ : Measure X) Z = 1 := by
    have hI : μ ∈ S ↔ f =ᵐ[(μ : Measure X)] 0 := by
      rcases hh with h | h
      · exact integral_eq_zero_iff_of_nonneg h (hfi μ)
      · change (∫ x, f x ∂(μ : Measure X)) = 0 ↔ _
        rw [← neg_eq_zero, ← integral_neg]
        exact (integral_eq_zero_iff_of_nonneg (fun x => neg_nonneg.mpr (h x)) (hfi μ).neg).trans
          ⟨fun h => h.mono (fun x hx => neg_eq_zero.mp hx),fun h => h.mono (fun x hx => neg_eq_zero.mpr hx)⟩
    rw [hI]
    have he : (f =ᵐ[(μ : Measure X)] 0) ↔ (μ : Measure X) Zᶜ = 0 :=
      by
        rw [measure_eq_zero_iff_ae_notMem]
        simp [Z,Filter.EventuallyEq]
    rw [he,prob_compl_eq_one_sub hZ,tsub_eq_zero_iff_le]
    exact ⟨fun h => (measure_mono (subset_univ Z) |>.trans_eq measure_univ).antisymm h,ge_of_eq⟩
  constructor
  · intro h
    by_cases hs : (∀ x, 0 ≤ f x) ∨ (∀ x, f x ≤ 0)
    · right
      refine ⟨hs,?_⟩
      have hd : Z = diracProba ⁻¹' S := by
        ext x
        change f x = 0 ↔ (∫ y, f y ∂Measure.dirac x) = 0
        rw [integral_dirac]
      change IsClosed Z
      rw [hd]
      exact h.preimage continuous_diracProba
    · left
      push_neg at hs
      obtain ⟨⟨p,hp⟩,⟨q,hq⟩⟩ := hs
      exact continuous_of_signed B hB p q hp hq h
  · rintro (h | ⟨hs,hZc⟩)
    · exact isClosed_eq (ProbabilityMeasure.continuous_integral_continuousMap (⟨f,h⟩ : C(X,ℝ))) continuous_const
    · have he : S = {μ : ProbabilityMeasure X | (μ : Measure X) Z = 1} := by ext μ; exact hnon μ hs
      change IsClosed S
      rw [he]
      exact closed_mass_one Z hZc
