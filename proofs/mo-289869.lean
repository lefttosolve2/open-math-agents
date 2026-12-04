import OMAStatements.S_mo_289869
import Mathlib

namespace OMA.MO289869

open MeasureTheory Filter Topology

/-- The subspace of `L²(ℝ)` made of the classes that are also integrable, with integral zero. -/
noncomputable def D : Submodule ℝ (Lp ℝ 2 (volume : Measure ℝ)) where
  carrier := {g | MemLp (g : ℝ → ℝ) 1 volume ∧ ∫ x, (g : ℝ → ℝ) x = 0}
  add_mem' := by
    rintro g h ⟨hg1, hg2⟩ ⟨hh1, hh2⟩
    have hae := Lp.coeFn_add g h
    refine ⟨(hg1.add hh1).ae_eq hae.symm, ?_⟩
    rw [integral_congr_ae hae, integral_add' (memLp_one_iff_integrable.1 hg1)
      (memLp_one_iff_integrable.1 hh1), hg2, hh2, add_zero]
  zero_mem' := by
    have hae : ⇑(0 : Lp ℝ 2 (volume : Measure ℝ)) =ᵐ[volume] 0 := Lp.coeFn_zero ℝ 2 volume
    refine ⟨(MemLp.zero : MemLp (0 : ℝ → ℝ) 1 volume).ae_eq hae.symm, ?_⟩
    rw [integral_congr_ae hae]
    simp
  smul_mem' := by
    rintro c g ⟨hg1, hg2⟩
    have hae := Lp.coeFn_smul c g
    refine ⟨(hg1.const_smul c).ae_eq hae.symm, ?_⟩
    rw [integral_congr_ae hae]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [integral_const_mul, hg2, mul_zero]

/-- Indicators of finite-measure sets lie in the closure of `D`. -/
lemma indicator_mem_closure (c : ℝ) {s : Set ℝ} (hs : MeasurableSet s) (hμs : volume s ≠ ⊤) :
    indicatorConstLp 2 hs hμs c ∈ (D).topologicalClosure := by
  set v := indicatorConstLp 2 hs hμs c with hv
  set a : ℝ := volume.real s * c with ha
  have hJ : ∀ N : ℕ, volume (Set.Icc (0 : ℝ) (N + 1)) ≠ ⊤ := fun N => by simp [Real.volume_Icc]
  have hJr : ∀ N : ℕ, volume.real (Set.Icc (0 : ℝ) (N + 1)) = N + 1 := fun N => by
    simp only [Real.volume_real_Icc, sub_zero]; exact max_eq_left (by positivity)
  set w : ℕ → Lp ℝ 2 (volume : Measure ℝ) := fun N =>
    indicatorConstLp 2 measurableSet_Icc (hJ N) (a / (N + 1)) with hw
  have hmemD : ∀ N, v - w N ∈ D := by
    intro N
    have hae := Lp.coeFn_sub v (w N)
    have hv1 : MemLp (v : ℝ → ℝ) 1 volume :=
      (memLp_indicator_const 1 hs c (Or.inr hμs)).ae_eq indicatorConstLp_coeFn.symm
    have hw1 : MemLp (w N : ℝ → ℝ) 1 volume :=
      (memLp_indicator_const 1 measurableSet_Icc (a / (N + 1)) (Or.inr (hJ N))).ae_eq
        indicatorConstLp_coeFn.symm
    refine ⟨(hv1.sub hw1).ae_eq hae.symm, ?_⟩
    rw [integral_congr_ae hae, integral_sub' (memLp_one_iff_integrable.1 hv1)
      (memLp_one_iff_integrable.1 hw1), hv, hw]
    simp only [integral_indicatorConstLp, smul_eq_mul]
    rw [hJr N]
    have : (N : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  have hw0 : Tendsto w atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : ∀ N : ℕ, ‖w N‖ = |a| * ((N : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := by
      intro N
      rw [hw, norm_indicatorConstLp (by norm_num) (by norm_num)]
      rw [hJr N]
      have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hpos]
      simp only [ENNReal.toReal_ofNat]
      rw [Real.rpow_neg hpos.le, div_eq_mul_inv]
      rw [mul_assoc]
      congr 1
      rw [← Real.rpow_neg_one ((N : ℝ) + 1), ← Real.rpow_add hpos, ← Real.rpow_neg hpos.le]
      norm_num
    simp_rw [hnorm]
    have h1 : Tendsto (fun N : ℕ => ((N : ℝ) + 1)) atTop atTop :=
      tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
    have h2 := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp h1
    simpa using h2.const_mul |a|
  have hlim : Tendsto (fun N => v - w N) atTop (𝓝 v) := by
    simpa using (tendsto_const_nhds (x := v)).sub hw0
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
  exact mem_closure_of_tendsto hlim (Eventually.of_forall hmemD)

/-- `D` is dense in `L²(ℝ)`. -/
lemma D_dense : (D).topologicalClosure = ⊤ := by
  rw [eq_top_iff]
  suffices h : ∀ f : Lp ℝ 2 (volume : Measure ℝ), f ∈ (D).topologicalClosure from fun f _ => h f
  intro f
  induction f using Lp.induction (p := 2) (hp_ne_top := ENNReal.ofNat_ne_top) with
  | indicatorConst c hs hμs =>
    rw [Lp.simpleFunc.coe_indicatorConst]
    exact indicator_mem_closure c hs hμs.ne
  | add hf hg _ h1 h2 => exact add_mem h1 h2
  | isClosed => exact D.isClosed_topologicalClosure

/-- `L²(ℝ)` is infinite dimensional. -/
lemma not_finiteDimensional : ¬ FiniteDimensional ℝ (Lp ℝ 2 (volume : Measure ℝ)) := by
  intro hfin
  have hI : ∀ n : ℕ, volume (Set.Ico (n : ℝ) (n + 1)) ≠ ⊤ := fun n => by simp [Real.volume_Ico]
  let g : ℕ → Lp ℝ 2 (volume : Measure ℝ) := fun n =>
    indicatorConstLp 2 measurableSet_Ico (hI n) (1 : ℝ)
  have hg : Orthonormal ℝ g := by
    constructor
    · intro n
      simp only [g]
      rw [norm_indicatorConstLp (by norm_num) (by norm_num)]
      simp [Real.volume_real_Ico]
    · intro n m hnm
      simp only [g]
      rw [L2.inner_indicatorConstLp_eq_setIntegral_inner]
      have hdisj : Set.Ico (m : ℝ) (m + 1) ∩ Set.Ico (n : ℝ) (n + 1) = ∅ := by
        rw [← Set.disjoint_iff_inter_eq_empty, Set.Ico_disjoint_Ico]
        rcases lt_or_gt_of_ne hnm with h | h
        · have : (n : ℝ) + 1 ≤ m := by exact_mod_cast h
          exact (min_le_right _ _).trans (this.trans (le_max_left _ _))
        · have : (m : ℝ) + 1 ≤ n := by exact_mod_cast h
          exact (min_le_left _ _).trans (this.trans (le_max_right _ _))
      have hin : ∀ y : ℝ, inner ℝ (1 : ℝ) y = y := fun y => by simp
      simp_rw [hin]
      rw [setIntegral_indicatorConstLp measurableSet_Ico measurableSet_Ico (hI m), hdisj]
      simp
  have := hg.linearIndependent.finite_of_isNoetherian
  exact not_finite ℕ

/-- A Hilbert basis of `L²(ℝ)` indexed by `ℕ` all of whose members lie in `D`. -/
lemma exists_basis : ∃ b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)), ∀ n, b n ∈ D := by
  classical
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  have : SecondCountableTopology (Lp ℝ 2 (volume : Measure ℝ)) := Lp.SecondCountableTopology
  have : SecondCountableTopology D := TopologicalSpace.Subtype.secondCountableTopology _
  have : TopologicalSpace.SeparableSpace D := inferInstance
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq D
  set v : ℕ → Lp ℝ 2 (volume : Measure ℝ) := fun n => (u n : Lp ℝ 2 (volume : Measure ℝ))
    with hv
  have hvD : ∀ n, v n ∈ D := fun n => (u n).2
  have hspanD : Submodule.span ℝ (Set.range v) ≤ D :=
    Submodule.span_le.2 (by rintro _ ⟨n, rfl⟩; exact hvD n)
  have hdense : ⊤ ≤ (Submodule.span ℝ (Set.range v)).topologicalClosure := by
    rw [← D_dense]
    apply Submodule.topologicalClosure_minimal _ _ (Submodule.isClosed_topologicalClosure _)
    intro x hx
    have h1 : (D : Set (Lp ℝ 2 (volume : Measure ℝ))) ⊆ closure ((↑) '' Set.range u) :=
      Subtype.dense_iff.1 hu
    have h2 : ((↑) '' Set.range u : Set (Lp ℝ 2 (volume : Measure ℝ))) = Set.range v := by
      rw [← Set.range_comp]; rfl
    rw [h2] at h1
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
    exact closure_mono Submodule.subset_span (h1 hx)
  set g := InnerProductSpace.gramSchmidtNormed ℝ v with hg
  set W := {i | g i ≠ 0} with hW
  let e : W → Lp ℝ 2 (volume : Measure ℝ) := fun i => g i
  have he : Orthonormal ℝ e := InnerProductSpace.gramSchmidtNormed_orthonormal' v
  have hspan : Submodule.span ℝ (Set.range e) = Submodule.span ℝ (Set.range v) := by
    rw [← InnerProductSpace.span_gramSchmidt ℝ v,
      ← InnerProductSpace.span_gramSchmidtNormed_range]
    apply le_antisymm
    · apply Submodule.span_mono
      rintro _ ⟨i, rfl⟩
      exact ⟨i, rfl⟩
    · rw [← Submodule.span_insert_zero (s := Set.range e)]
      apply Submodule.span_mono
      rintro _ ⟨i, rfl⟩
      by_cases h : g i = 0
      · exact Or.inl h
      · exact Or.inr ⟨⟨i, h⟩, rfl⟩
  have heD : ∀ i, e i ∈ D := fun i => hspanD (hspan ▸ Submodule.subset_span ⟨i, rfl⟩)
  have hedense : ⊤ ≤ (Submodule.span ℝ (Set.range e)).topologicalClosure := hspan ▸ hdense
  have hWinf : Set.Infinite W := by
    intro hWfin
    have : Finite W := hWfin.to_subtype
    have hfg : (Submodule.span ℝ (Set.range e)).FG := Submodule.fg_span (Set.finite_range e)
    have : FiniteDimensional ℝ (Submodule.span ℝ (Set.range e)) :=
      FiniteDimensional.span_of_finite ℝ (Set.finite_range e)
    have hcl := (Submodule.span ℝ (Set.range e)).closed_of_finiteDimensional
    rw [hcl.submodule_topologicalClosure_eq] at hedense
    apply not_finiteDimensional
    exact Module.finite_def.2 (top_le_iff.1 hedense ▸ hfg)
  have : Infinite W := hWinf.to_subtype
  obtain ⟨hden⟩ := nonempty_denumerable W
  let eqv : ℕ ≃ W := (Denumerable.eqv W).symm
  let e' : ℕ → Lp ℝ 2 (volume : Measure ℝ) := e ∘ eqv
  have he' : Orthonormal ℝ e' := he.comp eqv eqv.injective
  have hrange : Set.range e' = Set.range e := eqv.surjective.range_comp e
  refine ⟨HilbertBasis.mk he' (hrange ▸ hedense), fun n => ?_⟩
  rw [HilbertBasis.coe_mk]
  exact heD (eqv n)

end OMA.MO289869

theorem OMA.solution : type_of% @OMA.S_mo_289869.main := by
  intro H
  obtain ⟨b, hb⟩ := OMA.MO289869.exists_basis
  have hmem : ∀ n, MeasureTheory.MemLp (b n) 1 MeasureTheory.volume := fun n => (hb n).1
  have hI : MeasureTheory.volume (Set.Icc (0 : ℝ) 1) ≠ ⊤ := by simp [Real.volume_Icc]
  let f : MeasureTheory.Lp ℝ 1 (MeasureTheory.volume : MeasureTheory.Measure ℝ) :=
    MeasureTheory.indicatorConstLp 1 measurableSet_Icc hI (1 : ℝ)
  obtain ⟨c, hc, -⟩ := H 1 ENNReal.one_ne_top b hmem f
  have hT := (MeasureTheory.L1.continuous_integral.tendsto f).comp hc
  have h0 : ∀ N, MeasureTheory.L1.integral
      (∑ n ∈ Finset.range N, c n • (hmem n).toLp (b n)) = 0 := by
    intro N
    induction N with
    | zero => simp [MeasureTheory.L1.integral_zero]
    | succ N ih =>
      rw [Finset.sum_range_succ, MeasureTheory.L1.integral_add, ih,
        MeasureTheory.L1.integral_smul, MeasureTheory.L1.integral_eq_integral,
        MeasureTheory.integral_congr_ae (MeasureTheory.MemLp.coeFn_toLp _), (hb N).2,
        smul_zero, zero_add]
  have hf1 : MeasureTheory.L1.integral f = 1 := by
    rw [MeasureTheory.L1.integral_eq_integral]
    simp [f, MeasureTheory.integral_indicatorConstLp, Real.volume_real_Icc]
  have h0' : Filter.Tendsto (fun N => MeasureTheory.L1.integral
      (∑ n ∈ Finset.range N, c n • (hmem n).toLp (b n))) Filter.atTop (nhds 0) := by
    simp only [h0]
    exact tendsto_const_nhds
  have := tendsto_nhds_unique hT h0'
  rw [hf1] at this
  exact one_ne_zero this
