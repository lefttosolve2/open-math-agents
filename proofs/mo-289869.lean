import OMAStatements.S_mo_289869
import Mathlib

open MeasureTheory

namespace OMA289869

-- integrable mean-zero elements of L2, as a submodule
noncomputable def D : Submodule ℝ (Lp ℝ 2 (volume : Measure ℝ)) where
  carrier := {g | Integrable g volume ∧ ∫ x, g x = 0}
  zero_mem' := by
    refine ⟨(integrable_zero _ _ _).congr (Lp.coeFn_zero _ _ _).symm, ?_⟩
    rw [integral_congr_ae (Lp.coeFn_zero _ _ _)]
    simp
  add_mem' := by
    rintro a b ⟨ha, ha0⟩ ⟨hb, hb0⟩
    refine ⟨(ha.add hb).congr (Lp.coeFn_add a b).symm, ?_⟩
    rw [integral_congr_ae (Lp.coeFn_add a b)]
    simp only [Pi.add_apply]
    rw [integral_add ha hb, ha0, hb0, add_zero]
  smul_mem' := by
    rintro c a ⟨ha, ha0⟩
    refine ⟨(ha.smul c).congr (Lp.coeFn_smul c a).symm, ?_⟩
    rw [integral_congr_ae (Lp.coeFn_smul c a)]
    simp only [Pi.smul_apply]
    rw [integral_smul, ha0, smul_zero]

lemma ind_mem_closure (c : ℝ) {s : Set ℝ} (hs : MeasurableSet s) (hμs : volume s ≠ ⊤) :
    indicatorConstLp 2 hs hμs c ∈ closure (D : Set (Lp ℝ 2 (volume : Measure ℝ))) := by
  set K : ℝ := c * volume.real s with hK
  have hT : ∀ n : ℕ, volume (Set.Icc (0:ℝ) (((n:ℝ)+1)^2)) ≠ ⊤ := fun n => by simp
  let w : ℕ → Lp ℝ 2 (volume : Measure ℝ) := fun n =>
    indicatorConstLp 2 (measurableSet_Icc (a := (0:ℝ)) (b := ((n:ℝ)+1)^2)) (hT n)
      (K / ((n:ℝ)+1)^2)
  have hw : Filter.Tendsto w Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have : ∀ n, ‖w n‖ = |K| * (1 / ((n:ℝ)+1)) := by
      intro n
      simp only [w]
      rw [norm_indicatorConstLp (by norm_num) (by norm_num), Real.volume_real_Icc]
      have hpos : (0:ℝ) < (n:ℝ) + 1 := by positivity
      rw [sub_zero, max_eq_left (by positivity), ENNReal.toReal_ofNat, ← Real.sqrt_eq_rpow,
        Real.sqrt_sq hpos.le, Real.norm_eq_abs, abs_div,
        abs_of_pos (by positivity : (0:ℝ) < ((n:ℝ)+1)^2)]
      field_simp
    simp_rw [this]
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul |K|
  have hlim : Filter.Tendsto (fun n => indicatorConstLp 2 hs hμs c - w n) Filter.atTop
      (nhds (indicatorConstLp 2 hs hμs c)) := by
    simpa using (tendsto_const_nhds (x := indicatorConstLp 2 hs hμs c)).sub hw
  refine mem_closure_of_tendsto hlim (Filter.Eventually.of_forall fun n => ?_)
  have hi1 := integrable_indicatorConstLp (μ := volume) (p := 2) hs hμs c
  have hi2 := integrable_indicatorConstLp (μ := volume) (p := 2)
    (measurableSet_Icc (a := (0:ℝ)) (b := ((n:ℝ)+1)^2)) (hT n) (K / ((n:ℝ)+1)^2)
  refine ⟨(hi1.sub hi2).congr (Lp.coeFn_sub _ _).symm, ?_⟩
  rw [integral_congr_ae (Lp.coeFn_sub _ _)]
  simp only [Pi.sub_apply]
  rw [integral_sub hi1 hi2, integral_indicatorConstLp, integral_indicatorConstLp,
    Real.volume_real_Icc]
  have hpos : (0:ℝ) < (n:ℝ) + 1 := by positivity
  rw [sub_zero, max_eq_left (by positivity)]
  simp only [smul_eq_mul]
  field_simp
  ring

lemma D_dense : Dense (D : Set (Lp ℝ 2 (volume : Measure ℝ))) := by
  have key : ∀ f : Lp ℝ 2 (volume : Measure ℝ),
      f ∈ closure (D : Set (Lp ℝ 2 (volume : Measure ℝ))) := by
    refine Lp.induction (p := 2) (μ := (volume : Measure ℝ)) (E := ℝ) (by norm_num)
      (fun f => f ∈ closure (D : Set (Lp ℝ 2 (volume : Measure ℝ)))) ?_ ?_ ?_
    · intro c s hs hμs
      rw [Lp.simpleFunc.coe_indicatorConst]
      exact ind_mem_closure c hs hμs.ne
    · intro f g hf hg _ hfm hgm
      exact D.topologicalClosure.add_mem hfm hgm
    · exact isClosed_closure
  exact key

lemma sepL2 : SecondCountableTopology (Lp ℝ 2 (volume : Measure ℝ)) := by
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  infer_instance

lemma ind_not_mem_D :
    indicatorConstLp 2 (measurableSet_Icc (a := (0:ℝ)) (b := 1)) (by simp) (1 : ℝ) ∉ D := by
  intro h
  have h2 := h.2
  rw [integral_indicatorConstLp] at h2
  simp at h2

lemma exists_dense_seq : ∃ d : ℕ → Lp ℝ 2 (volume : Measure ℝ),
    (∀ n, d n ∈ D) ∧ DenseRange d := by
  have hsep := sepL2
  have hne : Nonempty D := ⟨0⟩
  refine ⟨fun n => (TopologicalSpace.denseSeq D n : Lp ℝ 2 (volume : Measure ℝ)),
    fun n => (TopologicalSpace.denseSeq D n).2, ?_⟩
  exact (D_dense.denseRange_val).comp (TopologicalSpace.denseRange_denseSeq D)
    continuous_subtype_val

lemma exists_basis : ∃ b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)), ∀ n, b n ∈ D := by
  obtain ⟨d, hdD, hd⟩ := exists_dense_seq
  set g := InnerProductSpace.gramSchmidtNormed ℝ d with hg
  have hspan : Submodule.span ℝ (Set.range g) = Submodule.span ℝ (Set.range d) := by
    rw [hg, InnerProductSpace.span_gramSchmidtNormed_range, InnerProductSpace.span_gramSchmidt]
  have hgD : ∀ n, g n ∈ D := by
    intro n
    have h1 : g n ∈ Submodule.span ℝ (Set.range g) := Submodule.subset_span ⟨n, rfl⟩
    rw [hspan] at h1
    exact (Submodule.span_le.2 (by rintro _ ⟨k, rfl⟩; exact hdD k)) h1
  let v : {i : ℕ | g i ≠ 0} → Lp ℝ 2 (volume : Measure ℝ) := fun i => g i
  have hv : Orthonormal ℝ v := InnerProductSpace.gramSchmidtNormed_orthonormal' d
  have hvspan : Submodule.span ℝ (Set.range d) ≤ Submodule.span ℝ (Set.range v) := by
    rw [← hspan]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    by_cases hi : g i = 0
    · rw [hi]; exact Submodule.zero_mem _
    · exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
  have hvtop : ⊤ ≤ (Submodule.span ℝ (Set.range v)).topologicalClosure := by
    intro x _
    exact closure_mono (fun y hy => hvspan (Submodule.subset_span hy)) (hd x)
  have hvD : Submodule.span ℝ (Set.range v) ≤ D :=
    Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hgD i)
  have hinf : Infinite {i : ℕ | g i ≠ 0} := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    have hfd := FiniteDimensional.span_of_finite ℝ (Set.finite_range v)
    have hcl := (Submodule.span ℝ (Set.range v)).closed_of_finiteDimensional
    rw [hcl.submodule_topologicalClosure_eq] at hvtop
    exact ind_not_mem_D (hvD (hvtop Submodule.mem_top))
  obtain ⟨e⟩ := nonempty_equiv_of_countable (α := ℕ) (β := {i : ℕ | g i ≠ 0})
  have hve : Orthonormal ℝ (v ∘ e) := hv.comp e e.injective
  have hrange : Set.range (v ∘ e) = Set.range v := e.surjective.range_comp v
  refine ⟨HilbertBasis.mk hve (by rw [hrange]; exact hvtop), fun n => ?_⟩
  rw [HilbertBasis.coe_mk]
  exact hgD _

end OMA289869

theorem OMA.solution : type_of% @OMA.S_mo_289869.main := by
  intro h
  obtain ⟨b, hb⟩ := OMA289869.exists_basis
  have hmem : ∀ n, MemLp (b n) 1 (volume : Measure ℝ) :=
    fun n => memLp_one_iff_integrable.2 (hb n).1
  obtain ⟨c, hc, -⟩ := h 1 ENNReal.one_ne_top b hmem
    (indicatorConstLp 1 (measurableSet_Icc (a := (0:ℝ)) (b := 1)) (by simp) (1 : ℝ))
  have h1 := ((L1.integralCLM (E := ℝ) (μ := (volume : Measure ℝ))).continuous.tendsto _).comp hc
  have h2 : ∀ N : ℕ, L1.integralCLM (E := ℝ) (μ := (volume : Measure ℝ))
      (∑ n ∈ Finset.range N, c n • (hmem n).toLp (b n)) = 0 := by
    intro N
    rw [map_sum]
    refine Finset.sum_eq_zero fun n _ => ?_
    rw [map_smul, ← L1.integral_eq, L1.integral_eq_integral,
      integral_congr_ae (hmem n).coeFn_toLp, (hb n).2, smul_zero]
  have h3 := tendsto_nhds_unique (h1.congr h2) tendsto_const_nhds
  rw [← L1.integral_eq, L1.integral_eq_integral, integral_indicatorConstLp] at h3
  simp at h3
