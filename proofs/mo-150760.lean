import OMAStatements.S_mo_150760

open MeasureTheory Filter Topology OMA.S_mo_150760

lemma mo150760_partA (E : Type) [MeasurableSpace E] (κ : ProbabilityTheory.Kernel E E)
    [ProbabilityTheory.IsMarkovKernel κ] :
    IsMarkovOperator (fun (f : E → ℝ) (x : E) => ∫ y, f y ∂(κ x)) := by
  have hint : ∀ f : E → ℝ, IsBddMeas f → ∀ x, Integrable f (κ x) := by
    rintro f ⟨hm, C, hC⟩ x
    exact Integrable.of_bound hm.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun y => by simpa [Real.norm_eq_abs] using hC y)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro f ⟨hm, C, hC⟩
    refine ⟨(hm.stronglyMeasurable.integral_kernel (κ := κ)).measurable, C, fun x => ?_⟩
    have := norm_integral_le_of_norm_le_const (μ := κ x) (f := f) (C := C)
      (Filter.Eventually.of_forall fun y => by simpa [Real.norm_eq_abs] using hC y)
    simpa [Real.norm_eq_abs] using this
  · intro f g hf hg
    funext x
    simp only [Pi.add_apply]
    exact integral_add (hint f hf x) (hint g hg x)
  · intro c f hf
    funext x
    simp only [Pi.smul_apply, smul_eq_mul]
    exact integral_const_mul c f
  · funext x
    simp
  · intro f hf hpos x
    exact integral_nonneg hpos

lemma mo150760_tendsto (f : ℕ → ℝ) (hf : ∃ C : ℝ, ∀ x, |f x| ≤ C) :
    Tendsto f (hyperfilter ℕ : Filter ℕ) (𝓝 (limUnder (hyperfilter ℕ : Filter ℕ) f)) := by
  obtain ⟨C, hC⟩ := hf
  have mem : ∀ᶠ i in (hyperfilter ℕ : Filter ℕ), f i ∈ Set.Icc (-C) C :=
    Filter.Eventually.of_forall fun i => abs_le.mp (hC i)
  obtain ⟨x, hx⟩ := isCompact_Icc.ultrafilter_le_nhds' ((hyperfilter ℕ).map f)
    (Ultrafilter.mem_map.2 mem)
  exact tendsto_nhds_limUnder ⟨x, hx.2⟩

lemma mo150760_lim_eq (f : ℕ → ℝ) (a : ℝ) (h : Tendsto f (hyperfilter ℕ : Filter ℕ) (𝓝 a)) :
    limUnder (hyperfilter ℕ : Filter ℕ) f = a :=
  tendsto_nhds_unique (tendsto_nhds_limUnder ⟨a, h⟩) h

lemma mo150760_partB : ∃ (E : Type) (_ : MeasurableSpace E) (P : (E → ℝ) → (E → ℝ)),
        IsMarkovOperator P ∧
        ¬ ∃ κ : ProbabilityTheory.Kernel E E,
            ProbabilityTheory.IsMarkovKernel κ ∧ GeneratedBy P κ := by
  refine ⟨ℕ, inferInstance, fun f _ => limUnder (hyperfilter ℕ : Filter ℕ) f, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rintro f ⟨_, C, hC⟩
    refine ⟨measurable_const, C, fun x => ?_⟩
    exact le_of_tendsto' (mo150760_tendsto f ⟨C, hC⟩).abs hC
  · rintro f g ⟨_, hf⟩ ⟨_, hg⟩
    funext x
    rw [Pi.add_apply]
    exact mo150760_lim_eq _ _ ((mo150760_tendsto f hf).add (mo150760_tendsto g hg))
  · rintro c f ⟨_, hf⟩
    funext x
    rw [Pi.smul_apply, smul_eq_mul]
    exact mo150760_lim_eq _ _ ((mo150760_tendsto f hf).const_mul c)
  · funext x
    exact mo150760_lim_eq _ _ tendsto_const_nhds
  · rintro f ⟨_, hf⟩ hpos x
    exact ge_of_tendsto' (mo150760_tendsto f hf) hpos
  · rintro ⟨κ, hκ, hgen⟩
    have hsing : ∀ n : ℕ, κ 0 {n} = 0 := by
      intro n
      have hbdd : IsBddMeas (({n} : Set ℕ).indicator (1 : ℕ → ℝ)) := by
        refine ⟨measurable_of_countable _, 1, fun x => ?_⟩
        by_cases hx : x ∈ ({n} : Set ℕ) <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hx]
      have h1 := hgen _ hbdd 0
      rw [integral_indicator_one (measurableSet_singleton n)] at h1
      have h0 : limUnder (hyperfilter ℕ : Filter ℕ) (({n} : Set ℕ).indicator (1 : ℕ → ℝ)) = 0 := by
        refine mo150760_lim_eq _ _ ?_
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [compl_mem_hyperfilter_of_finite (Set.finite_singleton n)] with y hy
        rw [Set.indicator_of_notMem hy]
      have h2 : (κ 0).real {n} = 0 := h1.symm.trans h0
      exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp h2
    have huniv : κ 0 Set.univ = 0 := by
      rw [← Set.iUnion_of_singleton ℕ]
      exact measure_iUnion_null hsing
    simp at huniv

theorem OMA.solution : type_of% @OMA.S_mo_150760.main :=
  ⟨mo150760_partA, mo150760_partB⟩
