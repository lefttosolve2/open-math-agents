import OMAStatements.S_mo_380464

open OMA.S_mo_380464
open MeasureTheory Complex
open scoped ComplexConjugate

private noncomputable def coordinateProjection (i : ℕ) : Operators :=
  (lp.singleContinuousLinearMap ℂ (fun _ : ℕ => ℂ) 2 i).comp
    (lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 i)

private theorem projection_apply (i : ℕ) (x : Hilbert) :
    coordinateProjection i x = lp.single 2 i (x i) := by
  rw [coordinateProjection, ContinuousLinearMap.comp_apply, lp.singleContinuousLinearMap_apply]
  rfl

private theorem diagonal_norm (s : Finset ℕ) (a : ℕ → ℂ) (ha : ∀ i, ‖a i‖ ≤ 1) :
    ‖∑ i ∈ s, a i • coordinateProjection i‖ ≤ 1 := by
  classical
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  apply lp.norm_mono (by norm_num : (2 : ENNReal) ≠ 0)
  intro j
  have hdiag : ((∑ i ∈ s, a i • coordinateProjection i : Operators) x) j =
      if j ∈ s then a j * x j else 0 := by
    simp only [_root_.sum_apply, _root_.smul_apply, projection_apply,
      lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, lp.single_apply, Pi.single_apply,
      smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq]
  rw [hdiag]
  split_ifs
  · rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (ha j)
  · simp

private noncomputable def phase (z : ℂ) : ℂ := conj z / (‖z‖ : ℂ)

private theorem phase_norm (z : ℂ) : ‖phase z‖ ≤ 1 := by
  by_cases hz : z = 0
  · simp [hz, phase]
  · rw [phase, norm_div, norm_conj, norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr hz)]

private theorem phase_mul (z : ℂ) : phase z * z = (‖z‖ : ℂ) := by
  by_cases hz : z = 0
  · simp [hz, phase]
  · rw [phase, div_mul_eq_mul_div, ← normSq_eq_conj_mul_self, ← Complex.sq_norm, ofReal_pow]
    have hn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
    field_simp

private theorem scalar_integrable (φ : Operators →L[ℂ] ℂ) :
    Integrable (fun n => φ (coordinateProjection n)) Measure.count := by
  apply integrable_count_iff.mpr
  apply summable_of_sum_le (fun i => norm_nonneg (φ (coordinateProjection i)))
  intro s
  let a : ℕ → ℂ := fun i => phase (φ (coordinateProjection i))
  let T : Operators := ∑ i ∈ s, a i • coordinateProjection i
  have heq : φ T = (↑(∑ i ∈ s, ‖φ (coordinateProjection i)‖) : ℂ) := by
    simp only [T, map_sum, map_smul, smul_eq_mul, a, phase_mul, ofReal_sum]
  have hnorm := φ.le_opNorm T
  rw [heq, norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)] at hnorm
  exact hnorm.trans (mul_le_of_le_one_right (norm_nonneg _) (diagonal_norm s a
    fun i => phase_norm (φ (coordinateProjection i))))

private noncomputable def basisVector (i : ℕ) : Hilbert := lp.single 2 i 1

private theorem span_kills_tail {T : Operators}
    (hT : T ∈ Submodule.span ℂ (Set.range coordinateProjection)) :
    ∃ s : Finset ℕ, ∀ i ∉ s, T (basisVector i) = 0 := by
  classical
  induction hT using Submodule.span_induction with
  | mem T hT =>
      obtain ⟨j, rfl⟩ := hT
      refine ⟨{j}, fun i hi => ?_⟩
      have hij : j ≠ i := by
        simpa [eq_comm] using hi
      simp [projection_apply, basisVector, lp.single_apply, hij]
  | zero => exact ⟨∅, by simp⟩
  | add T U _ _ hT hU =>
      obtain ⟨s, hs⟩ := hT
      obtain ⟨t, ht⟩ := hU
      refine ⟨s ∪ t, fun i hi => ?_⟩
      simp only [Finset.mem_union, not_or] at hi
      simp [hs i hi.1, ht i hi.2]
  | smul a T _ hT =>
      obtain ⟨s, hs⟩ := hT
      exact ⟨s, fun i hi => by simp [hs i hi]⟩

private theorem separating_functional :
    ∃ φ : Operators →L[ℂ] ℂ, (∀ i, φ (coordinateProjection i) = 0) ∧
      φ (ContinuousLinearMap.id ℂ Hilbert) ≠ 0 := by
  let S := Submodule.span ℂ (Set.range coordinateProjection)
  let C := S.topologicalClosure
  let hC : IsClosed (C : Set Operators) := S.isClosed_topologicalClosure
  let : NormedAddCommGroup (Operators ⧸ C) := Submodule.Quotient.normedAddCommGroup C
  let I : Operators := ContinuousLinearMap.id ℂ Hilbert
  have hI : I ∉ C := by
    intro hi
    obtain ⟨T, hT, hnear⟩ := Metric.mem_closure_iff.mp hi 1 zero_lt_one
    obtain ⟨s, hs⟩ := span_kills_tail hT
    obtain ⟨i, hi⟩ := s.exists_notMem
    have hunit : ‖basisVector i‖ = 1 := by
      simp [basisVector, lp.norm_single (by norm_num : (0 : ENNReal) < 2)]
    have hnorm := (I - T).le_opNorm (basisVector i)
    change ‖basisVector i - T (basisVector i)‖ ≤ _ at hnorm
    rw [hs i hi, sub_zero, hunit, mul_one] at hnorm
    exact (not_le_of_gt (by simpa [dist_eq_norm] using hnear)) hnorm
  have hnz : C.mkQL I ≠ 0 := by
    simpa [Submodule.mkQL_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] using hI
  have hnorm : ‖C.mkQL I‖ ≠ 0 := norm_ne_zero_iff.mpr hnz
  obtain ⟨g, _, hg⟩ := exists_dual_vector ℂ (C.mkQL I) hnorm
  refine ⟨g.comp C.mkQL, ?_, ?_⟩
  · intro i
    have hm : coordinateProjection i ∈ C :=
      Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self i))
    have hz : C.mkQL (coordinateProjection i) = 0 := by
      simpa [Submodule.mkQL_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] using hm
    simp [hz]
  · rw [ContinuousLinearMap.comp_apply, hg]
    exact fun hz => hnorm (Complex.ofReal_eq_zero.mp hz)

private theorem scalar_integral (φ : Operators →L[ℂ] ℂ) :
    (∫ i, φ (coordinateProjection i) ∂Measure.count) =
      ∑' i, φ (coordinateProjection i) := by
  simp [integral_countable (scalar_integrable φ)]

theorem OMA.solution : type_of% @OMA.S_mo_380464.main := by
  refine ⟨coordinateProjection, scalar_integrable, ?_⟩
  intro h
  obtain ⟨T, hT⟩ := h Set.univ MeasurableSet.univ
  have heq : T = ContinuousLinearMap.id ℂ Hilbert := by
    apply ContinuousLinearMap.ext
    intro x
    apply lp.ext
    funext j
    let φ : Operators →L[ℂ] ℂ :=
      (lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 j).comp (ContinuousLinearMap.apply ℂ Hilbert x)
    have htest := hT φ
    rw [Measure.restrict_univ, scalar_integral, tsum_eq_single j] at htest
    · change (coordinateProjection j x) j = (T x) j at htest
      simpa [projection_apply, lp.single_apply, Pi.single_apply] using htest.symm
    · intro i hi
      change (coordinateProjection i x) j = 0
      simp [projection_apply, lp.single_apply, Ne.symm hi]
  obtain ⟨φ, hφ, hnonzero⟩ := separating_functional
  have htest := hT φ
  rw [Measure.restrict_univ, scalar_integral, heq] at htest
  apply hnonzero
  simpa [hφ] using htest.symm
