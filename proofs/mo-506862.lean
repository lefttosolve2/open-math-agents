import OMAStatements.S_mo_506862

open MeasureTheory Set Function
open scoped ENNReal

private def rationalDifference : Setoid (Icc (0 : ℝ) 1) where
  r x y := ∃ q : ℚ, (q : ℝ) = (x : ℝ) - y
  iseqv :=
    ⟨fun x => ⟨0, by simp⟩,
      fun ⟨q, hq⟩ => ⟨-q, by push_cast; linarith⟩,
      fun ⟨q, hq⟩ ⟨r, hr⟩ => ⟨q + r, by push_cast; linarith⟩⟩

private lemma exists_nonmeasurable_parameters :
    ∃ N : Set ℝ, N.Nonempty ∧ N ⊆ Icc 0 1 ∧
      ¬ NullMeasurableSet N (volume.restrict (Icc 0 1)) := by
  classical
  let Q := Quotient rationalDifference
  let rep (a : Q) : ℝ := (a.out : Icc (0 : ℝ) 1)
  let N := range rep
  have hNsubset : N ⊆ Icc 0 1 := by
    rintro _ ⟨a, rfl⟩
    exact a.out.property
  let trans (q : ℚ) : Set ℝ := (fun x : ℝ => x + (q : ℝ)) ⁻¹' N
  have htrans (q : ℚ) : volume (trans q) = volume N :=
    measure_preimage_add_right volume _ _
  have hcover : Icc 0 1 ⊆ ⋃ q : ℚ, trans q := by
    intro x hx
    let x' : Icc (0 : ℝ) 1 := ⟨x, hx⟩
    let a : Q := Quotient.mk rationalDifference x'
    obtain ⟨q, hq⟩ := Quotient.mk_out (s := rationalDifference) x'
    refine mem_iUnion.mpr ⟨q, ?_⟩
    exact ⟨a, by change (q : ℝ) = rep a - x at hq; change rep a = x + q; linarith⟩
  have hnonzero : volume N ≠ 0 := by
    intro hz
    have hzero : volume (⋃ q : ℚ, trans q) = 0 :=
      measure_iUnion_null fun q => (htrans q).trans hz
    have hle := measure_mono (μ := volume) hcover
    rw [hzero, Real.volume_Icc] at hle
    norm_num at hle
  have hdisjoint : Pairwise (Disjoint on trans) := by
    intro q r hqr
    refine disjoint_left.mpr fun x hx hy => hqr ?_
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    have heq : a = b := Quotient.out_equiv_out.mp ⟨q - r, by
      change rep a = x + q at ha
      change rep b = x + r at hb
      change ((q - r : ℚ) : ℝ) = rep a - rep b
      push_cast
      linarith⟩
    subst b
    change rep a = x + q at ha
    change rep a = x + r at hb
    exact_mod_cast (show (q : ℝ) = (r : ℝ) by linarith)
  have hNnonempty : N.Nonempty := ⟨rep (Quotient.mk rationalDifference ⟨0, by simp⟩), mem_range_self _⟩
  refine ⟨N, hNnonempty, hNsubset, fun hm => ?_⟩
  have hm' := (nullMeasurableSet_restrict_of_subset hNsubset).mp hm
  let r (n : ℕ) : ℚ := ((n : ℚ) + 1)⁻¹
  have hrinj : Injective r := by
    intro i j hij
    have h := inv_injective hij
    exact_mod_cast (add_right_cancel h : (i : ℚ) = j)
  have hr (n : ℕ) : (r n : ℝ) ∈ Icc 0 1 := by
    change ((((n : ℚ) + 1)⁻¹ : ℚ) : ℝ) ∈ Icc 0 1
    push_cast
    exact ⟨by positivity, inv_le_one_of_one_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg n) : (1 : ℝ) ≤ n + 1)⟩
  have hsub : (⋃ n : ℕ, trans (r n)) ⊆ Icc (-1) 1 := by
    intro x hx
    obtain ⟨n, hn⟩ := mem_iUnion.mp hx
    have ht : x + (r n : ℝ) ∈ Icc 0 1 := hNsubset hn
    exact ⟨by linarith [ht.1, (hr n).2], by linarith [ht.2, (hr n).1]⟩
  have hmeasure : (volume : Measure ℝ) (⋃ n : ℕ, trans (r n)) = ⊤ := by
    rw [measure_iUnion₀ (fun _ _ h => (hdisjoint (hrinj.ne h)).aedisjoint)
      (fun n => hm'.preimage (measurePreserving_add_right volume (r n : ℝ)).quasiMeasurePreserving)]
    simp_rw [htrans]
    exact ENNReal.tsum_const_eq_top_of_ne_zero hnonzero
  have hf := measure_mono (μ := volume) hsub
  rw [hmeasure, Real.volume_Icc] at hf
  norm_num at hf

open OMA.S_mo_506862 Polynomial

private abbrev Sequences := ℕ → ℝ

private def moments (t : ℝ) : Sequences := fun j => t ^ j

private lemma moments_continuous : Continuous moments := continuous_pi fun j => continuous_id.pow j

private lemma mem_moment_span {N : Set ℝ} {t : ℝ} :
    moments t ∈ Submodule.span ℝ (moments '' N) ↔ t ∈ N := by
  classical
  refine ⟨fun h => ?_, fun ht => Submodule.subset_span (mem_image_of_mem moments ht)⟩
  obtain ⟨s, hs, hspan⟩ := Submodule.mem_span_finite_of_mem_span h
  by_contra ht
  let p : ℝ[X] := ∏ w ∈ s, (X - C (w 1))
  let f : Sequences →ₗ[ℝ] ℝ := ∑ j ∈ p.support, p.coeff j • LinearMap.proj j
  have hEval (u : ℝ) : f (moments u) = p.eval u := by
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
    simp [f, moments, smul_eq_mul]
  have hker : Submodule.span ℝ (s : Set Sequences) ≤ LinearMap.ker f := by
    apply Submodule.span_le.mpr
    intro w hw
    obtain ⟨u, hu, rfl⟩ := hs hw
    change f (moments u) = 0
    rw [hEval]
    simp only [p, eval_prod, eval_sub, eval_X, eval_C]
    exact Finset.prod_eq_zero hw (by simp [moments])
  have hzero := (LinearMap.mem_ker.mp (hker hspan))
  rw [hEval] at hzero
  simp only [p, eval_prod, eval_sub, eval_X, eval_C] at hzero
  have hnonzero : (∏ w ∈ s, (t - w 1)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro w hw
    obtain ⟨u, hu, rfl⟩ := hs hw
    simpa [moments] using sub_ne_zero.mpr (ne_of_mem_of_not_mem hu ht).symm
  exact hnonzero hzero

private lemma cylindrical_eval {E : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (f : E →L[ℝ] ℝ) : @Measurable E ℝ (cylindrical E) inferInstance f :=
  measurable_iff_comap_le.mpr (le_iSup (fun g : E →L[ℝ] ℝ =>
    MeasurableSpace.comap g inferInstance) f)

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_506862.main := by
  classical
  obtain ⟨N, hN, hNI, hNnm⟩ := exists_nonmeasurable_parameters
  let K := Submodule.span ℝ (moments '' N)
  let X := Sequences × K
  let : MeasurableSpace X := cylindrical X
  refine ⟨X, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, ?_⟩
  let into (x : X) : Sequences × Sequences := (x.1, x.2)
  let c₁ (i : ℕ) : X →L[ℝ] ℝ :=
    { toFun := fun x => x.1 i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      cont := (continuous_apply i).comp continuous_fst }
  let c₂ (i : ℕ) : X →L[ℝ] ℝ :=
    { toFun := fun x => (x.2 : Sequences) i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      cont := (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd) }
  have hInto : Measurable into :=
    (measurable_pi_lambda _ fun i => cylindrical_eval (c₁ i)).prodMk
      (measurable_pi_lambda _ fun i => cylindrical_eval (c₂ i))
  let curve₁ (t : ℝ) := (moments t, moments t)
  let curve₂ (t : ℝ) := (moments t, -moments t)
  let I := Icc (0 : ℝ) 1
  let A : Set X := into ⁻¹' ((curve₁ '' I) ∪ (curve₂ '' I))
  have hAmeas : MeasurableSet A :=
    hInto ((isCompact_Icc.image (moments_continuous.prodMk moments_continuous)).isClosed.measurableSet.union
      (isCompact_Icc.image (moments_continuous.prodMk moments_continuous.neg)).isClosed.measurableSet)
  let w (t : ℝ) : X := (moments t, 0)
  have hwcont : Continuous w := moments_continuous.prodMk continuous_const
  have hw : Measurable w := by
    apply measurable_iff_le_map.mpr
    apply iSup_le
    intro f
    exact MeasurableSpace.comap_le_iff_le_map.mpr (f.continuous.comp hwcont).measurable.le_map
  let ν := (volume : Measure ℝ).restrict I
  let μ := ν.map w
  have hμfinite : IsFiniteMeasure μ := by
    constructor
    rw [Measure.map_apply hw MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ]
    exact measure_Icc_lt_top
  have hμmap : Measure.QuasiMeasurePreserving w ν μ := ⟨hw, Measure.AbsolutelyContinuous.rfl⟩
  let G : Submodule ℝ X := K.comap (LinearMap.fst ℝ Sequences K)
  have hAG : A ⊆ G := by
    intro x hx
    change into x ∈ (curve₁ '' I) ∪ (curve₂ '' I) at hx
    change x.1 ∈ K
    rcases hx with ⟨t, _, ht⟩ | ⟨t, _, ht⟩
    · have h₁ : moments t = x.1 := congrArg Prod.fst ht
      have h₂ : moments t = (x.2 : Sequences) := congrArg Prod.snd ht
      rw [← h₁, h₂]
      exact x.2.property
    · have h₁ : moments t = x.1 := congrArg Prod.fst ht
      have h₂ : -moments t = (x.2 : Sequences) := congrArg Prod.snd ht
      rw [← h₁, ← neg_neg (moments t), h₂]
      exact K.neg_mem x.2.property
  let plus (t : ℝ) (ht : t ∈ N) : X :=
    (moments t, ⟨moments t, mem_moment_span.mpr ht⟩)
  let minus (t : ℝ) (ht : t ∈ N) : X :=
    (moments t, -⟨moments t, mem_moment_span.mpr ht⟩)
  have hplus (t : ℝ) (ht : t ∈ N) : plus t ht ∈ A := Or.inl ⟨t, hNI ht, rfl⟩
  have hminus (t : ℝ) (ht : t ∈ N) : minus t ht ∈ A := Or.inr ⟨t, hNI ht, rfl⟩
  have havg (t : ℝ) (ht : t ∈ N) :
      (1 / 2 : ℝ) • plus t ht + (1 / 2 : ℝ) • minus t ht = w t := by
    apply Prod.ext
    · funext j
      change (1 / 2 : ℝ) * moments t j + (1 / 2 : ℝ) * moments t j = moments t j
      ring
    · apply Subtype.ext
      funext j
      change (1 / 2 : ℝ) * moments t j + (1 / 2 : ℝ) * (-moments t j) = 0
      ring
  have hAne : A.Nonempty := by
    obtain ⟨t, ht⟩ := hN
    exact ⟨plus t ht, hplus t ht⟩
  have hNonmeas (B : Set X) (hBG : B ⊆ G) (hNB : ∀ t ∈ N, w t ∈ B) :
      ¬ NullMeasurableSet B μ := by
    intro hB
    apply hNnm
    have hpre : w ⁻¹' B = N := by
      ext t
      exact ⟨fun ht => mem_moment_span.mp (hBG ht), hNB t⟩
    rw [← hpre]
    exact hB.preimage hμmap
  refine ⟨μ, A, hμfinite, hAmeas, hAne, ?_, ?_, ?_⟩
  · refine hNonmeas _ (convexHull_min hAG G.convex) fun t ht => ?_
    rw [← havg t ht]
    exact (convex_convexHull ℝ A) (subset_convexHull ℝ A (hplus t ht))
      (subset_convexHull ℝ A (hminus t ht)) (by norm_num) (by norm_num) (by norm_num)
  · refine hNonmeas _ ?_ fun t ht => ?_
    · rintro x ⟨n, c, y, hy, _, rfl⟩
      exact G.sum_mem fun i _ => G.smul_mem _ (hAG (hy i))
    · refine ⟨2, fun _ => 1 / 2, ![plus t ht, minus t ht], ?_, ?_, ?_⟩
      · intro i
        fin_cases i
        · exact hplus t ht
        · exact hminus t ht
      · norm_num [Fin.sum_univ_two]
      · simpa [Fin.sum_univ_two] using havg t ht
  · refine hNonmeas _ (Submodule.span_le.mpr hAG) fun t ht => ?_
    rw [← havg t ht]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (hplus t ht)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (hminus t ht)))
