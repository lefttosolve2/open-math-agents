import OMAStatements.S_mo_206710

namespace OMA.P_mo_206710

open OMA.S_mo_206710 MeasureTheory ProbabilityTheory
open scoped NNReal

theorem solution : ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (n m : ℕ) (X : Fin n → Fin m → Ω → ℝ),
    (∀ i j, P.map (X i j) = gaussianReal 0 1) →
    iIndepFun (fun p : Fin n × Fin m => X p.1 p.2) P →
    ∀ (v : Fin m → ℝ) (ε δ : ℝ), 0 < ε → 0 < δ →
      Real.sqrt (∑ j, v j ^ 2) ≤ ε →
      P.real {ω | δ ≤ Real.sqrt (∑ i, (∑ j, X i j ω * v j) ^ 2)} ≤
        2 * n * Real.exp (-δ ^ 2 / (2 * n * ε ^ 2)) := by
  intro Ω _ P _ n m X hgauss hindep v ε δ hε hδ hv
  by_cases hn0 : n = 0
  · subst hn0
    have hempty : {ω : Ω | δ ≤ Real.sqrt (∑ i : Fin 0, (∑ j : Fin m, X i j ω * v j) ^ 2)} = ∅ := by
      ext ω
      simp only [Finset.univ_eq_empty, Finset.sum_empty, Real.sqrt_zero, Set.mem_ofPred_eq,
        Set.mem_empty_iff_false, iff_false, not_le]
      exact hδ
    rw [hempty, measureReal_empty]
    simp
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
  have hsubG_X : ∀ i j, HasSubgaussianMGF (X i j) 1 P := by
    intro i j
    have hmeas : AEMeasurable (X i j) P := by
      by_contra hnm
      have h0 : P.map (X i j) = 0 := Measure.map_of_not_aemeasurable hnm
      rw [hgauss i j] at h0
      have h1 : (gaussianReal 0 1) Set.univ = 1 := measure_univ
      rw [h0] at h1
      simp at h1
    rw [← HasSubgaussianMGF.id_map_iff hmeas, hgauss i j]
    refine ⟨fun t => integrable_exp_mul_gaussianReal t, fun t => ?_⟩
    rw [mgf_id_gaussianReal]
    simp
  let c : ℝ≥0 := ⟨∑ j : Fin m, v j ^ 2, Finset.sum_nonneg fun j _ => sq_nonneg (v j)⟩
  have hc_le : (c : ℝ) ≤ ε ^ 2 := by
    have h1 : Real.sqrt (∑ j : Fin m, v j ^ 2) ^ 2 ≤ ε ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) hv 2
    rwa [Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg (v j))] at h1
  let Y : Fin n → Ω → ℝ := fun i ω => ∑ j : Fin m, X i j ω * v j
  have hsubG_Y : ∀ i : Fin n, HasSubgaussianMGF (Y i) c P := by
    intro i
    have hind_row : iIndepFun (fun j : Fin m => fun ω => v j * X i j ω) P := by
      have h1 : iIndepFun (fun j : Fin m => X i j) P :=
        hindep.precomp (g := fun j : Fin m => (i, j)) (fun _ _ h => (Prod.mk.inj h).2)
      exact h1.comp (fun j x => v j * x) (fun j => measurable_const.mul measurable_id)
    let cj : Fin m → ℝ≥0 := fun j => ⟨v j ^ 2, sq_nonneg (v j)⟩
    have hterm : ∀ j ∈ (Finset.univ : Finset (Fin m)),
        HasSubgaussianMGF (fun ω => v j * X i j ω) (cj j) P := by
      intro j _
      have h := (hsubG_X i j).const_mul (v j)
      exact (show (⟨v j ^ 2, _⟩ : ℝ≥0) * 1 = cj j from Subtype.ext (by simp [cj])) ▸ h
    have hsum := HasSubgaussianMGF.sum_of_iIndepFun hind_row hterm
    have hceq : (∑ j : Fin m, cj j) = c := by
      apply NNReal.eq
      rw [NNReal.coe_sum]
      rfl
    have hsum' : HasSubgaussianMGF (fun ω => ∑ j : Fin m, v j * X i j ω) c P := by
      exact hceq ▸ hsum
    exact hsum'.congr (Filter.EventuallyEq.of_eq (funext fun ω => Finset.sum_congr rfl fun j _ => mul_comm _ _))
  let t : ℝ := δ / Real.sqrt (n : ℝ)
  have ht_pos : 0 < t := div_pos hδ (Real.sqrt_pos.mpr hn_pos)
  have hsub_ev : {ω : Ω | δ ≤ Real.sqrt (∑ i : Fin n, (Y i ω) ^ 2)} ⊆
      ⋃ i : Fin n, ({ω : Ω | t ≤ Y i ω} ∪ {ω : Ω | t ≤ -Y i ω}) := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω
    have hsq : δ ^ 2 ≤ ∑ i : Fin n, (Y i ω) ^ 2 := by
      have h1 := pow_le_pow_left₀ hδ.le hω 2
      rwa [Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)] at h1
    have hex : ∃ i : Fin n, δ ^ 2 / (n : ℝ) ≤ (Y i ω) ^ 2 := by
      by_contra hall
      push Not at hall
      have hlt : ∑ i : Fin n, (Y i ω) ^ 2 < ∑ _i : Fin n, (δ ^ 2 / (n : ℝ)) :=
        Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hn0⟩⟩)
          (fun i _ => hall i)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_div_cancel₀ _ hn_pos.ne'] at hlt
      linarith
    obtain ⟨i, hi⟩ := hex
    refine Set.mem_iUnion.mpr ⟨i, ?_⟩
    have ht2 : t ^ 2 = δ ^ 2 / (n : ℝ) := by
      dsimp only [t]
      rw [div_pow, Real.sq_sqrt hn_pos.le]
    have habs : t ≤ |Y i ω| := by
      have h1 : t ^ 2 ≤ |Y i ω| ^ 2 := by rw [sq_abs, ht2]; exact hi
      nlinarith [abs_nonneg (Y i ω), ht_pos]
    rcases le_or_gt 0 (Y i ω) with hnn | hneg
    · left; rwa [abs_of_nonneg hnn] at habs
    · right; rwa [abs_of_neg hneg] at habs
  have htail_i : ∀ i : Fin n,
      P.real ({ω : Ω | t ≤ Y i ω} ∪ {ω : Ω | t ≤ -Y i ω}) ≤
        2 * Real.exp (-δ ^ 2 / (2 * (n : ℝ) * ε ^ 2)) := by
    intro i
    by_cases hc0 : (c : ℝ) = 0
    · have hc0' : c = 0 := NNReal.coe_eq_zero.mp hc0
      have hY0 : Y i =ᵐ[P] 0 := (hc0' ▸ hsubG_Y i).ae_eq_zero_of_hasSubgaussianMGF_zero
      have hnull : P ({ω : Ω | t ≤ Y i ω} ∪ {ω : Ω | t ≤ -Y i ω}) = 0 := by
        refine measure_mono_null (fun ω hω => ?_) hY0
        intro h0
        rcases hω with h1 | h2
        · have h1' : t ≤ 0 := by
            have hy0 : Y i ω = 0 := h0
            have ht_le : t ≤ Y i ω := h1
            linarith
          linarith
        · have h2' : t ≤ 0 := by
            have hy0 : Y i ω = 0 := h0
            have ht_le : t ≤ -Y i ω := h2
            linarith
          linarith
      rw [Measure.real, hnull, ENNReal.toReal_zero]
      positivity
    · have hc_pos : 0 < (c : ℝ) := lt_of_le_of_ne c.2 (Ne.symm hc0)
      have hpos_tail := (hsubG_Y i).measure_ge_le ht_pos.le
      have hneg_tail := (hsubG_Y i).neg.measure_ge_le ht_pos.le
      have hexp_le : Real.exp (-t ^ 2 / (2 * (c : ℝ))) ≤
          Real.exp (-δ ^ 2 / (2 * (n : ℝ) * ε ^ 2)) := by
        apply Real.exp_le_exp.mpr
        have ht2 : t ^ 2 = δ ^ 2 / (n : ℝ) := by dsimp only [t]; rw [div_pow, Real.sq_sqrt hn_pos.le]
        rw [ht2, neg_div, neg_div, neg_le_neg_iff]
        rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have hpos : 0 < δ ^ 2 * (n : ℝ) := mul_pos (sq_pos_of_pos hδ) hn_pos
        nlinarith [hc_le, hpos]
      calc P.real ({ω : Ω | t ≤ Y i ω} ∪ {ω : Ω | t ≤ -Y i ω})
          ≤ P.real {ω : Ω | t ≤ Y i ω} + P.real {ω : Ω | t ≤ -Y i ω} :=
            measureReal_union_le _ _
        _ ≤ Real.exp (-t ^ 2 / (2 * (c : ℝ))) + Real.exp (-t ^ 2 / (2 * (c : ℝ))) :=
            add_le_add hpos_tail hneg_tail
        _ ≤ 2 * Real.exp (-δ ^ 2 / (2 * (n : ℝ) * ε ^ 2)) := by linarith
  calc P.real {ω : Ω | δ ≤ Real.sqrt (∑ i : Fin n, (Y i ω) ^ 2)}
      ≤ P.real (⋃ i : Fin n, ({ω : Ω | t ≤ Y i ω} ∪ {ω : Ω | t ≤ -Y i ω})) :=
        measureReal_mono hsub_ev
    _ ≤ ∑ i : Fin n, P.real ({ω : Ω | t ≤ Y i ω} ∪ {ω : Ω | t ≤ -Y i ω}) :=
        measureReal_iUnion_fintype_le _
    _ ≤ ∑ _i : Fin n, (2 * Real.exp (-δ ^ 2 / (2 * (n : ℝ) * ε ^ 2))) :=
        Finset.sum_le_sum fun i _ => htail_i i
    _ = 2 * (n : ℝ) * Real.exp (-δ ^ 2 / (2 * (n : ℝ) * ε ^ 2)) := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring

end OMA.P_mo_206710

theorem OMA.solution : type_of% @OMA.S_mo_206710.main := OMA.P_mo_206710.solution
