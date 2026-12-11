import OMAStatements.S_mo_401313

open OMA.S_mo_401313 MeasureTheory Filter

theorem OMA.solution : type_of% @OMA.S_mo_401313.main := by
  intro Ω _ μ _ a b hb hab t ht hgap u v
  dsimp only
  set q : ℝ := t ^ 2 / (‖a‖ ^ 2 + ‖b‖ ^ 2) with hq_def
  have ha_pos : 0 < ‖a‖ := lt_of_le_of_lt (norm_nonneg b) hab
  have hdenom_pos : 0 < ‖a‖ ^ 2 + ‖b‖ ^ 2 := by positivity
  have hq_pos : 0 < q := by positivity
  have hfrac_zero : ∀ n ω, fraction a b (u n ω) (v n ω) t = 0 := by
    intro n ω
    dsimp only [fraction]
    set A : Module.End ℂ (E n) :=
      a • (u n ω).toLinearEquiv.toLinearMap + b • (v n ω).toLinearEquiv.toLinearMap
    have hfilt : A.charpoly.roots.filter (fun z => ‖z‖ < t) = 0 := by
      rw [Multiset.filter_eq_nil]
      intro z hz
      push Not
      have hroot : A.charpoly.IsRoot z := (Polynomial.mem_roots A.charpoly_monic.ne_zero).mp hz
      have heig : A.HasEigenvalue z := (Module.End.hasEigenvalue_iff_isRoot_charpoly A z).mpr hroot
      obtain ⟨x, hx⟩ := heig.exists_hasEigenvector
      have hAx : A x = z • x := hx.apply_eq_smul
      have hx_ne : x ≠ 0 := hx.2
      have hx_norm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
      have h1 : ‖a‖ * ‖x‖ - ‖b‖ * ‖x‖ ≤ ‖z‖ * ‖x‖ := by
        calc ‖a‖ * ‖x‖ - ‖b‖ * ‖x‖
            = ‖a • (u n ω) x‖ - ‖b • (v n ω) x‖ := by
              rw [norm_smul, norm_smul, (u n ω).norm_map, (v n ω).norm_map]
          _ ≤ ‖a • (u n ω) x + b • (v n ω) x‖ := by
              have htri := norm_sub_le (a • (u n ω) x + b • (v n ω) x) (b • (v n ω) x)
              rw [add_sub_cancel_right] at htri
              linarith
          _ = ‖A x‖ := rfl
          _ = ‖z • x‖ := by rw [hAx]
          _ = ‖z‖ * ‖x‖ := norm_smul z x
      have h2 : ‖a‖ - ‖b‖ ≤ ‖z‖ := by nlinarith
      linarith
    rw [hfilt]
    simp
  have hmeas : ∀ n, μ {ω | q / 2 < |fraction a b (u n ω) (v n ω) t - q|} = 1 := by
    intro n
    have hset : {ω | q / 2 < |fraction a b (u n ω) (v n ω) t - q|} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, hfrac_zero n ω, zero_sub, abs_neg,
        abs_of_pos hq_pos]
      linarith
    rw [hset, measure_univ]
  intro htend
  have htend1 : Tendsto (fun n => μ {ω | q / 2 < |fraction a b (u n ω) (v n ω) t - q|}) atTop (nhds 1) := by
    simpa only [hmeas] using tendsto_const_nhds
  have h10 : (1 : ENNReal) = 0 := tendsto_nhds_unique htend1 htend
  exact one_ne_zero h10
