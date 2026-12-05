import OMAStatements.S_mo_435446

namespace OMA.P_mo_435446

open OMA.S_mo_435446 EMetric Metric Filter Set Topology

theorem solution : type_of% @OMA.S_mo_435446.main := by
  constructor
  · intro E _ _ A T L hA hLip hsub
    dsimp only [nonconvexity]
    rw [hausdorffEDist]
    apply sup_le
    · refine iSup₂_le fun y hy => ?_
      obtain ⟨x, hx, rfl⟩ := hsub hy
      have hlip_inf : Metric.infEDist (T x) (T '' A) ≤ (L : ENNReal) * Metric.infEDist x A := by
        by_cases hL0 : L = 0
        · obtain ⟨a, ha⟩ := hA
          have hdist0 : edist (T x) (T a) = 0 := by
            have := hLip x a
            rw [hL0, ENNReal.coe_zero, zero_mul] at this
            exact le_antisymm this bot_le
          have hmem : T x ∈ T '' A := by
            rw [edist_eq_zero.mp hdist0]
            exact ⟨a, ha, rfl⟩
          rw [Metric.infEDist_zero_of_mem hmem]
          exact bot_le
        · rw [Metric.infEDist, Metric.infEDist,
            ENNReal.mul_iInf_of_ne (ENNReal.coe_ne_zero.mpr hL0) ENNReal.coe_ne_top]
          refine le_iInf fun a => ?_
          rw [ENNReal.mul_iInf_of_ne (ENNReal.coe_ne_zero.mpr hL0) ENNReal.coe_ne_top]
          refine le_iInf fun ha => ?_
          exact (iInf₂_le (T a) ⟨a, ha, rfl⟩).trans (hLip x a)
      have hinf_h : Metric.infEDist x A ≤ hausdorffEDist (closure (convexHull ℝ A)) A := by
        rw [hausdorffEDist]
        exact le_trans (le_biSup (fun z => Metric.infEDist z A) hx) le_sup_left
      exact hlip_inf.trans (mul_le_mul_of_nonneg_left hinf_h bot_le)
    · refine iSup₂_le fun y hy => ?_
      have hy' : y ∈ closure (convexHull ℝ (T '' A)) :=
        subset_closure (subset_convexHull ℝ (T '' A) hy)
      rw [Metric.infEDist_zero_of_mem hy']
      exact bot_le
  · let C : Set ℝ := Set.univ
    let T : ℝ → ℝ := id
    let X : ℕ → Set ℝ := fun n => {0} ∪ Set.range (fun k : ℕ => ((1 / 2 : ℝ) ^ (n + k)))
    refine ⟨C, T, X, fun _ _ => trivial, ?_, ?_, ?_⟩
    · intro m n hmn x hx
      have hmn' : m ≤ n := hmn
      rcases hx with rfl | ⟨k, rfl⟩
      · exact Or.inl rfl
      · refine Or.inr ⟨k + (n - m), ?_⟩
        dsimp only
        have hexp : m + (k + (n - m)) = n + k := by omega
        rw [hexp]
    · intro n
      refine ⟨subset_univ _, ?_, ?_, fun _ hx => hx⟩
      · -- IsClosed (X n)
        rw [← isSeqClosed_iff_isClosed]
        intro u y hu hlim
        by_cases h0 : ∀ᶠ m in atTop, u m = 0
        · have hy0 : y = 0 := tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (h0.mono fun _ h => h.symm))
          exact Or.inl hy0
        · by_cases hy0 : y = 0
          · exact Or.inl hy0
          · -- Since y ≠ 0, u m must eventually lie in a finite subset of the range
            have hy_pos : 0 < |y| := abs_pos.mpr hy0
            have hhalf : ∀ᶠ m in atTop, |y| / 2 < |u m| := by
              have hnorm := hlim.abs
              exact hnorm.eventually (Ioi_mem_nhds (by linarith))
            -- Pick K so (1/2)^(n + K) ≤ |y| / 2
            have htend0 : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ (n + k)) atTop (𝓝 0) := by
              have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
                (by norm_num)).comp (tendsto_add_atTop_nat n)
              exact h.congr fun k => by simp only [Function.comp_apply, add_comm]
            obtain ⟨K, hK⟩ := (htend0.eventually (Iio_mem_nhds (half_pos hy_pos))).exists_forall_of_atTop
            let S : Finset ℝ := (Finset.range K).image (fun k => (1 / 2 : ℝ) ^ (n + k))
            have hmemS : ∀ᶠ m in atTop, u m ∈ (S : Set ℝ) := by
              filter_upwards [hhalf] with m hm
              rcases hu m with hzero | ⟨k, hk⟩
              · rw [hzero, abs_zero] at hm
                linarith
              · by_cases hkK : k < K
                · exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hkK, hk⟩)
                · have hle : K ≤ k := Nat.le_of_not_lt hkK
                  have hlt : (1 / 2 : ℝ) ^ (n + k) < |y| / 2 := hK k hle
                  have hpos : 0 ≤ (1 / 2 : ℝ) ^ (n + k) := by positivity
                  rw [← hk, abs_of_nonneg hpos] at hm
                  linarith
            have hyS : y ∈ (S : Set ℝ) :=
              S.finite_toSet.isClosed.mem_of_tendsto hlim hmemS
            obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hyS)
            exact Or.inr ⟨k, rfl⟩
      · -- ¬ Convex ℝ (X n)
        intro hconv
        have h0 : (1 / 2 : ℝ) ^ (n + 1) ∈ X n := Or.inr ⟨1, rfl⟩
        have h1 : (1 / 2 : ℝ) ^ n ∈ X n := Or.inr ⟨0, by simp⟩
        have hmid : (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (n + 1) + (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n ∈ X n :=
          hconv h0 h1 (by norm_num) (by norm_num) (by norm_num)
        have hval : (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (n + 1) + (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n =
            (3 / 4 : ℝ) * (1 / 2 : ℝ) ^ n := by ring
        rw [hval] at hmid
        have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
        rcases hmid with hzero | ⟨k, hk⟩
        · have : (3 / 4 : ℝ) * (1 / 2 : ℝ) ^ n = 0 := hzero
          linarith
        · rcases k with _ | k
          · simp only [add_zero] at hk
            linarith
          · have hle : (1 / 2 : ℝ) ^ (n + (k + 1)) ≤ (1 / 2 : ℝ) ^ (n + 1) :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
            have hhalf_eq : (1 / 2 : ℝ) ^ (n + 1) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := by
              rw [pow_succ]; ring
            linarith
    · -- Tendsto (fun n => nonconvexity (X n)) atTop (𝓝 0)
      have hbound : ∀ n : ℕ, nonconvexity (X n) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := by
        intro n
        dsimp only [nonconvexity]
        have hsub : closure (convexHull ℝ (X n)) ⊆ Icc (0 : ℝ) ((1 / 2 : ℝ) ^ n) := by
          refine closure_minimal (convexHull_min ?_ (convex_Icc _ _)) isClosed_Icc
          intro x hx
          rcases hx with rfl | ⟨k, rfl⟩
          · exact ⟨le_rfl, by positivity⟩
          · exact ⟨by positivity, pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_right n k)⟩
        rw [hausdorffEDist]
        apply sup_le
        · refine iSup₂_le fun x hx => ?_
          have hmem := hsub hx
          calc Metric.infEDist x (X n) ≤ edist x 0 := Metric.infEDist_le_edist_of_mem (Or.inl rfl)
            _ = ENNReal.ofReal |x - 0| := by rw [edist_dist, Real.dist_eq]
            _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := by
                apply ENNReal.ofReal_le_ofReal
                rw [sub_zero, abs_of_nonneg hmem.1]
                exact hmem.2
        · refine iSup₂_le fun x hx => ?_
          rw [Metric.infEDist_zero_of_mem (subset_closure (subset_convexHull ℝ (X n) hx))]
          exact bot_le
      have htend : Tendsto (fun n : ℕ => ENNReal.ofReal ((1 / 2 : ℝ) ^ n)) atTop (𝓝 0) := by
        have h := (ENNReal.continuous_ofReal.tendsto 0).comp
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
        rw [ENNReal.ofReal_zero] at h
        exact h
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend
        (fun _ => bot_le) hbound

end OMA.P_mo_435446

theorem OMA.solution : type_of% @OMA.S_mo_435446.main :=
  OMA.P_mo_435446.solution
