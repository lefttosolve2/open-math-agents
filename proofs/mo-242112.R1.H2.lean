import OMAReductions.R_mo_242112_R1

open MeasureTheory Filter Topology

theorem OMA.solution : OMA.R_mo_242112_R1.H2 := by
  intro n hn μ hprob hatom hnorm p hp happrox
  let M := (2 * n - 2) + 1
  -- Extract approximate solutions for ε = 1 / (k + 1)
  have hseq : ∀ k : ℕ, ∃ c : Fin (M + 1) → ℝ, ∃ owner : Fin M → Fin n,
      Monotone c ∧ c 0 = 0 ∧ c (Fin.last M) = 1 ∧
        ∀ i : Fin n,
          ENNReal.ofReal ((p i : ℝ) / (∑ j : Fin n, (p j : ℝ))) ≤
            μ i (⋃ j ∈ {j : Fin M | owner j = i}, Set.Icc (c j.castSucc) (c j.succ)) +
              ENNReal.ofReal (1 / ((k : ℝ) + 1)) :=
    fun k => happrox (1 / ((k : ℝ) + 1)) (by positivity)
  choose cSeq ownerSeq hmono hfirst hlast hfair using hseq
  -- Finite pigeonhole on ownerSeq : ℕ → (Fin M → Fin n)
  obtain ⟨owner, hinf⟩ := Finite.exists_infinite_fiber ownerSeq
  have hinf' : {k | ownerSeq k = owner}.Infinite := Set.infinite_coe_iff.mp hinf
  let φ : ℕ → ℕ := Nat.nth (fun k => ownerSeq k = owner)
  have hφ_strict : StrictMono φ := Nat.nth_strictMono hinf'
  have hφ_mem : ∀ m : ℕ, ownerSeq (φ m) = owner := fun m => Nat.nth_mem_of_infinite hinf' m
  -- Compactness of [0, 1]^(M+1)
  have hmem_pi : ∀ m : ℕ, cSeq (φ m) ∈ Set.pi Set.univ (fun _ : Fin (M + 1) => Set.Icc (0 : ℝ) 1) := by
    intro m t _
    refine ⟨?_, ?_⟩
    · rw [← hfirst (φ m)]
      exact hmono (φ m) (Fin.zero_le t)
    · rw [← hlast (φ m)]
      exact hmono (φ m) (Fin.le_last t)
  have hcomp : IsCompact (Set.pi Set.univ (fun _ : Fin (M + 1) => Set.Icc (0 : ℝ) 1)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨c, _, ψ, hψ_strict, hψ_tendsto⟩ := hcomp.tendsto_subseq hmem_pi
  have hc_pt : ∀ t : Fin (M + 1), Tendsto (fun m => cSeq (φ (ψ m)) t) atTop (𝓝 (c t)) :=
    fun t => (tendsto_pi_nhds.mp hψ_tendsto) t
  have hc_mono : Monotone c := by
    intro s t hst
    exact le_of_tendsto_of_tendsto (hc_pt s) (hc_pt t)
      (Eventually.of_forall fun m => hmono (φ (ψ m)) hst)
  have hc_first : c 0 = 0 := by
    have h0 : Tendsto (fun m => cSeq (φ (ψ m)) 0) atTop (𝓝 (0 : ℝ)) := by
      simp_rw [hfirst]; exact tendsto_const_nhds
    exact tendsto_nhds_unique (hc_pt 0) h0
  have hc_last : c (Fin.last M) = 1 := by
    have h1 : Tendsto (fun m => cSeq (φ (ψ m)) (Fin.last M)) atTop (𝓝 (1 : ℝ)) := by
      simp_rw [hlast]; exact tendsto_const_nhds
    exact tendsto_nhds_unique (hc_pt (Fin.last M)) h1
  refine ⟨c, owner, hc_mono, hc_first, hc_last, fun i => ?_⟩
  haveI : IsProbabilityMeasure (μ i) := hprob i
  let target := ENNReal.ofReal ((p i : ℝ) / (∑ j : Fin n, (p j : ℝ)))
  let A : ℕ → Set ℝ := fun r =>
    ⋃ j ∈ {j : Fin M | owner j = i},
      Set.Icc (c j.castSucc - 1 / ((r : ℝ) + 1)) (c j.succ + 1 / ((r : ℝ) + 1))
  -- Step 1: For every r : ℕ, target ≤ μ i (A r)
  have hle_A : ∀ r : ℕ, target ≤ μ i (A r) := by
    intro r
    have hδ_pos : (0 : ℝ) < 1 / ((r : ℝ) + 1) := by positivity
    have hev_t : ∀ t : Fin (M + 1), ∀ᶠ m in atTop, |cSeq (φ (ψ m)) t - c t| < 1 / ((r : ℝ) + 1) := by
      intro t
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hc_pt t) _ hδ_pos
      exact Filter.eventually_atTop.mpr ⟨N, fun m hm => by simpa [Real.dist_eq] using hN m hm⟩
    have hev_all : ∀ᶠ m in atTop, ∀ t : Fin (M + 1), |cSeq (φ (ψ m)) t - c t| < 1 / ((r : ℝ) + 1) :=
      eventually_all.mpr hev_t
    have hev_le : ∀ᶠ m in atTop, target ≤ μ i (A r) + ENNReal.ofReal (1 / ((φ (ψ m) : ℝ) + 1)) := by
      refine hev_all.mono fun m hm => ?_
      have hfair_m := hfair (φ (ψ m)) i
      rw [hφ_mem (ψ m)] at hfair_m
      refine le_trans hfair_m (add_le_add (measure_mono ?_) le_rfl)
      refine Set.iUnion₂_mono fun j _ => ?_
      intro x hx
      have h1 := (abs_lt.mp (hm j.castSucc)).1
      have h2 := (abs_lt.mp (hm j.succ)).2
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hε_tendsto : Tendsto (fun m => ENNReal.ofReal (1 / ((φ (ψ m) : ℝ) + 1))) atTop (𝓝 0) := by
      have hcomp_strict : StrictMono (φ ∘ ψ) := hφ_strict.comp hψ_strict
      have hnat_top : Tendsto (fun m => ((φ (ψ m) : ℝ) + 1)) atTop atTop :=
        (tendsto_natCast_atTop_atTop.comp hcomp_strict.tendsto_atTop).atTop_add tendsto_const_nhds
      have hreal0 : Tendsto (fun m => (1 : ℝ) / ((φ (ψ m) : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hnat_top
      rw [← ENNReal.ofReal_zero]
      exact (ENNReal.continuous_ofReal.tendsto 0).comp hreal0
    have hrhs_tendsto : Tendsto (fun m => μ i (A r) + ENNReal.ofReal (1 / ((φ (ψ m) : ℝ) + 1)))
        atTop (𝓝 (μ i (A r))) := by
      simpa using tendsto_const_nhds.add hε_tendsto
    exact ge_of_tendsto hrhs_tendsto hev_le
  -- Step 2: ⋂ r, A r = ⋃ j ∈ {j | owner j = i}, Icc (c j.castSucc) (c j.succ)
  have hiInter_eq : (⋂ r : ℕ, A r) =
      ⋃ j ∈ {j : Fin M | owner j = i}, Set.Icc (c j.castSucc) (c j.succ) := by
    apply Set.Subset.antisymm
    · intro x hx
      rw [Set.mem_iInter] at hx
      have hex : ∀ r : ℕ, ∃ j : Fin M, owner j = i ∧
          x ∈ Set.Icc (c j.castSucc - 1 / ((r : ℝ) + 1)) (c j.succ + 1 / ((r : ℝ) + 1)) := by
        intro r
        rcases Set.mem_iUnion₂.mp (hx r) with ⟨j, hj, hmem⟩
        exact ⟨j, hj, hmem⟩
      choose jSeq hj_own hj_mem using hex
      obtain ⟨j, hj_inf⟩ := Finite.exists_infinite_fiber jSeq
      have hj_inf' : {r | jSeq r = j}.Infinite := Set.infinite_coe_iff.mp hj_inf
      have hj_owner : owner j = i := by
        obtain ⟨r, hr⟩ := hj_inf'.nonempty
        rw [← hr]; exact hj_own r
      refine Set.mem_iUnion₂.mpr ⟨j, hj_owner, ?_, ?_⟩
      · apply le_of_forall_pos_le_add
        intro δ hδ
        obtain ⟨r, hr_gt⟩ := exists_nat_gt (1 / δ)
        obtain ⟨r', hr'_mem, hr'_ge⟩ := hj_inf'.exists_gt r
        have hmem := hj_mem r'
        rw [hr'_mem] at hmem
        have hinv : 1 / ((r' : ℝ) + 1) < δ := by
          have hr'_pos : (0 : ℝ) < (r' : ℝ) + 1 := by positivity
          rw [div_lt_iff₀ hr'_pos]
          have h1 : 1 / δ < (r' : ℝ) + 1 := by
            have : (r : ℝ) < (r' : ℝ) := by exact_mod_cast hr'_ge
            linarith
          have := (div_lt_iff₀ hδ).mp h1
          linarith
        linarith [hmem.1]
      · apply le_of_forall_pos_le_add
        intro δ hδ
        obtain ⟨r, hr_gt⟩ := exists_nat_gt (1 / δ)
        obtain ⟨r', hr'_mem, hr'_ge⟩ := hj_inf'.exists_gt r
        have hmem := hj_mem r'
        rw [hr'_mem] at hmem
        have hinv : 1 / ((r' : ℝ) + 1) < δ := by
          have hr'_pos : (0 : ℝ) < (r' : ℝ) + 1 := by positivity
          rw [div_lt_iff₀ hr'_pos]
          have h1 : 1 / δ < (r' : ℝ) + 1 := by
            have : (r : ℝ) < (r' : ℝ) := by exact_mod_cast hr'_ge
            linarith
          have := (div_lt_iff₀ hδ).mp h1
          linarith
        linarith [hmem.2]
    · intro x hx
      rw [Set.mem_iInter]
      intro r
      rcases Set.mem_iUnion₂.mp hx with ⟨j, hj, hx_mem⟩
      refine Set.mem_iUnion₂.mpr ⟨j, hj, ?_, ?_⟩
      · have : (0 : ℝ) ≤ 1 / ((r : ℝ) + 1) := by positivity
        linarith [hx_mem.1]
      · have : (0 : ℝ) ≤ 1 / ((r : ℝ) + 1) := by positivity
        linarith [hx_mem.2]
  -- Step 3: Continuity of measure from above
  have hA_meas : ∀ r : ℕ, NullMeasurableSet (A r) (μ i) := fun r =>
    (MeasurableSet.biUnion (Set.to_countable _) fun _ _ => measurableSet_Icc).nullMeasurableSet
  have hA_anti : Antitone A := by
    intro r₁ r₂ hr
    refine Set.iUnion₂_mono fun j _ => Set.Icc_subset_Icc ?_ ?_
    · have : 1 / ((r₂ : ℝ) + 1) ≤ 1 / ((r₁ : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by gcongr)
      linarith
    · have : 1 / ((r₂ : ℝ) + 1) ≤ 1 / ((r₁ : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by gcongr)
      linarith
  have hA_fin : ∃ r, μ i (A r) ≠ ⊤ := ⟨0, measure_ne_top (μ i) (A 0)⟩
  have hlim := tendsto_measure_iInter_atTop hA_meas hA_anti hA_fin
  rw [hiInter_eq] at hlim
  exact ge_of_tendsto hlim (Eventually.of_forall hle_A)
