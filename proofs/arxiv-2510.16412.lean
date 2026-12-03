import OMAStatements.S_arxiv_2510_16412

open MeasureTheory Filter OMA.S_arxiv_2510_16412

private lemma convexOn_max_zero {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ici 0) f) :
    ConvexOn ℝ (Set.Ici 0) (fun t => max (f t) 0) := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  refine max_le ?_ (by positivity)
  have h1 : f (a * x + b * y) ≤ a * f x + b * f y := by
    simpa only [smul_eq_mul] using hf.2 hx hy ha hb hab
  have h2 : a * f x ≤ a * max (f x) 0 := mul_le_mul_of_nonneg_left (le_max_left _ _) ha
  have h3 : b * f y ≤ b * max (f y) 0 := mul_le_mul_of_nonneg_left (le_max_left _ _) hb
  linarith

private lemma young_nonneg {h : ℝ → ℝ} (hh : IsYoung h) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ h t := by
  rw [← hh.2.2.1]
  exact hh.2.1 (Set.mem_Ici.mpr le_rfl) ht ht

private lemma young_tendsto_atTop {h : ℝ → ℝ} (hh : IsYoung h) :
    Tendsto h atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro M
  obtain ⟨S, hS⟩ := tendsto_atTop_atTop.mp hh.2.2.2 (max M 1)
  refine ⟨max S 1, fun s hs => ?_⟩
  have hs1 : 1 ≤ s := le_trans (le_max_right S 1) hs
  have hsS : S ≤ s := le_trans (le_max_left S 1) hs
  have hdiv : max M 1 ≤ h s / s := hS s hsS
  have hpos : 0 < s := by linarith
  have hmul : max M 1 * s ≤ h s := (le_div_iff₀ hpos).mp hdiv
  have hM : M ≤ max M 1 := le_max_left M 1
  have h1 : 1 ≤ max M 1 := le_max_right M 1
  nlinarith

theorem OMA.solution : type_of% @OMA.S_arxiv_2510_16412.main := by
  intro α _ μ f hf_meas hf_nonneg h hh hint κ hκ
  set I : ENNReal := ∫⁻ x, ENNReal.ofReal (h (f x)) ∂μ
  have hI_lt : I < ⊤ := hint
  have h_tend : Tendsto h atTop atTop := young_tendsto_atTop hh
  have hmeas_ofReal_h : Measurable (fun x => ENNReal.ofReal (h (f x))) := by
    let hExt : ℝ → ℝ := fun t => if 0 ≤ t then h t else 0
    have hExt_mono : Monotone hExt := by
      intro a b hab
      dsimp only [hExt]
      split_ifs with ha hb hb
      · exact hh.2.1 ha hb hab
      · linarith
      · exact young_nonneg hh hb
      · exact le_rfl
    have hEq : (fun x => ENNReal.ofReal (h (f x))) = fun x => ENNReal.ofReal (hExt (f x)) := by
      funext x
      simp only [hExt, hf_nonneg x, ↓reduceIte]
    rw [hEq]
    exact (ENNReal.measurable_ofReal.comp hExt_mono.measurable).comp hf_meas
  have h_tail : ∀ ε : ENNReal, 0 < ε →
      ∃ M : ℝ, 0 ≤ M ∧ ∫⁻ x, Set.indicator {x | M ≤ f x} (fun x => ENNReal.ofReal (h (f x))) x ∂μ ≤ ε := by
    intro ε hε
    have hdom : Tendsto (fun n : ℕ =>
        ∫⁻ x, Set.indicator {x | (n : ℝ) ≤ f x} (fun x => ENNReal.ofReal (h (f x))) x ∂μ)
        atTop (nhds (∫⁻ _ : α, (0 : ENNReal) ∂μ)) := by
      refine tendsto_lintegral_of_dominated_convergence (fun x => ENNReal.ofReal (h (f x))) ?_ ?_ ?_ ?_
      · intro n
        exact hmeas_ofReal_h.indicator (measurableSet_le measurable_const hf_meas)
      · intro n
        exact Eventually.of_forall fun x => Set.indicator_le_self _ _ x
      · exact ne_of_lt hI_lt
      · refine Eventually.of_forall fun x => ?_
        obtain ⟨N, hN⟩ := exists_nat_gt (f x)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop N] with n hn
        have hlt : f x < (n : ℝ) := lt_of_lt_of_le hN (Nat.cast_le.mpr hn)
        have hnot : x ∉ {x | (n : ℝ) ≤ f x} := by simp [not_le.mpr hlt]
        exact (Set.indicator_of_notMem hnot _).symm
    rw [lintegral_zero] at hdom
    have hev := hdom.eventually (gt_mem_nhds hε)
    obtain ⟨N, hN⟩ := hev.exists
    exact ⟨(N : ℝ), Nat.cast_nonneg N, le_of_lt hN⟩
  have hstep_exists : ∀ (k : ℕ) (prev : ℝ), ∃ t : ℝ,
      max prev (k : ℝ) + 1 ≤ t ∧
      2 * h (max prev 0) + 1 ≤ h t ∧
      (0 < I → ∫⁻ x, Set.indicator {x | t ≤ f x} (fun x => ENNReal.ofReal (h (f x))) x ∂μ ≤
        ENNReal.ofReal ((κ - 1) / (2 : ℝ) ^ (k + 1)) * I) := by
    intro k prev
    obtain ⟨M1, hM1⟩ := tendsto_atTop_atTop.mp h_tend (2 * h (max prev 0) + 1)
    by_cases hI0 : 0 < I
    · have hε_pos : 0 < ENNReal.ofReal ((κ - 1) / (2 : ℝ) ^ (k + 1)) * I := by
        refine ENNReal.mul_pos ?_ (ne_of_gt hI0)
        exact ne_of_gt (ENNReal.ofReal_pos.mpr (div_pos (sub_pos.mpr hκ) (by positivity)))
      obtain ⟨M2, _, hM2⟩ := h_tail _ hε_pos
      let t := max (max prev (k : ℝ) + 1) (max M1 M2)
      refine ⟨t, le_max_left _ _, hM1 t (le_trans (le_max_left M1 M2) (le_max_right _ _)), fun _ => ?_⟩
      refine le_trans (lintegral_mono fun x => ?_) hM2
      refine Set.indicator_le_indicator_of_subset ?_ (fun _ => zero_le) x
      intro y hy
      exact le_trans (le_trans (le_max_right M1 M2) (le_max_right _ _)) hy
    · let t := max (max prev (k : ℝ) + 1) M1
      exact ⟨t, le_max_left _ _, hM1 t (le_max_right _ _), fun hpos => absurd hpos hI0⟩
  choose stepFn hstep1 hstep2 hstep3 using hstep_exists
  let seq : ℕ → ℝ := Nat.rec (stepFn 0 0) (fun k prev => stepFn (k + 1) prev)
  have hseq_nonneg : ∀ k : ℕ, 0 ≤ seq k := by
    intro k
    cases k with
    | zero =>
      have h1 := hstep1 0 0
      have : (0 : ℝ) ≤ max (0 : ℝ) (0 : ℕ) + 1 := by norm_num
      exact le_trans this h1
    | succ k =>
      have h1 := hstep1 (k + 1) (seq k)
      have : (0 : ℝ) ≤ max (seq k) ((k + 1 : ℕ) : ℝ) + 1 := by
        have : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith [le_max_right (seq k) ((k + 1 : ℕ) : ℝ)]
      exact le_trans this h1
  have hseq_ge_k : ∀ k : ℕ, (k : ℝ) + 1 ≤ seq k := by
    intro k
    cases k with
    | zero =>
      change ((0 : ℕ) : ℝ) + 1 ≤ stepFn 0 0
      have h1 := hstep1 0 0
      linarith [le_max_right (0 : ℝ) ((0 : ℕ) : ℝ)]
    | succ k =>
      change ((k + 1 : ℕ) : ℝ) + 1 ≤ stepFn (k + 1) (seq k)
      have h1 := hstep1 (k + 1) (seq k)
      linarith [le_max_right (seq k) ((k + 1 : ℕ) : ℝ)]
  have hseq_mono : ∀ k : ℕ, seq k ≤ seq (k + 1) := by
    intro k
    have h1 := hstep1 (k + 1) (seq k)
    linarith [le_max_left (seq k) ((k + 1 : ℕ) : ℝ)]
  have hseq_h2 : ∀ k : ℕ, 2 * h (seq k) + 1 ≤ h (seq (k + 1)) := by
    intro k
    have h2 := hstep2 (k + 1) (seq k)
    rwa [max_eq_left (hseq_nonneg k)] at h2
  have hseq_hpos : ∀ k : ℕ, 0 < h (seq k) := by
    intro k
    cases k with
    | zero =>
      change 0 < h (stepFn 0 0)
      have h2 := hstep2 0 0
      have h0 : h (max (0 : ℝ) 0) = 0 := by simpa using hh.2.2.1
      linarith
    | succ k =>
      have h2 := hseq_h2 k
      have hnn := young_nonneg hh (hseq_nonneg k)
      linarith
  have hseq_tail : ∀ k : ℕ, 0 < I →
      ∫⁻ x, Set.indicator {x | seq k ≤ f x} (fun x => ENNReal.ofReal (h (f x))) x ∂μ ≤
        ENNReal.ofReal ((κ - 1) / (2 : ℝ) ^ (k + 1)) * I := by
    intro k hI0
    cases k with
    | zero => exact hstep3 0 0 hI0
    | succ k => exact hstep3 (k + 1) (seq k) hI0
  have hseq_le : ∀ {i j : ℕ}, i ≤ j → seq i ≤ seq j := by
    intro i j hij
    induction hij with
    | refl => exact le_rfl
    | step _ ih => exact le_trans ih (hseq_mono _)
  let g : ℕ → ℝ → ℝ := fun k t => max (h t - h (seq k)) 0
  have hg_zero : ∀ (k : ℕ) (t : ℝ), 0 ≤ t → t ≤ seq k → g k t = 0 := by
    intro k t ht htk
    have hle : h t ≤ h (seq k) := hh.2.1 ht (hseq_nonneg k) htk
    simp only [g, max_eq_right (sub_nonpos.mpr hle)]
  have hg_fin : ∀ t : ℝ, 0 ≤ t → ∀ k : ℕ, Nat.ceil t ≤ k → g k t = 0 := by
    intro t ht k hk
    refine hg_zero k t ht ?_
    have h1 : t ≤ (Nat.ceil t : ℝ) := Nat.le_ceil t
    have h2 : (Nat.ceil t : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
    linarith [hseq_ge_k k]
  have hg_summable : ∀ t : ℝ, 0 ≤ t → Summable (fun k : ℕ => g k t) := by
    intro t ht
    refine summable_of_ne_finset_zero (s := Finset.range (Nat.ceil t)) ?_
    intro k hk
    rw [Finset.mem_range, not_lt] at hk
    exact hg_fin t ht k hk
  let h' : ℝ → ℝ := fun t => h t + ∑' k : ℕ, g k t
  have hh'_eq_sum : ∀ (t : ℝ) (N : ℕ), 0 ≤ t → Nat.ceil t ≤ N →
      h' t = h t + Finset.sum (Finset.range N) (fun k => g k t) := by
    intro t N ht hN
    dsimp only [h']
    congr 1
    refine tsum_eq_sum fun k hk => ?_
    rw [Finset.mem_range, not_lt] at hk
    exact hg_fin t ht k (le_trans hN hk)
  refine ⟨h', ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
      let N := max (Nat.ceil x) (max (Nat.ceil y) (Nat.ceil (a • x + b • y)))
      have hxy : 0 ≤ a • x + b • y := convex_Ici 0 hx hy ha hb hab
      rw [hh'_eq_sum (a • x + b • y) N hxy (le_trans (le_max_right _ _) (le_max_right _ _)),
          hh'_eq_sum x N hx (le_max_left _ _),
          hh'_eq_sum y N hy (le_trans (le_max_left _ _) (le_max_right _ _))]
      have h0 : h (a • x + b • y) ≤ a • h x + b • h y := hh.1.2 hx hy ha hb hab
      have hsum : Finset.sum (Finset.range N) (fun k => g k (a • x + b • y)) ≤
          a • Finset.sum (Finset.range N) (fun k => g k x) +
          b • Finset.sum (Finset.range N) (fun k => g k y) := by
        simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun k _ => ?_
        have hck : ConvexOn ℝ (Set.Ici 0) (fun t => h t - h (seq k)) :=
          hh.1.sub (concaveOn_const (h (seq k)) (convex_Ici 0))
        simpa only [g, smul_eq_mul] using (convexOn_max_zero hck).2 hx hy ha hb hab
      simp only [smul_eq_mul] at h0 hsum ⊢
      linarith
    · intro x hx y hy hxy
      let N := max (Nat.ceil x) (Nat.ceil y)
      rw [hh'_eq_sum x N hx (le_max_left _ _), hh'_eq_sum y N hy (le_max_right _ _)]
      have h0 : h x ≤ h y := hh.2.1 hx hy hxy
      have hsum : Finset.sum (Finset.range N) (fun k => g k x) ≤
          Finset.sum (Finset.range N) (fun k => g k y) := by
        refine Finset.sum_le_sum fun k _ => ?_
        exact max_le_max_right 0 (sub_le_sub_right (hh.2.1 hx hy hxy) _)
      linarith
    · rw [hh'_eq_sum 0 0 le_rfl (by simp)]
      simp [hh.2.2.1]
    · refine tendsto_atTop_mono' atTop ?_ hh.2.2.2
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
      have hge : h s ≤ h' s := by
        dsimp only [h']
        have hnn : 0 ≤ ∑' k : ℕ, g k s := tsum_nonneg fun k => le_max_right _ _
        linarith
      exact div_le_div_of_nonneg_right hge (le_of_lt hs)
  · rw [tendsto_atTop_atTop]
    intro M
    let N : ℕ := Nat.ceil (2 * max M 0) + 1
    refine ⟨seq N, fun t ht => ?_⟩
    have ht0 : 0 ≤ t := le_trans (hseq_nonneg N) ht
    have hht_pos : 0 < h t := lt_of_lt_of_le (hseq_hpos N) (hh.2.1 (hseq_nonneg N) ht0 ht)
    have hsum_ge : (N : ℝ) * (h t / 2) ≤ ∑' k : ℕ, g k t := by
      have h1 : Finset.sum (Finset.range N) (fun k => g k t) ≤ ∑' k : ℕ, g k t :=
        (hg_summable t ht0).sum_le_tsum (Finset.range N) (fun k _ => le_max_right _ _)
      have h2 : Finset.sum (Finset.range N) (fun _ => h t / 2) ≤
          Finset.sum (Finset.range N) (fun k => g k t) := by
        refine Finset.sum_le_sum fun k hk => ?_
        rw [Finset.mem_range] at hk
        have hkn : k + 1 ≤ N := hk
        have hle1 : seq (k + 1) ≤ seq N := hseq_le hkn
        have hle2 : h (seq (k + 1)) ≤ h t :=
          hh.2.1 (hseq_nonneg (k + 1)) ht0 (le_trans hle1 ht)
        have hle3 : 2 * h (seq k) + 1 ≤ h (seq (k + 1)) := hseq_h2 k
        have hdiff : h t / 2 ≤ h t - h (seq k) := by linarith
        exact le_trans hdiff (le_max_left _ _)
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
      exact le_trans h2 h1
    have hh'_ge : (N : ℝ) * (h t / 2) ≤ h' t := by
      dsimp only [h']
      linarith
    have hdiv : (N : ℝ) / 2 ≤ h' t / h t := by
      rw [le_div_iff₀ hht_pos]
      linarith
    have hN_ge : M ≤ (N : ℝ) / 2 := by
      have h1 : 2 * max M 0 ≤ (Nat.ceil (2 * max M 0) : ℝ) := Nat.le_ceil _
      have h2 : M ≤ max M 0 := le_max_left M 0
      have hNcast : (N : ℝ) = (Nat.ceil (2 * max M 0) : ℝ) + 1 := by
        dsimp only [N]; push_cast; rfl
      linarith
    exact le_trans hN_ge hdiv
  · have hmeas_g : ∀ k : ℕ, Measurable (fun x => ENNReal.ofReal (g k (f x))) := by
      intro k
      let gExt : ℝ → ℝ := fun t => if 0 ≤ t then g k t else 0
      have gExt_mono : Monotone gExt := by
        intro a b hab
        dsimp only [gExt]
        split_ifs with ha hb hb
        · exact max_le_max_right 0 (sub_le_sub_right (hh.2.1 ha hb hab) _)
        · linarith
        · exact le_max_right _ _
        · exact le_rfl
      have hEq : (fun x => ENNReal.ofReal (g k (f x))) = fun x => ENNReal.ofReal (gExt (f x)) := by
        funext x
        simp only [gExt, hf_nonneg x, ↓reduceIte]
      rw [hEq]
      exact (ENNReal.measurable_ofReal.comp gExt_mono.measurable).comp hf_meas
    have hpt_enn : ∀ x, ENNReal.ofReal (h' (f x)) =
        ENNReal.ofReal (h (f x)) + ∑' k : ℕ, ENNReal.ofReal (g k (f x)) := by
      intro x
      dsimp only [h']
      rw [ENNReal.ofReal_add (young_nonneg hh (hf_nonneg x)) (tsum_nonneg fun k => le_max_right _ _)]
      congr 1
      let N := Nat.ceil (f x)
      have hts1 : (∑' k : ℕ, g k (f x)) = Finset.sum (Finset.range N) (fun k => g k (f x)) := by
        refine tsum_eq_sum fun k hk => ?_
        rw [Finset.mem_range, not_lt] at hk
        exact hg_fin (f x) (hf_nonneg x) k hk
      have hts2 : (∑' k : ℕ, ENNReal.ofReal (g k (f x))) =
          Finset.sum (Finset.range N) (fun k => ENNReal.ofReal (g k (f x))) := by
        refine tsum_eq_sum fun k hk => ?_
        rw [Finset.mem_range, not_lt] at hk
        rw [hg_fin (f x) (hf_nonneg x) k hk, ENNReal.ofReal_zero]
      rw [hts1, hts2, ENNReal.ofReal_sum_of_nonneg (fun k _ => le_max_right _ _)]
    calc ∫⁻ x, ENNReal.ofReal (h' (f x)) ∂μ
        = ∫⁻ x, (ENNReal.ofReal (h (f x)) + ∑' k : ℕ, ENNReal.ofReal (g k (f x))) ∂μ := by
          simp_rw [hpt_enn]
      _ = I + ∑' k : ℕ, ∫⁻ x, ENNReal.ofReal (g k (f x)) ∂μ := by
          rw [lintegral_add_left hmeas_ofReal_h, lintegral_tsum (fun k => (hmeas_g k).aemeasurable)]
      _ ≤ ENNReal.ofReal κ * I := by
          by_cases hI0 : I = 0
          · have hzero : ∀ k : ℕ, ∫⁻ x, ENNReal.ofReal (g k (f x)) ∂μ = 0 := by
              intro k
              have hle : ∫⁻ x, ENNReal.ofReal (g k (f x)) ∂μ ≤ I := by
                refine lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_
                exact max_le (by linarith [young_nonneg hh (hseq_nonneg k)]) (young_nonneg hh (hf_nonneg x))
              rw [hI0] at hle
              exact le_antisymm hle zero_le
            simp [hzero, hI0]
          · have hIpos : 0 < I := pos_iff_ne_zero.mpr hI0
            have hterm : ∀ k : ℕ, ∫⁻ x, ENNReal.ofReal (g k (f x)) ∂μ ≤
                ENNReal.ofReal ((κ - 1) / (2 : ℝ) ^ (k + 1)) * I := by
              intro k
              refine le_trans (lintegral_mono fun x => ?_) (hseq_tail k hIpos)
              by_cases hle : seq k ≤ f x
              · rw [Set.indicator_of_mem (show x ∈ {x | seq k ≤ f x} from hle)]
                exact ENNReal.ofReal_le_ofReal
                  (max_le (by linarith [young_nonneg hh (hseq_nonneg k)]) (young_nonneg hh (hf_nonneg x)))
              · rw [Set.indicator_of_notMem (show x ∉ {x | seq k ≤ f x} from hle)]
                have hzero : g k (f x) = 0 := hg_zero k (f x) (hf_nonneg x) (le_of_lt (not_le.mp hle))
                rw [hzero, ENNReal.ofReal_zero]
            have hsum_le : (∑' k : ℕ, ∫⁻ x, ENNReal.ofReal (g k (f x)) ∂μ) ≤
                ∑' k : ℕ, ENNReal.ofReal ((κ - 1) / (2 : ℝ) ^ (k + 1)) * I :=
              ENNReal.tsum_le_tsum hterm
            have hgeo : (∑' k : ℕ, ENNReal.ofReal ((κ - 1) / (2 : ℝ) ^ (k + 1))) =
                ENNReal.ofReal (κ - 1) := by
              have hsum_real : HasSum (fun k : ℕ => (κ - 1) / (2 : ℝ) ^ (k + 1)) (κ - 1) := by
                have h1 : HasSum (fun k : ℕ => ((1 / 2 : ℝ) ^ k)) 2 := by
                  have h0 := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
                    (by norm_num : (1 / 2 : ℝ) < 1)
                  have heq : (1 - (1 / 2 : ℝ))⁻¹ = 2 := by norm_num
                  rwa [heq] at h0
                have h2 := h1.mul_left ((κ - 1) / 2)
                have hval : (κ - 1) / 2 * 2 = κ - 1 := by ring
                rw [hval] at h2
                refine h2.congr_fun fun k => ?_
                rw [pow_succ, one_div_pow]
                ring
              rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => div_nonneg (by linarith) (by positivity))
                hsum_real.summable, hsum_real.tsum_eq]
            rw [ENNReal.tsum_mul_right, hgeo] at hsum_le
            have hκeq : ENNReal.ofReal κ = 1 + ENNReal.ofReal (κ - 1) := by
              rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by linarith)]
              congr 1
              ring
            calc I + ∑' k : ℕ, ∫⁻ x, ENNReal.ofReal (g k (f x)) ∂μ
                ≤ I + ENNReal.ofReal (κ - 1) * I := add_le_add le_rfl hsum_le
              _ = (1 + ENNReal.ofReal (κ - 1)) * I := by rw [add_mul, one_mul]
              _ = ENNReal.ofReal κ * I := by rw [← hκeq]
