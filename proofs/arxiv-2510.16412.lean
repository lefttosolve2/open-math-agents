import OMAStatements.S_arxiv_2510_16412

open MeasureTheory Filter Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_2510_16412.main := by
  intro α _ μ f hf hf0 h hh hint κ hκ
  obtain ⟨hconv, hmono, h0, hlim⟩ := hh
  have hnn : ∀ s, 0 ≤ s → 0 ≤ h s := fun s hs => h0 ▸ hmono (le_refl (0 : ℝ)) hs hs
  have hmeas : Measurable fun x => h (f x) := by
    have hm : Monotone fun x => h (max x 0) := fun a b hab =>
      hmono (le_max_right a 0) (le_max_right b 0) (max_le_max hab le_rfl)
    convert hm.measurable.comp hf using 2 with x
    simp [max_eq_left (hf0 x)]
  obtain ⟨G, hG⟩ : ∃ G : α → ENNReal, ∀ x, G x = ENNReal.ofReal (h (f x)) := ⟨_, fun _ => rfl⟩
  have hGm : Measurable G := by
    convert ENNReal.measurable_ofReal.comp hmeas using 1; ext x; exact hG x
  obtain ⟨I, hI⟩ : ∃ I, I = ∫⁻ x, G x ∂μ := ⟨_, rfl⟩
  have hint' : ∫⁻ x, G x ∂μ ≠ ⊤ := by simp_rw [hG]; exact hint.ne
  have htail : Tendsto (fun n : ℕ => ∫⁻ x, (G x - n) ∂μ) atTop (𝓝 0) := by
    have := tendsto_lintegral_of_dominated_convergence (F := fun (n : ℕ) x => G x - n) (f := fun _ => 0) G
      (fun n : ℕ => hGm.sub measurable_const) (fun n => ae_of_all _ fun x => tsub_le_self)
      hint' (ae_of_all _ fun x => ?_)
    · simpa using this
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop ⌈h (f x)⌉₊] with n hn
      refine (tsub_eq_zero_of_le ?_).symm
      rw [hG]
      exact (ENNReal.ofReal_le_ofReal ((Nat.le_ceil _).trans (Nat.cast_le.2 hn))).trans_eq
        (ENNReal.ofReal_natCast n)
  have hε : ∀ k : ℕ, ∀ᶠ n : ℕ in atTop,
      k ≤ n ∧ ∫⁻ x, (G x - n) ∂μ ≤ ENNReal.ofReal ((κ - 1) / 2 / 2 ^ k) * I := by
    intro k
    refine (eventually_ge_atTop k).and ?_
    rcases eq_or_ne I 0 with h1 | h1
    · refine Eventually.of_forall fun n => ?_
      rw [h1, mul_zero, ← nonpos_iff_eq_zero.mp (h1 ▸ hI ▸ le_rfl : ∫⁻ x, G x ∂μ ≤ 0)]
      exact lintegral_mono fun x => tsub_le_self
    · have hpos : 0 < ENNReal.ofReal ((κ - 1) / 2 / 2 ^ k) * I :=
        ENNReal.mul_pos (ENNReal.ofReal_pos.2 (by have : 0 < κ - 1 := by linarith
                                                  positivity)).ne' h1
      exact htail (Iic_mem_nhds hpos)
  choose M hM using fun k => (hε k).exists
  have hsum : ∀ u : ℝ, Summable fun k => max (u - (M k : ℝ)) 0 := by
    intro u
    apply summable_of_ne_finset_zero (s := Finset.range (⌈u⌉₊ + 1))
    intro k hk
    simp only [Finset.mem_range, not_lt] at hk
    apply max_eq_right
    have h1 : u ≤ ⌈u⌉₊ := Nat.le_ceil u
    have h2 : (k : ℝ) ≤ M k := by exact_mod_cast (hM k).1
    have h3 : (⌈u⌉₊ : ℝ) + 1 ≤ k := by exact_mod_cast hk
    linarith
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, ∀ u, g u = u + ∑' k, max (u - (M k : ℝ)) 0 := ⟨_, fun _ => rfl⟩
  have gmono : Monotone g := fun a b hab => by
    rw [hg, hg]
    exact add_le_add hab ((hsum a).tsum_le_tsum (fun k => max_le_max (by linarith) le_rfl) (hsum b))
  have gconv : ∀ x y a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 → g (a * x + b * y) ≤ a * g x + b * g y := by
    intro x y a b ha hb hab
    have key : ∑' k, max (a * x + b * y - M k) 0 ≤
        ∑' k, (a * max (x - M k) 0 + b * max (y - M k) 0) :=
      (hsum _).tsum_le_tsum (fun k => ?_) (((hsum x).mul_left a).add ((hsum y).mul_left b))
    · rw [((hsum x).mul_left a).tsum_add ((hsum y).mul_left b), tsum_mul_left, tsum_mul_left] at key
      rw [hg, hg, hg]
      linarith
    · apply max_le
      · have e : a * x + b * y - M k = a * (x - M k) + b * (y - M k) := by
          rw [← sub_eq_zero]; linear_combination (M k : ℝ) * hab
        rw [e]
        exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
          (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)
      · positivity
  have gratio : Tendsto (fun u => g u / u) atTop atTop := by
    rw [tendsto_atTop]
    intro b
    obtain ⟨n, hn⟩ := exists_nat_ge b
    filter_upwards [eventually_ge_atTop (max (∑ k ∈ Finset.range n, (M k : ℝ)) 1)] with u hu
    have hu1 : 1 ≤ u := le_of_max_le_right hu
    have huS := le_of_max_le_left hu
    have h1 : ∑ k ∈ Finset.range n, (u - M k) ≤ ∑' k, max (u - (M k : ℝ)) 0 :=
      (Finset.sum_le_sum fun k _ => le_max_left _ _).trans
        ((hsum u).sum_le_tsum _ (fun k _ => le_max_right _ _))
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
    rw [le_div_iff₀ (by linarith), hg]
    nlinarith
  have htop : Tendsto h atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ tendsto_id
    filter_upwards [hlim.eventually_ge_atTop 1, eventually_gt_atTop 0] with s h1 h2
    rwa [le_div_iff₀ h2, one_mul] at h1
  refine ⟨fun t => g (h t), ⟨?_, ?_, ?_, ?_⟩, gratio.comp htop, ?_⟩
  · refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
    simp only [smul_eq_mul]
    exact (gmono (by simpa using hconv.2 hx hy ha hb hab)).trans (gconv _ _ a b ha hb hab)
  · exact gmono.comp_monotoneOn hmono
  · simp only [h0, hg, zero_sub, zero_add]
    simp
  · have := (gratio.comp htop).atTop_mul_atTop₀ hlim
    refine this.congr' ?_
    filter_upwards [htop.eventually_gt_atTop 0] with s hs
    simp only [Function.comp_apply]
    field_simp
  · have hpt : ∀ x, ENNReal.ofReal (g (h (f x))) = G x + ∑' k, (G x - (M k : ENNReal)) := by
      intro x
      have hF := hnn _ (hf0 x)
      rw [hg, ENNReal.ofReal_add hF (tsum_nonneg fun k => le_max_right _ _),
        ENNReal.ofReal_tsum_of_nonneg (fun k => le_max_right _ _) (hsum _), hG]
      congr 1
      congr 1
      ext k
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_sub _ (Nat.cast_nonneg _)]
      simp
    have hgeo : ∑' k : ℕ, ENNReal.ofReal ((κ - 1) / 2 / 2 ^ k) = ENNReal.ofReal (κ - 1) := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by have : 0 < κ - 1 := by linarith
                                                       positivity) (summable_geometric_two' _),
        tsum_geometric_two']
    have hk : ENNReal.ofReal κ = 1 + ENNReal.ofReal (κ - 1) := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by linarith)]
      congr 1; ring
    simp_rw [← hG]
    calc ∫⁻ x, ENNReal.ofReal (g (h (f x))) ∂μ
        = ∫⁻ x, (G x + ∑' k, (G x - (M k : ENNReal))) ∂μ := lintegral_congr fun x => hpt x
      _ = I + ∑' k, ∫⁻ x, (G x - (M k : ENNReal)) ∂μ := by
          rw [lintegral_add_left hGm, lintegral_tsum (f := fun k x => G x - (M k : ENNReal)) fun k => (hGm.sub measurable_const).aemeasurable,
            hI]
      _ ≤ I + ∑' k : ℕ, ENNReal.ofReal ((κ - 1) / 2 / 2 ^ k) * I := by
          gcongr with k
          exact (hM k).2
      _ = ENNReal.ofReal κ * I := by
          rw [ENNReal.tsum_mul_right, hgeo, hk, add_mul, one_mul]
      _ = ENNReal.ofReal κ * ∫⁻ x, G x ∂μ := by rw [hI]
