import OMAStatements.S_arxiv_2510_16412

namespace Arxiv251016412

open OMA.S_arxiv_2510_16412 MeasureTheory Filter Topology

private lemma tendsto_mul_atTop {f g : ℝ → ℝ}
    (hf : Tendsto f atTop atTop) (hg : Tendsto g atTop atTop) :
    Tendsto (fun x => f x * g x) atTop atTop := by
  rw [tendsto_atTop_atTop] at hf hg ⊢
  intro b
  obtain ⟨N1, hN1⟩ := hf (max b 1)
  obtain ⟨N2, hN2⟩ := hg 1
  refine ⟨max N1 N2, fun x hx => ?_⟩
  have h1 : max b 1 ≤ f x := hN1 x (le_trans (le_max_left N1 N2) hx)
  have h2 : 1 ≤ g x := hN2 x (le_trans (le_max_right N1 N2) hx)
  have hb : b ≤ f x := le_trans (le_max_left b 1) h1
  have hf0 : 0 ≤ f x := le_trans zero_le_one (le_trans (le_max_right b 1) h1)
  calc
    b ≤ f x := hb
    _ = f x * 1 := (mul_one (f x)).symm
    _ ≤ f x * g x := mul_le_mul_of_nonneg_left h2 hf0

private lemma tendsto_of_div_atTop {h : ℝ → ℝ}
    (hh : Tendsto (fun s => h s / s) atTop atTop) :
    Tendsto h atTop atTop := by
  have hid : Tendsto (fun s : ℝ => s) atTop atTop := tendsto_id
  have hmul := tendsto_mul_atTop hh hid
  refine hmul.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  exact div_mul_cancel₀ (h s) hs.ne'

private lemma young_nonneg {h : ℝ → ℝ} (hh : IsYoung h) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ h t := by
  rw [← hh.2.2.1]
  exact hh.2.1 (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht

private lemma young_measurable {h : ℝ → ℝ} (hh : IsYoung h) :
    Measurable (fun x : ℝ => if 0 ≤ x then h x else 0) := by
  have hmono : Monotone (fun x : ℝ => if 0 ≤ x then h x else 0) := by
    intro a b hab
    dsimp only
    by_cases ha : 0 ≤ a
    · have hb : 0 ≤ b := le_trans ha hab
      rw [if_pos ha, if_pos hb]
      exact hh.2.1 ha hb hab
    · rw [if_neg ha]
      by_cases hb : 0 ≤ b
      · rw [if_pos hb]
        exact young_nonneg hh hb
      · rw [if_neg hb]
  exact hmono.measurable

private lemma comp_isYoung {h ϕ : ℝ → ℝ} (hh : IsYoung h)
    (hϕ_conv : ConvexOn ℝ (Set.Ici 0) ϕ)
    (hϕ_mono : MonotoneOn ϕ (Set.Ici 0))
    (hϕ_zero : ϕ 0 = 0)
    (hϕ_top : Tendsto (fun u => ϕ u / u) atTop atTop) :
    IsYoung (fun t => ϕ (h t)) ∧ Tendsto (fun t => ϕ (h t) / h t) atTop atTop := by
  have hh_top : Tendsto h atTop atTop := tendsto_of_div_atTop hh.2.2.2
  have hcomp_top : Tendsto (fun t => ϕ (h t) / h t) atTop atTop := hϕ_top.comp hh_top
  refine ⟨⟨?_, ?_, ?_, ?_⟩, hcomp_top⟩
  · refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
    have hx0 : 0 ≤ h x := young_nonneg hh hx
    have hy0 : 0 ≤ h y := young_nonneg hh hy
    have hxy0 : 0 ≤ h (a • x + b • y) := young_nonneg hh (convex_Ici 0 hx hy ha hb hab)
    have hab0 : 0 ≤ a • h x + b • h y := add_nonneg (smul_nonneg ha hx0) (smul_nonneg hb hy0)
    have h1 : h (a • x + b • y) ≤ a • h x + b • h y := hh.1.2 hx hy ha hb hab
    exact (hϕ_mono hxy0 hab0 h1).trans (hϕ_conv.2 hx0 hy0 ha hb hab)
  · intro x hx y hy hxy
    exact hϕ_mono (young_nonneg hh hx) (young_nonneg hh hy) (hh.2.1 hx hy hxy)
  · simp [hh.2.2.1, hϕ_zero]
  · have hmul := tendsto_mul_atTop hcomp_top hh.2.2.2
    refine hmul.congr' ?_
    filter_upwards [hh_top.eventually_gt_atTop 0] with s hs
    rw [div_mul_div_cancel₀ hs.ne']

private lemma sum_half_pow_le (N : ℕ) :
    ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ (k + 1) = 1 - (1 / 2 : ℝ) ^ N := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

theorem main_proof : ∀ {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ),
    Measurable f → (∀ x, 0 ≤ f x) → ∀ h : ℝ → ℝ, IsYoung h →
    ∫⁻ x, ENNReal.ofReal (h (f x)) ∂μ < ⊤ → ∀ κ : ℝ, 1 < κ →
    ∃ h' : ℝ → ℝ, IsYoung h' ∧ Tendsto (fun t => h' t / h t) atTop atTop ∧
      ∫⁻ x, ENNReal.ofReal (h' (f x)) ∂μ ≤ ENNReal.ofReal κ * ∫⁻ x, ENNReal.ofReal (h (f x)) ∂μ := by
  intro α _ μ f hf_meas hf_nonneg h hh hint κ hκ
  let g : α → ℝ := fun x => h (f x)
  have hg_nonneg : ∀ x, 0 ≤ g x := fun x => young_nonneg hh (hf_nonneg x)
  have hg_meas : Measurable g := by
    have hfun : g = (fun y => if 0 ≤ y then h y else 0) ∘ f := by
      ext x
      simp [g, hf_nonneg x]
    rw [hfun]
    exact (young_measurable hh).comp hf_meas
  by_cases hI0 : ∫⁻ x, ENNReal.ofReal (g x) ∂μ = 0
  · let ϕ : ℝ → ℝ := fun u => u ^ 2
    have hϕ_conv : ConvexOn ℝ (Set.Ici 0) ϕ := convexOn_pow 2
    have hϕ_mono : MonotoneOn ϕ (Set.Ici 0) := by
      intro x hx y hy hxy
      exact pow_le_pow_left₀ hx hxy 2
    have hϕ_zero : ϕ 0 = 0 := by norm_num [ϕ]
    have hϕ_top : Tendsto (fun u => ϕ u / u) atTop atTop := by
      refine tendsto_id.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
      simp [ϕ, sq, mul_div_cancel_right₀ u hu.ne']
    obtain ⟨hy, hratio⟩ := comp_isYoung hh hϕ_conv hϕ_mono hϕ_zero hϕ_top
    refine ⟨fun t => ϕ (h t), hy, hratio, ?_⟩
    rw [hI0, mul_zero]
    have hmeas_enn : Measurable (fun x => ENNReal.ofReal (g x)) :=
      ENNReal.measurable_ofReal.comp hg_meas
    have hae : ∀ᵐ x ∂μ, ENNReal.ofReal (g x) = 0 :=
      (lintegral_eq_zero_iff hmeas_enn).mp hI0
    have hae2 : ∀ᵐ x ∂μ, ENNReal.ofReal (ϕ (g x)) = 0 := by
      filter_upwards [hae] with x hx
      have hgx0 : g x ≤ 0 := ENNReal.ofReal_eq_zero.mp hx
      have hgx : g x = 0 := le_antisymm hgx0 (hg_nonneg x)
      simp [ϕ, hgx]
    have h0 : ∫⁻ x, ENNReal.ofReal (ϕ (g x)) ∂μ = 0 :=
      (lintegral_eq_zero_iff (ENNReal.measurable_ofReal.comp (hg_meas.pow_const 2))).mpr hae2
    exact le_of_eq h0
  · have hI_pos : 0 < (∫⁻ x, ENNReal.ofReal (g x) ∂μ).toReal :=
      ENNReal.toReal_pos hI0 hint.ne
    let I : ℝ := (∫⁻ x, ENNReal.ofReal (g x) ∂μ).toReal
    let ε : ℝ := (κ - 1) * I
    have hε : 0 < ε := mul_pos (sub_pos.mpr hκ) hI_pos
    have htend_tail : Tendsto
        (fun m : ℕ => ∫⁻ x, (if (m : ℝ) < g x then ENNReal.ofReal (g x) else 0) ∂μ)
        atTop (𝓝 0) := by
      have hF_meas : ∀ m : ℕ, Measurable (fun x => if (m : ℝ) < g x then ENNReal.ofReal (g x) else 0) := by
        intro m
        exact Measurable.ite (measurableSet_lt measurable_const hg_meas)
          (ENNReal.measurable_ofReal.comp hg_meas) measurable_const
      have hF_le : ∀ m : ℕ, ∀ x, (if (m : ℝ) < g x then ENNReal.ofReal (g x) else 0) ≤ ENNReal.ofReal (g x) := by
        intro m x
        split_ifs <;> simp
      have hF_lim : ∀ x, Tendsto (fun m : ℕ => if (m : ℝ) < g x then ENNReal.ofReal (g x) else 0) atTop (𝓝 0) := by
        intro x
        obtain ⟨N, hN⟩ := exists_nat_gt (g x)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop N] with m hm
        have hgm : ¬ ((m : ℝ) < g x) := not_lt.mpr (le_trans hN.le (Nat.cast_le.mpr hm))
        simp [hgm]
      simpa using tendsto_lintegral_of_dominated_convergence
        (fun x => ENNReal.ofReal (g x)) hF_meas (fun m => Filter.Eventually.of_forall (hF_le m))
        hint.ne (Filter.Eventually.of_forall hF_lim)
    have hM_exists : ∀ k : ℕ, ∃ m : ℕ, k + 1 ≤ m ∧
        ∫⁻ x, (if (m : ℝ) < g x then ENNReal.ofReal (g x) else 0) ∂μ ≤ ENNReal.ofReal (ε * (1 / 2 : ℝ) ^ (k + 1)) := by
      intro k
      have hpos : (0 : ENNReal) < ENNReal.ofReal (ε * (1 / 2 : ℝ) ^ (k + 1)) := by
        rw [ENNReal.ofReal_pos]
        positivity
      have hev := (htend_tail.eventually (eventually_lt_nhds hpos)).and (eventually_ge_atTop (k + 1))
      obtain ⟨m, hm1, hm2⟩ := hev.exists
      exact ⟨m, hm2, hm1.le⟩
    choose m hm_ge hm_int using hM_exists
    let M : ℕ → ℝ := fun k => (m k : ℝ)
    have hM_ge : ∀ k : ℕ, (k : ℝ) + 1 ≤ M k := by
      intro k
      dsimp only [M]
      exact_mod_cast hm_ge k
    have hM_pos : ∀ k : ℕ, 0 < M k := fun k => lt_of_lt_of_le (by positivity) (hM_ge k)
    let ϕ : ℝ → ℝ := fun u => u + ∑' k : ℕ, max 0 (u - M k)
    have hϕ_finite : ∀ u : ℝ, ∀ k : ℕ, Nat.ceil (max u 0) ≤ k → max 0 (u - M k) = 0 := by
      intro u k hk
      apply max_eq_left
      have h1 : u ≤ (k : ℝ) := by
        calc
          u ≤ max u 0 := le_max_left u 0
          _ ≤ (Nat.ceil (max u 0) : ℝ) := Nat.le_ceil _
          _ ≤ (k : ℝ) := Nat.cast_le.mpr hk
      have h2 : u ≤ M k := le_trans h1 (le_trans (le_add_of_nonneg_right zero_le_one) (hM_ge k))
      linarith
    have hϕ_eq_sum : ∀ u : ℝ, ∀ N : ℕ, Nat.ceil (max u 0) ≤ N →
        ϕ u = u + ∑ k ∈ Finset.range N, max 0 (u - M k) := by
      intro u N hN
      dsimp only [ϕ]
      congr 1
      apply tsum_eq_sum
      intro k hk
      rw [Finset.mem_range, not_lt] at hk
      exact hϕ_finite u k (le_trans hN hk)
    have h_term_conv : ∀ k : ℕ, ConvexOn ℝ (Set.Ici 0) (fun u => max 0 (u - M k)) := by
      intro k
      have h0 : ConvexOn ℝ (Set.Ici 0) (fun _ : ℝ => (0 : ℝ)) := convexOn_const 0 (convex_Ici 0)
      have h1 : ConvexOn ℝ (Set.Ici 0) (fun u : ℝ => u - M k) := by
        refine ⟨convex_Ici 0, fun x _ y _ a b _ _ hab => ?_⟩
        dsimp only [smul_eq_mul]
        have heq : a * x + b * y - M k = a * (x - M k) + b * (y - M k) := by
          calc
            a * x + b * y - M k = a * x + b * y - (a + b) * M k := by rw [hab, one_mul]
            _ = a * (x - M k) + b * (y - M k) := by ring
        exact heq.le
      exact h0.sup h1
    have h_sum_conv : ∀ N : ℕ, ConvexOn ℝ (Set.Ici 0) (fun u => u + ∑ k ∈ Finset.range N, max 0 (u - M k)) := by
      intro N
      have hsum : ConvexOn ℝ (Set.Ici 0) (fun u => ∑ k ∈ Finset.range N, max 0 (u - M k)) := by
        induction N with
        | zero =>
          simpa using convexOn_const (0 : ℝ) (convex_Ici 0)
        | succ n ih =>
          have heq : (fun u => ∑ k ∈ Finset.range (n + 1), max 0 (u - M k)) =
              (fun u => (∑ k ∈ Finset.range n, max 0 (u - M k)) + max 0 (u - M n)) := by
            ext u
            rw [Finset.sum_range_succ]
          rw [heq]
          exact ih.add (h_term_conv n)
      exact (convexOn_id (convex_Ici 0)).add hsum
    have hϕ_conv : ConvexOn ℝ (Set.Ici 0) ϕ := by
      refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
      let N := Nat.ceil (max (max x y) 0) + 1
      have hxN : Nat.ceil (max x 0) ≤ N :=
        le_trans (Nat.ceil_mono (max_le_max_right 0 (le_max_left x y))) (Nat.le_succ _)
      have hyN : Nat.ceil (max y 0) ≤ N :=
        le_trans (Nat.ceil_mono (max_le_max_right 0 (le_max_right x y))) (Nat.le_succ _)
      have hxy_le : a • x + b • y ≤ max x y := by
        calc
          a * x + b * y ≤ a * max x y + b * max x y :=
            add_le_add (mul_le_mul_of_nonneg_left (le_max_left x y) ha)
              (mul_le_mul_of_nonneg_left (le_max_right x y) hb)
          _ = (a + b) * max x y := by ring
          _ = max x y := by rw [hab, one_mul]
      have hxyN : Nat.ceil (max (a • x + b • y) 0) ≤ N :=
        le_trans (Nat.ceil_mono (max_le_max_right 0 hxy_le)) (Nat.le_succ _)
      rw [hϕ_eq_sum x N hxN, hϕ_eq_sum y N hyN, hϕ_eq_sum (a • x + b • y) N hxyN]
      exact (h_sum_conv N).2 hx hy ha hb hab
    have hϕ_mono : MonotoneOn ϕ (Set.Ici 0) := by
      intro x hx y hy hxy
      let N := Nat.ceil (max y 0) + 1
      have hxN : Nat.ceil (max x 0) ≤ N :=
        le_trans (Nat.ceil_mono (max_le_max_right 0 hxy)) (Nat.le_succ _)
      have hyN : Nat.ceil (max y 0) ≤ N := Nat.le_succ _
      rw [hϕ_eq_sum x N hxN, hϕ_eq_sum y N hyN]
      refine add_le_add hxy (Finset.sum_le_sum fun k _ => ?_)
      exact max_le_max_left 0 (sub_le_sub_right hxy (M k))
    have hϕ_zero : ϕ 0 = 0 := by
      have h0 : Nat.ceil (max (0 : ℝ) 0) ≤ 0 := by simp
      rw [hϕ_eq_sum 0 0 h0]
      simp
    have hϕ_top : Tendsto (fun u => ϕ u / u) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro R
      obtain ⟨N, hN⟩ := exists_nat_ge (2 * R)
      let B : ℝ := (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩ M
      refine ⟨max 1 (2 * B), fun u hu => ?_⟩
      have hu1 : 1 ≤ u := le_trans (le_max_left _ _) hu
      have hu0 : 0 < u := lt_of_lt_of_le zero_lt_one hu1
      have huB : 2 * B ≤ u := le_trans (le_max_right _ _) hu
      let K := max (N + 1) (Nat.ceil (max u 0))
      rw [hϕ_eq_sum u K (le_max_right _ _)]
      have hsum_ge : ∑ k ∈ Finset.range (N + 1), (u / 2) ≤ ∑ k ∈ Finset.range K, max 0 (u - M k) := by
        calc
          ∑ k ∈ Finset.range (N + 1), (u / 2)
              ≤ ∑ k ∈ Finset.range (N + 1), max 0 (u - M k) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hkB : M k ≤ B := Finset.le_sup' M hk
            have : u / 2 ≤ u - M k := by linarith
            exact le_trans this (le_max_right 0 _)
          _ ≤ ∑ k ∈ Finset.range K, max 0 (u - M k) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_left _ _)) ?_
            intro k _ _
            exact le_max_left 0 _
      have hN_sum : ∑ _k ∈ Finset.range (N + 1), (u / 2) = ((N : ℝ) + 1) * (u / 2) := by
        simp [Finset.sum_const, nsmul_eq_mul]
      have hphi_ge : R * u ≤ u + ∑ k ∈ Finset.range K, max 0 (u - M k) := by
        have h1 : R * u ≤ ((N : ℝ) + 1) * (u / 2) := by
          have : 2 * R ≤ (N : ℝ) + 1 := by linarith
          nlinarith
        have h2 : ((N : ℝ) + 1) * (u / 2) ≤ u + ∑ k ∈ Finset.range K, max 0 (u - M k) := by
          linarith [hsum_ge, hN_sum]
        exact le_trans h1 h2
      exact (le_div_iff₀ hu0).mpr hphi_ge
    obtain ⟨hy, hratio⟩ := comp_isYoung hh hϕ_conv hϕ_mono hϕ_zero hϕ_top
    refine ⟨fun t => ϕ (h t), hy, hratio, ?_⟩
    have hpoint : ∀ x, ENNReal.ofReal (ϕ (g x)) =
        ENNReal.ofReal (g x) + ∑' k : ℕ, ENNReal.ofReal (max 0 (g x - M k)) := by
      intro x
      let N := Nat.ceil (max (g x) 0)
      rw [hϕ_eq_sum (g x) N le_rfl]
      rw [ENNReal.ofReal_add (hg_nonneg x) (Finset.sum_nonneg fun k _ => le_max_left 0 _)]
      congr 1
      have hfin_enn : ∀ k : ℕ, N ≤ k → ENNReal.ofReal (max 0 (g x - M k)) = 0 := by
        intro k hk
        rw [hϕ_finite (g x) k hk, ENNReal.ofReal_zero]
      rw [tsum_eq_sum (s := Finset.range N) (fun k hk => hfin_enn k (not_lt.mp (Finset.mem_range.not.mp hk)))]
      clear hfin_enn
      induction N with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        rw [ENNReal.ofReal_add (Finset.sum_nonneg fun k _ => le_max_left 0 _) (le_max_left 0 _)]
        rw [ih]
    change ∫⁻ x, ENNReal.ofReal (ϕ (g x)) ∂μ ≤ ENNReal.ofReal κ * ∫⁻ x, ENNReal.ofReal (g x) ∂μ
    simp_rw [hpoint]
    have hg_enn_meas : Measurable (fun x => ENNReal.ofReal (g x)) :=
      ENNReal.measurable_ofReal.comp hg_meas
    have hterm_meas : ∀ k : ℕ, Measurable (fun x => ENNReal.ofReal (max 0 (g x - M k))) := by
      intro k
      exact ENNReal.measurable_ofReal.comp ((measurable_const.max (hg_meas.sub measurable_const)))
    rw [lintegral_add_left hg_enn_meas]
    rw [lintegral_tsum (fun k => (hterm_meas k).aemeasurable)]
    have hterm_le : ∀ k : ℕ,
        ∫⁻ x, ENNReal.ofReal (max 0 (g x - M k)) ∂μ ≤ ENNReal.ofReal (ε * (1 / 2 : ℝ) ^ (k + 1)) := by
      intro k
      refine le_trans (lintegral_mono fun x => ?_) (hm_int k)
      by_cases hgt : M k < g x
      · rw [if_pos hgt]
        apply ENNReal.ofReal_le_ofReal
        apply max_le (hg_nonneg x)
        linarith [hM_pos k]
      · rw [if_neg hgt]
        have hle0 : g x - M k ≤ 0 := sub_nonpos.mpr (not_lt.mp hgt)
        rw [max_eq_left hle0, ENNReal.ofReal_zero]
    have htsum_le : ∑' k : ℕ, ∫⁻ x, ENNReal.ofReal (max 0 (g x - M k)) ∂μ ≤ ENNReal.ofReal ε := by
      calc
        ∑' k : ℕ, ∫⁻ x, ENNReal.ofReal (max 0 (g x - M k)) ∂μ
            ≤ ∑' k : ℕ, ENNReal.ofReal (ε * (1 / 2 : ℝ) ^ (k + 1)) := ENNReal.tsum_le_tsum hterm_le
        _ ≤ ENNReal.ofReal ε := by
          rw [ENNReal.tsum_eq_iSup_nat]
          refine iSup_le fun N => ?_
          have hsum_real : ∑ k ∈ Finset.range N, ε * (1 / 2 : ℝ) ^ (k + 1) ≤ ε := by
            rw [← Finset.mul_sum, sum_half_pow_le]
            have hpow : 0 ≤ (1 / 2 : ℝ) ^ N := by positivity
            nlinarith
          have hsum_enn : ∀ K : ℕ, ∑ k ∈ Finset.range K, ENNReal.ofReal (ε * (1 / 2 : ℝ) ^ (k + 1)) =
              ENNReal.ofReal (∑ k ∈ Finset.range K, ε * (1 / 2 : ℝ) ^ (k + 1)) := by
            intro K
            induction K with
            | zero => simp
            | succ n ih =>
              rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
              rw [← ENNReal.ofReal_add
                (Finset.sum_nonneg fun k _ => mul_nonneg hε.le (by positivity))
                (mul_nonneg hε.le (by positivity))]
          rw [hsum_enn N]
          exact ENNReal.ofReal_le_ofReal hsum_real
    have hI_eq : ∫⁻ x, ENNReal.ofReal (g x) ∂μ = ENNReal.ofReal I := (ENNReal.ofReal_toReal hint.ne).symm
    calc
      ∫⁻ x, ENNReal.ofReal (g x) ∂μ + ∑' k : ℕ, ∫⁻ x, ENNReal.ofReal (max 0 (g x - M k)) ∂μ
          ≤ ENNReal.ofReal I + ENNReal.ofReal ε := by
        rw [hI_eq]
        exact add_le_add le_rfl htsum_le
      _ = ENNReal.ofReal (I + ε) := (ENNReal.ofReal_add ENNReal.toReal_nonneg hε.le).symm
      _ = ENNReal.ofReal (κ * I) := by
        congr 1
        dsimp only [ε]
        ring
      _ = ENNReal.ofReal κ * ENNReal.ofReal I := ENNReal.ofReal_mul (le_trans zero_le_one hκ.le)
      _ = ENNReal.ofReal κ * ∫⁻ x, ENNReal.ofReal (g x) ∂μ := by rw [← hI_eq]

end Arxiv251016412

theorem OMA.solution : type_of% @OMA.S_arxiv_2510_16412.main := Arxiv251016412.main_proof
