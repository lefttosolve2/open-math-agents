import OMAStatements.S_mo_264811

open Set MeasureTheory OMA.S_mo_264811
open scoped ENNReal

private noncomputable def fCE (p : ℝ × ℝ) : ℝ :=
  if 1 ≤ p.1 ∧ 0 < p.2 ∧ p.2 < 1 / p.1 then 1 else 0

private lemma fCE_measurable : Measurable fCE := by
  have hs : MeasurableSet {p : ℝ × ℝ | 1 ≤ p.1 ∧ 0 < p.2 ∧ p.2 < 1 / p.1} := by
    refine (measurableSet_le measurable_const measurable_fst).inter ?_
    refine (measurableSet_lt measurable_const measurable_snd).inter ?_
    exact measurableSet_lt measurable_snd (measurable_const.div measurable_fst)
  exact Measurable.ite hs measurable_const measurable_const

private lemma sliceMoment_fCE {p : ℝ} (hp : 0 < p) (t : ℝ) :
    sliceMoment p fCE t = if 1 ≤ t then ENNReal.ofReal (1 / t) else 0 := by
  dsimp [sliceMoment]
  split_ifs with ht
  · have h_ind : (fun x : ℝ => ‖fCE (t, x)‖ₑ ^ p) =
        (Ioo (0 : ℝ) (1 / t)).indicator (fun _ => (1 : ℝ≥0∞)) := by
      ext x
      by_cases hx : 0 < x ∧ x < 1 / t
      · dsimp [fCE]
        rw [if_pos ⟨ht, hx.1, hx.2⟩]
        simp only [enorm_one, ENNReal.one_rpow]
        rw [Set.indicator_of_mem (by simpa [Set.mem_Ioo] using hx)]
      · have hnot : ¬ (1 ≤ t ∧ 0 < x ∧ x < 1 / t) := fun h => hx ⟨h.2.1, h.2.2⟩
        dsimp [fCE]
        rw [if_neg hnot]
        simp only [enorm_zero, ENNReal.zero_rpow_of_pos hp]
        rw [Set.indicator_of_notMem (by simpa [Set.mem_Ioo] using hx)]
    rw [h_ind, lintegral_indicator measurableSet_Ioo, setLIntegral_const, Real.volume_Ioo,
      sub_zero, one_mul]
  · have h_zero : (fun x : ℝ => ‖fCE (t, x)‖ₑ ^ p) = fun _ => 0 := by
      ext x
      have hnot : ¬ (1 ≤ t ∧ 0 < x ∧ x < 1 / t) := fun h => ht h.1
      dsimp [fCE]
      rw [if_neg hnot]
      simp [ENNReal.zero_rpow_of_pos hp]
    rw [h_zero, lintegral_zero]

private lemma mixedSquare_fCE_eq_top : mixedSquare fCE = ⊤ := by
  dsimp [mixedSquare]
  have h_ge : ∀ N : ℕ, (N : ℝ≥0∞) * (1 / 2) ≤ ∫⁻ t : ℝ, sliceMoment 2 fCE t := by
    intro N
    let S (n : ℕ) : Set ℝ := Ico ((2 : ℝ) ^ n) ((2 : ℝ) ^ (n + 1))
    have hS_meas : ∀ n : ℕ, MeasurableSet (S n) := fun _ => measurableSet_Ico
    have hS_disj : Pairwise (fun i j => Disjoint (S i) (S j)) := by
      intro i j hij
      rcases lt_or_gt_of_ne hij with hlt | hlt
      · rw [Set.disjoint_left]
        intro x hxi hxj
        have h1 : x < (2 : ℝ) ^ (i + 1) := hxi.2
        have h2 : (2 : ℝ) ^ j ≤ x := hxj.1
        have h3 : (2 : ℝ) ^ (i + 1) ≤ (2 : ℝ) ^ j :=
          pow_le_pow_right₀ (by norm_num) hlt
        linarith
      · rw [Set.disjoint_left]
        intro x hxi hxj
        have h1 : x < (2 : ℝ) ^ (j + 1) := hxj.2
        have h2 : (2 : ℝ) ^ i ≤ x := hxi.1
        have h3 : (2 : ℝ) ^ (j + 1) ≤ (2 : ℝ) ^ i :=
          pow_le_pow_right₀ (by norm_num) hlt
        linarith
    have h_mono : (∑ n ∈ Finset.range N, ∫⁻ t in S n, sliceMoment 2 fCE t) ≤
        ∫⁻ t : ℝ, sliceMoment 2 fCE t := by
      rw [← lintegral_biUnion_finset (fun i _ j _ hij => hS_disj hij) (fun n _ => hS_meas n)]
      exact setLIntegral_le_lintegral _ _
    refine le_trans ?_ h_mono
    have h_term : ∀ n ∈ Finset.range N, (1 / 2 : ℝ≥0∞) ≤ ∫⁻ t in S n, sliceMoment 2 fCE t := by
      intro n _
      have h_le : ∀ t ∈ S n, (ENNReal.ofReal (1 / (2 : ℝ) ^ (n + 1))) ≤ sliceMoment 2 fCE t := by
        intro t ht
        have ht1 : (1 : ℝ) ≤ t := by
          have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
          linarith [ht.1]
        rw [sliceMoment_fCE (by norm_num) t, if_pos ht1]
        apply ENNReal.ofReal_le_ofReal
        exact one_div_le_one_div_of_le (by positivity) ht.2.le
      calc
        (1 / 2 : ℝ≥0∞) = ENNReal.ofReal ((2 : ℝ) ^ n) * ENNReal.ofReal (1 / (2 : ℝ) ^ (n + 1)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          have h_eq : (2 : ℝ) ^ n * (1 / (2 : ℝ) ^ (n + 1)) = 1 / 2 := by
            rw [pow_succ]; field_simp
          rw [h_eq, ENNReal.ofReal_div_of_pos (by norm_num)]
          simp
        _ = volume (S n) * ENNReal.ofReal (1 / (2 : ℝ) ^ (n + 1)) := by
          congr 1
          rw [Real.volume_Ico]
          have h_sub : (2 : ℝ) ^ (n + 1) - (2 : ℝ) ^ n = (2 : ℝ) ^ n := by
            rw [pow_succ]; ring
          rw [h_sub]
        _ = ∫⁻ _ in S n, ENNReal.ofReal (1 / (2 : ℝ) ^ (n + 1)) := by
          rw [setLIntegral_const, mul_comm]
        _ ≤ ∫⁻ t in S n, sliceMoment 2 fCE t := setLIntegral_mono' (hS_meas n) h_le
    calc
      (N : ℝ≥0∞) * (1 / 2) = ∑ _n ∈ Finset.range N, (1 / 2 : ℝ≥0∞) := by
        simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ n ∈ Finset.range N, ∫⁻ t in S n, sliceMoment 2 fCE t := Finset.sum_le_sum h_term
  by_contra hne
  have hlt : (∫⁻ t : ℝ, sliceMoment 2 fCE t) < ⊤ := lt_top_iff_ne_top.mpr hne
  obtain ⟨N, hN⟩ := exists_nat_gt ((∫⁻ t : ℝ, sliceMoment 2 fCE t).toReal * 2)
  have h1 := h_ge N
  have h2 : (N : ℝ≥0∞) * (1 / 2) ≤ ENNReal.ofReal (∫⁻ t : ℝ, sliceMoment 2 fCE t).toReal := by
    rwa [ENNReal.ofReal_toReal hne]
  have h3 : ENNReal.ofReal ((N : ℝ) * (1 / 2)) ≤ ENNReal.ofReal (∫⁻ t : ℝ, sliceMoment 2 fCE t).toReal := by
    convert h2 using 1
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_natCast, ENNReal.ofReal_div_of_pos (by norm_num)]
    simp
  have h4 := (ENNReal.ofReal_le_ofReal_iff (ENNReal.toReal_nonneg)).mp h3
  linarith

private lemma weakMixed_fCE_le {p : ℝ} (hp : 0 < p) : weakMixed p fCE ≤ 1 := by
  dsimp [weakMixed]
  have hsup : (⨆ a : ℝ≥0∞, a * volume {t : ℝ | a < sliceMoment p fCE t}) ≤ 1 := by
    refine iSup_le fun a => ?_
    by_cases ha0 : a = 0
    · subst ha0; simp
    · by_cases ha1 : 1 ≤ a
      · have hemp : {t : ℝ | a < sliceMoment p fCE t} = ∅ := by
          ext t
          simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_lt]
          rw [sliceMoment_fCE hp t]
          split_ifs with ht
          · exact le_trans (ENNReal.ofReal_le_one.mpr (div_le_one_of_le₀ ht (by positivity))) ha1
          · exact zero_le'
        rw [hemp, measure_empty, mul_zero]
        exact zero_le_one
      · have ha_lt1 : a < 1 := lt_of_not_ge ha1
        have ha_ne_top : a ≠ ⊤ := ne_top_of_lt ha_lt1
        have ha_pos : 0 < a := pos_iff_ne_zero.mpr ha0
        have hr_pos : 0 < a.toReal := ENNReal.toReal_pos ha0 ha_ne_top
        have hsub : {t : ℝ | a < sliceMoment p fCE t} ⊆ Ico (1 : ℝ) (1 / a.toReal) := by
          intro t ht
          simp only [Set.mem_setOf_eq] at ht
          rw [sliceMoment_fCE hp t] at ht
          split_ifs at ht with ht1
          · refine ⟨ht1, ?_⟩
            rw [← ENNReal.ofReal_toReal ha_ne_top, ENNReal.ofReal_lt_ofReal_iff (by positivity)] at ht
            have hmul : a.toReal * t < 1 := (lt_div_iff₀ (by linarith : (0 : ℝ) < t)).mp ht
            exact (lt_div_iff₀ hr_pos).mpr (by linarith)
          · exact absurd ht (not_lt_of_ge zero_le')
        calc
          a * volume {t : ℝ | a < sliceMoment p fCE t}
              ≤ a * volume (Ico (1 : ℝ) (1 / a.toReal)) := by
                gcongr
          _ = ENNReal.ofReal a.toReal * ENNReal.ofReal (1 / a.toReal - 1) := by
                rw [ENNReal.ofReal_toReal ha_ne_top, Real.volume_Ico]
          _ ≤ ENNReal.ofReal a.toReal * ENNReal.ofReal (1 / a.toReal) := by
                gcongr
                linarith
          _ = ENNReal.ofReal (a.toReal * (1 / a.toReal)) := by
                rw [← ENNReal.ofReal_mul hr_pos.le]
          _ = 1 := by
                rw [mul_one_div_cancel hr_pos.ne', ENNReal.ofReal_one]
  calc
    (⨆ a : ℝ≥0∞, a * volume {t : ℝ | a < sliceMoment p fCE t}) ^ p⁻¹
        ≤ (1 : ℝ≥0∞) ^ p⁻¹ := ENNReal.rpow_le_rpow hsup (inv_nonneg.mpr hp.le)
    _ = 1 := ENNReal.one_rpow _

private lemma weakMixed_zero {p : ℝ} (hp : 0 < p) : weakMixed p 0 = 0 := by
  dsimp [weakMixed, sliceMoment]
  simp only [Pi.zero_apply, enorm_zero, ENNReal.zero_rpow_of_pos hp, lintegral_zero,
    not_lt_zero', Set.setOf_false, measure_empty, mul_zero, iSup_const]
  exact ENNReal.zero_rpow_of_pos (inv_pos.mpr hp)

private lemma mixedK_fCE_le (s : ℝ) :
    mixedK s fCE ≤ min (ENNReal.ofReal s) 1 := by
  refine le_min ?_ ?_
  · refine iInf_le_of_le ⟨0, measurable_const⟩ ?_
    rw [weakMixed_zero (by norm_num), zero_add, sub_zero]
    calc
      ENNReal.ofReal s * weakMixed 3 fCE ≤ ENNReal.ofReal s * 1 := by
        gcongr
        exact weakMixed_fCE_le (by norm_num)
      _ = ENNReal.ofReal s := mul_one _
  · refine iInf_le_of_le ⟨fCE, fCE_measurable⟩ ?_
    rw [sub_self, weakMixed_zero (by norm_num), mul_zero, add_zero]
    exact weakMixed_fCE_le (by norm_num)

private lemma interpolationSquare_fCE_lt_top : interpolationSquare fCE < ⊤ := by
  dsimp [interpolationSquare]
  let g1 : ℝ → ℝ≥0∞ := (Ioc (0 : ℝ) 1).indicator (fun _ => (1 : ℝ≥0∞))
  let g2 : ℝ → ℝ≥0∞ := (Ioi (1 : ℝ)).indicator (fun s => ENNReal.ofReal (1 / s ^ 2))
  have hg1_meas : Measurable g1 := measurable_const.indicator measurableSet_Ioc
  have h_ptwise : ∀ s ∈ Ioi (0 : ℝ),
      (mixedK s fCE / ENNReal.ofReal s) ^ (2 : ℕ) ≤ g1 s + g2 s := by
    intro s hs
    have hs_pos : 0 < s := hs
    have hK := mixedK_fCE_le s
    by_cases hs1 : s ≤ 1
    · have h_mem : s ∈ Ioc (0 : ℝ) 1 := ⟨hs_pos, hs1⟩
      have h_le1 : mixedK s fCE / ENNReal.ofReal s ≤ 1 := by
        have h1 : mixedK s fCE ≤ ENNReal.ofReal s := le_trans hK (min_le_left _ _)
        exact ENNReal.div_le_of_le_mul (by simpa using h1)
      have h_pow : (mixedK s fCE / ENNReal.ofReal s) ^ (2 : ℕ) ≤ 1 := by
        calc
          (mixedK s fCE / ENNReal.ofReal s) ^ (2 : ℕ) ≤ (1 : ℝ≥0∞) ^ (2 : ℕ) := by gcongr
          _ = 1 := one_pow 2
      simpa [g1, h_mem] using le_trans h_pow le_self_add
    · have hs_gt1 : 1 < s := lt_of_not_ge hs1
      have h_mem : s ∈ Ioi (1 : ℝ) := hs_gt1
      have h1 : mixedK s fCE ≤ 1 := le_trans hK (min_le_right _ _)
      have h_div : mixedK s fCE / ENNReal.ofReal s ≤ 1 / ENNReal.ofReal s :=
        ENNReal.div_le_div_right h1 _
      have h_sq : (mixedK s fCE / ENNReal.ofReal s) ^ (2 : ℕ) ≤
          (1 / ENNReal.ofReal s) ^ (2 : ℕ) := by gcongr
      have h_eq : (1 / ENNReal.ofReal s) ^ (2 : ℕ) = ENNReal.ofReal (1 / s ^ 2) := by
        rw [one_div, ← ENNReal.ofReal_inv_of_pos hs_pos, ← ENNReal.ofReal_pow (by positivity)]
        congr 1
        ring
      rw [h_eq] at h_sq
      simpa [g2, h_mem] using le_trans h_sq le_add_self
  have h_int_le : (∫⁻ s in Ioi (0 : ℝ), (mixedK s fCE / ENNReal.ofReal s) ^ (2 : ℕ)) ≤
      (∫⁻ s in Ioi (0 : ℝ), g1 s) + (∫⁻ s in Ioi (0 : ℝ), g2 s) := by
    calc
      (∫⁻ s in Ioi (0 : ℝ), (mixedK s fCE / ENNReal.ofReal s) ^ (2 : ℕ))
          ≤ ∫⁻ s in Ioi (0 : ℝ), (g1 s + g2 s) := setLIntegral_mono' measurableSet_Ioi h_ptwise
      _ = (∫⁻ s in Ioi (0 : ℝ), g1 s) + (∫⁻ s in Ioi (0 : ℝ), g2 s) :=
            lintegral_add_left hg1_meas _
  have hg1_le : (∫⁻ s in Ioi (0 : ℝ), g1 s) ≤ 1 := by
    calc
      (∫⁻ s in Ioi (0 : ℝ), g1 s) ≤ ∫⁻ s : ℝ, g1 s := setLIntegral_le_lintegral _ _
      _ = volume (Ioc (0 : ℝ) 1) := by
            dsimp [g1]
            rw [lintegral_indicator measurableSet_Ioc, setLIntegral_const, one_mul]
      _ = 1 := by rw [Real.volume_Ioc, sub_zero, ENNReal.ofReal_one]
  have hg2_le : (∫⁻ s in Ioi (0 : ℝ), g2 s) ≤ 2 := by
    have h_cover : Ioi (1 : ℝ) ⊆ ⋃ n : ℕ, Ioc ((2 : ℝ) ^ n) ((2 : ℝ) ^ (n + 1)) := by
      intro s hs
      have hex : ∃ k : ℕ, s ≤ (2 : ℝ) ^ k := by
        have h_tend := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
        obtain ⟨k, hk⟩ := Filter.tendsto_atTop_atTop.mp h_tend s
        exact ⟨k, hk k le_rfl⟩
      classical
      let k₀ := Nat.find hex
      have hk₀_le : s ≤ (2 : ℝ) ^ k₀ := Nat.find_spec hex
      have hk₀_ne : k₀ ≠ 0 := by
        intro h0
        rw [h0, pow_zero] at hk₀_le
        linarith [Set.mem_Ioi.mp hs]
      obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hk₀_ne
      refine Set.mem_iUnion.mpr ⟨n, ?_, by rwa [← Nat.succ_eq_add_one, ← hn]⟩
      by_contra hle
      have h_le' : s ≤ (2 : ℝ) ^ n := le_of_not_gt hle
      have h_lt : n < k₀ := by omega
      exact (Nat.find_min hex h_lt) h_le'
    have h_step1 : (∫⁻ s in Ioi (0 : ℝ), g2 s) ≤
        ∫⁻ s in Ioi (1 : ℝ), ENNReal.ofReal (1 / s ^ 2) := by
      calc
        (∫⁻ s in Ioi (0 : ℝ), g2 s) ≤ ∫⁻ s : ℝ, g2 s := setLIntegral_le_lintegral _ _
        _ = ∫⁻ s in Ioi (1 : ℝ), ENNReal.ofReal (1 / s ^ 2) := by
              dsimp [g2]; rw [lintegral_indicator measurableSet_Ioi]
    have h_step2 : (∫⁻ s in Ioi (1 : ℝ), ENNReal.ofReal (1 / s ^ 2)) ≤
        ∑' n : ℕ, ∫⁻ s in Ioc ((2 : ℝ) ^ n) ((2 : ℝ) ^ (n + 1)), ENNReal.ofReal (1 / s ^ 2) := by
      calc
        (∫⁻ s in Ioi (1 : ℝ), ENNReal.ofReal (1 / s ^ 2))
            ≤ ∫⁻ s in ⋃ n : ℕ, Ioc ((2 : ℝ) ^ n) ((2 : ℝ) ^ (n + 1)), ENNReal.ofReal (1 / s ^ 2) :=
              lintegral_mono_set h_cover
        _ ≤ ∑' n : ℕ, ∫⁻ s in Ioc ((2 : ℝ) ^ n) ((2 : ℝ) ^ (n + 1)), ENNReal.ofReal (1 / s ^ 2) :=
              lintegral_iUnion_le _ _
    have h_term : ∀ n : ℕ,
        (∫⁻ s in Ioc ((2 : ℝ) ^ n) ((2 : ℝ) ^ (n + 1)), ENNReal.ofReal (1 / s ^ 2)) ≤
          (2⁻¹ : ℝ≥0∞) ^ n := by
      intro n
      have h_bd : ∀ s ∈ Ioc ((2 : ℝ) ^ n) ((2 : ℝ) ^ (n + 1)),
          ENNReal.ofReal (1 / s ^ 2) ≤ ENNReal.ofReal (1 / ((2 : ℝ) ^ n) ^ 2) := by
        intro s hs
        apply ENNReal.ofReal_le_ofReal
        apply one_div_le_one_div_of_le (by positivity)
        gcongr
        exact hs.1.le
      calc
        (∫⁻ s in Ioc ((2 : ℝ) ^ n) ((2 : ℝ) ^ (n + 1)), ENNReal.ofReal (1 / s ^ 2))
            ≤ ∫⁻ _ in Ioc ((2 : ℝ) ^ n) ((2 : ℝ) ^ (n + 1)),
                ENNReal.ofReal (1 / ((2 : ℝ) ^ n) ^ 2) :=
              setLIntegral_mono' measurableSet_Ioc h_bd
        _ = ENNReal.ofReal (1 / ((2 : ℝ) ^ n) ^ 2) *
              volume (Ioc ((2 : ℝ) ^ n) ((2 : ℝ) ^ (n + 1))) := by
              rw [setLIntegral_const]
        _ = ENNReal.ofReal (1 / ((2 : ℝ) ^ n) ^ 2) * ENNReal.ofReal ((2 : ℝ) ^ n) := by
              congr 1
              rw [Real.volume_Ioc]
              have h_sub : (2 : ℝ) ^ (n + 1) - (2 : ℝ) ^ n = (2 : ℝ) ^ n := by
                rw [pow_succ]; ring
              rw [h_sub]
        _ = (2⁻¹ : ℝ≥0∞) ^ n := by
              rw [← ENNReal.ofReal_mul (by positivity)]
              have h_eq : (1 / ((2 : ℝ) ^ n) ^ 2) * (2 : ℝ) ^ n = (2⁻¹ : ℝ) ^ n := by
                rw [inv_pow]; field_simp
              rw [h_eq, ENNReal.ofReal_pow (by norm_num)]
              congr 1
              rw [ENNReal.ofReal_inv_of_pos (by norm_num)]
              simp
    calc
      (∫⁻ s in Ioi (0 : ℝ), g2 s) ≤
          ∑' n : ℕ, ∫⁻ s in Ioc ((2 : ℝ) ^ n) ((2 : ℝ) ^ (n + 1)), ENNReal.ofReal (1 / s ^ 2) :=
            le_trans h_step1 h_step2
      _ ≤ ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ n := ENNReal.tsum_le_tsum h_term
      _ = 2 := by
            have hsub : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ := by
              rw [← ENNReal.inv_two_add_inv_two, ENNReal.add_sub_cancel_right (by norm_num)]
            rw [ENNReal.tsum_geometric, hsub, inv_inv]
  have h_sum_le : (∫⁻ s in Ioi (0 : ℝ), (mixedK s fCE / ENNReal.ofReal s) ^ (2 : ℕ)) ≤ 1 + 2 :=
    le_trans h_int_le (add_le_add hg1_le hg2_le)
  exact lt_of_le_of_lt h_sum_le (by norm_num)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_264811.main) := by
  intro hmain
  have h_in_left : fCE ∈ {f : ℝ × ℝ → ℝ | Measurable f ∧ interpolationSquare f < ⊤} :=
    ⟨fCE_measurable, interpolationSquare_fCE_lt_top⟩
  rw [hmain] at h_in_left
  have h_lt := h_in_left.2
  rw [mixedSquare_fCE_eq_top] at h_lt
  exact lt_irrefl ⊤ h_lt
