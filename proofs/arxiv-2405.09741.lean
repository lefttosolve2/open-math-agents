import OMAStatements.S_arxiv_2405_09741

open OMA.S_arxiv_2405_09741

private lemma pmf_ne_top (μ : PMF ℕ) (k : ℕ) : μ k ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (μ.coe_le_one k)

private lemma tail_ne_top (μ : PMF ℕ) : μ.toMeasure (Set.Ici 2) ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (MeasureTheory.prob_le_one (μ := μ.toMeasure))

private lemma mass_add_tail_eq_one (μ : PMF ℕ) :
    mass μ 0 + mass μ 1 + tailMass μ = 1 := by
  have hdisj : Disjoint (({0, 1} : Finset ℕ) : Set ℕ) (Set.Ici 2) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, Set.mem_Ici] at hx1 hx2
    omega
  have hunion : (({0, 1} : Finset ℕ) : Set ℕ) ∪ Set.Ici 2 = Set.univ := by
    ext x
    simp only [Set.mem_union, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, Set.mem_Ici, Set.mem_univ, iff_true]
    omega
  have hmeas : μ.toMeasure (({0, 1} : Finset ℕ) : Set ℕ) + μ.toMeasure (Set.Ici 2) = 1 := by
    rw [← MeasureTheory.measure_union hdisj measurableSet_Ici, hunion, MeasureTheory.measure_univ]
  have hfin : μ.toMeasure (({0, 1} : Finset ℕ) : Set ℕ) = μ 0 + μ 1 := by
    rw [PMF.toMeasure_apply_finset]
    simp
  rw [hfin] at hmeas
  have hreal := congrArg ENNReal.toReal hmeas
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨pmf_ne_top μ 0, pmf_ne_top μ 1⟩) (tail_ne_top μ),
    ENNReal.toReal_add (pmf_ne_top μ 0) (pmf_ne_top μ 1), ENNReal.toReal_one] at hreal
  exact hreal

private lemma mass_nonneg (μ : PMF ℕ) (k : ℕ) : 0 ≤ mass μ k := ENNReal.toReal_nonneg
private lemma tail_nonneg (μ : PMF ℕ) : 0 ≤ tailMass μ := ENNReal.toReal_nonneg

private lemma mass_binaryStep_one_le (μ : PMF ℕ) :
    mass (binaryStep μ) 1 ≤ (mass μ 1) ^ 2 + 2 * mass μ 0 * tailMass μ := by
  have hstep : binaryStep μ 1 = μ 0 * μ 2 + μ 1 * μ 1 + μ 2 * μ 0 := by
    unfold binaryStep
    rw [PMF.bind_apply]
    have hinner : ∀ x : ℕ, μ x * (μ.map fun y => x + y - 1) 1 =
        if x = 0 then μ 0 * μ 2
        else if x = 1 then μ 1 * μ 1
        else if x = 2 then μ 2 * μ 0
        else 0 := by
      intro x
      rw [PMF.map_apply]
      by_cases hx0 : x = 0
      · subst hx0
        simp only [↓reduceIte]
        congr 1
        exact (tsum_congr fun y => by split_ifs <;> first | rfl | omega).trans (tsum_ite_eq 2 μ)
      · by_cases hx1 : x = 1
        · subst hx1
          simp only [hx0, ↓reduceIte]
          congr 1
          exact (tsum_congr fun y => by split_ifs <;> first | rfl | omega).trans (tsum_ite_eq 1 μ)
        · by_cases hx2 : x = 2
          · subst hx2
            simp only [hx0, hx1, ↓reduceIte]
            congr 1
            exact (tsum_congr fun y => by split_ifs <;> first | rfl | omega).trans (tsum_ite_eq 0 μ)
          · simp only [hx0, hx1, hx2, ↓reduceIte]
            refine (congrArg (μ x * ·) ((tsum_congr fun y => by
              split_ifs <;> first | rfl | omega).trans tsum_zero)).trans (mul_zero _)
    simp_rw [hinner]
    rw [tsum_eq_sum (s := Finset.range 3)]
    · simp [Finset.sum_range_succ]
    · intro x hx
      simp only [Finset.mem_range] at hx
      have h0 : x ≠ 0 := by omega
      have h1 : x ≠ 1 := by omega
      have h2 : x ≠ 2 := by omega
      simp [h0, h1, h2]
  have h2_le : μ 2 ≤ μ.toMeasure (Set.Ici 2) := by
    rw [← μ.toMeasure_apply_singleton 2 (measurableSet_singleton 2)]
    exact MeasureTheory.measure_mono (Set.singleton_subset_iff.mpr (le_refl (2 : ℕ)))
  have hstep_real : mass (binaryStep μ) 1 =
      mass μ 0 * mass μ 2 + mass μ 1 * mass μ 1 + mass μ 2 * mass μ 0 := by
    unfold mass
    rw [hstep,
      ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (pmf_ne_top μ 0) (pmf_ne_top μ 2),
        ENNReal.mul_ne_top (pmf_ne_top μ 1) (pmf_ne_top μ 1)⟩)
        (ENNReal.mul_ne_top (pmf_ne_top μ 2) (pmf_ne_top μ 0)),
      ENNReal.toReal_add (ENNReal.mul_ne_top (pmf_ne_top μ 0) (pmf_ne_top μ 2))
        (ENNReal.mul_ne_top (pmf_ne_top μ 1) (pmf_ne_top μ 1)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul]
  have h2_real : mass μ 2 ≤ tailMass μ :=
    ENNReal.toReal_mono (tail_ne_top μ) h2_le
  have h0_nn := mass_nonneg μ 0
  nlinarith

private lemma binaryStep_le_half_of_le_two_thirds (μ : PMF ℕ) (h : mass μ 1 ≤ 2 / 3) :
    mass (binaryStep μ) 1 ≤ 1 / 2 := by
  have h1 := mass_binaryStep_one_le μ
  have hsum := mass_add_tail_eq_one μ
  have hb := mass_nonneg μ 1
  nlinarith [sq_nonneg (mass μ 0 - tailMass μ), mul_nonneg hb (by linarith : (0 : ℝ) ≤ 2 - 3 * mass μ 1)]

private lemma tailMass_binaryStep_ge (μ : PMF ℕ) :
    2 * mass μ 1 * tailMass μ ≤ tailMass (binaryStep μ) := by
  have henn : μ 1 * μ.toMeasure (Set.Ici 2) + μ.toMeasure (Set.Ici 2) * μ 1 ≤
      (binaryStep μ).toMeasure (Set.Ici 2) := by
    unfold binaryStep
    rw [PMF.toMeasure_bind_apply (hs := measurableSet_Ici)]
    let f : ℕ → ENNReal := fun x =>
      if x = 1 then μ 1 * μ.toMeasure (Set.Ici 2) else 0
    let g : ℕ → ENNReal := fun x =>
      (Set.Ici 2).indicator (fun x => μ x * μ 1) x
    have hle : ∀ x : ℕ, f x + g x ≤ μ x * (μ.map fun y => x + y - 1).toMeasure (Set.Ici 2) := by
      intro x
      rw [PMF.toMeasure_map_apply (hf := measurable_of_countable _) (hs := measurableSet_Ici)]
      by_cases hx1 : x = 1
      · subst hx1
        have hnot : (1 : ℕ) ∉ Set.Ici 2 := by simp
        simp only [f, g, ↓reduceIte, Set.indicator_of_notMem hnot, add_zero]
        have hpre : (fun y : ℕ => 1 + y - 1) ⁻¹' Set.Ici 2 = Set.Ici 2 := by
          ext y; simp only [Set.mem_preimage, Set.mem_Ici]; omega
        rw [hpre]
      · by_cases hx2 : x ∈ Set.Ici 2
        · simp only [f, g, hx1, ↓reduceIte, zero_add, Set.indicator_of_mem hx2]
          refine mul_le_mul_of_nonneg_left ?_ bot_le
          rw [← μ.toMeasure_apply_singleton 1 (measurableSet_singleton 1)]
          refine MeasureTheory.measure_mono ?_
          intro y hy
          simp only [Set.mem_singleton_iff] at hy
          subst hy
          simp only [Set.mem_preimage, Set.mem_Ici] at hx2 ⊢
          omega
        · simp only [f, g, hx1, ↓reduceIte, Set.indicator_of_notMem hx2, add_zero]
          exact bot_le
    have hsum_fg : (∑' x, f x) + (∑' x, g x) =
        μ 1 * μ.toMeasure (Set.Ici 2) + μ.toMeasure (Set.Ici 2) * μ 1 := by
      congr 1
      · exact tsum_ite_eq 1 _
      · dsimp only [g]
        have hmul : (fun x : ℕ => (Set.Ici 2).indicator (fun x => μ x * μ 1) x) =
            fun x => (Set.Ici 2).indicator μ x * μ 1 := by
          funext x
          by_cases hx : x ∈ Set.Ici 2
          · simp [Set.indicator_of_mem hx]
          · simp [Set.indicator_of_notMem hx]
        rw [hmul, ENNReal.tsum_mul_right, ← PMF.toMeasure_apply_eq_tsum]
    calc
      μ 1 * μ.toMeasure (Set.Ici 2) + μ.toMeasure (Set.Ici 2) * μ 1
          = (∑' x, f x) + (∑' x, g x) := hsum_fg.symm
      _ = ∑' x, (f x + g x) := ENNReal.tsum_add.symm
      _ ≤ ∑' x, μ x * (μ.map fun y => x + y - 1).toMeasure (Set.Ici 2) := ENNReal.tsum_le_tsum hle
  have hreal := ENNReal.toReal_mono (tail_ne_top (binaryStep μ)) henn
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top (pmf_ne_top μ 1) (tail_ne_top μ))
      (ENNReal.mul_ne_top (tail_ne_top μ) (pmf_ne_top μ 1)),
    ENNReal.toReal_mul, ENNReal.toReal_mul] at hreal
  unfold mass tailMass at *
  linarith

private lemma initial_mass_one (ν : PMF ℕ) (p : NNReal) (hp : p ≤ 1) :
    mass (initial ν p hp) 1 = (p : ℝ) * mass ν 1 := by
  have henn : initial ν p hp 1 = (p : ENNReal) * ν 1 := by
    unfold initial
    rw [PMF.bind_apply, tsum_bool]
    simp [PMF.ofFintype_apply, PMF.pure_apply]
  unfold mass
  rw [henn, ENNReal.toReal_mul, ENNReal.coe_toReal]

private lemma initial_tailMass (ν : PMF ℕ) (p : NNReal) (hp : p ≤ 1) :
    tailMass (initial ν p hp) = (p : ℝ) * tailMass ν := by
  have henn : (initial ν p hp).toMeasure (Set.Ici 2) = (p : ENNReal) * ν.toMeasure (Set.Ici 2) := by
    unfold initial
    rw [PMF.toMeasure_bind_apply (hs := measurableSet_Ici), tsum_bool]
    have h0 : (PMF.pure (0 : ℕ)).toMeasure (Set.Ici 2) = 0 := by
      rw [PMF.toMeasure_apply_eq_zero_iff _ measurableSet_Ici]
      rw [Set.disjoint_left]
      intro x hx1 hx2
      simp only [PMF.support_pure, Set.mem_singleton_iff, Set.mem_Ici] at hx1 hx2
      omega
    simp [PMF.ofFintype_apply, h0]
  unfold tailMass
  rw [henn, ENNReal.toReal_mul, ENNReal.coe_toReal]

private lemma pow_ratio_bound : ∀ n : ℕ, 1 ≤ n →
    (5 / 4 : ℝ) ^ n ≤ 2 * (4 / 3 : ℝ) ^ (n - 1) := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction m with
  | zero => norm_num
  | succ m ih =>
    have hstep : 1 + (m + 1) - 1 = (1 + m - 1) + 1 := by omega
    rw [hstep, pow_succ, show 1 + (m + 1) = (1 + m) + 1 by omega, pow_succ]
    have hnn : (0 : ℝ) ≤ (4 / 3 : ℝ) ^ (1 + m - 1) := by positivity
    nlinarith [ih (by omega)]

theorem OMA.solution : type_of% @OMA.S_arxiv_2405_09741.main := by
  intro ν p hp _ hc n hn
  let μ₀ := initial ν p hp
  by_contra hgt
  push_neg at hgt
  have hn1 : 1 ≤ n := by omega
  have hall : ∀ k : ℕ, k < n → (2 / 3 : ℝ) < mass (binaryStep^[k] μ₀) 1 := by
    have hdown : ∀ d : ℕ, d < n → (2 / 3 : ℝ) < mass (binaryStep^[n - 1 - d] μ₀) 1 := by
      intro d
      induction d with
      | zero =>
        intro _
        by_contra hle
        push_neg at hle
        have hhalf := binaryStep_le_half_of_le_two_thirds (binaryStep^[n - 1] μ₀) hle
        have heq : binaryStep (binaryStep^[n - 1] μ₀) = binaryStep^[n] μ₀ := by
          rw [← Function.iterate_succ_apply' binaryStep (n - 1) μ₀, show (n - 1).succ = n by omega]
        rw [heq] at hhalf
        linarith
      | succ d ih =>
        intro hd
        have hprev := ih (by omega)
        by_contra hle
        push_neg at hle
        have hhalf := binaryStep_le_half_of_le_two_thirds (binaryStep^[n - 1 - (d + 1)] μ₀) hle
        have heq : binaryStep (binaryStep^[n - 1 - (d + 1)] μ₀) = binaryStep^[n - 1 - d] μ₀ := by
          rw [← Function.iterate_succ_apply' binaryStep (n - 1 - (d + 1)) μ₀,
            show (n - 1 - (d + 1)).succ = n - 1 - d by omega]
        rw [heq] at hhalf
        linarith
    intro k hk
    have h := hdown (n - 1 - k) (by omega)
    have heq : n - 1 - (n - 1 - k) = k := by omega
    rwa [heq] at h
  have hb0 : (2 / 3 : ℝ) < mass μ₀ 1 := hall 0 (by omega)
  have hp_gt : (2 / 3 : ℝ) < (p : ℝ) := by
    rw [initial_mass_one ν p hp] at hb0
    have hν1 : mass ν 1 ≤ 1 := by
      have h := mass_add_tail_eq_one ν
      linarith [mass_nonneg ν 0, tail_nonneg ν]
    have hp0 : (0 : ℝ) ≤ (p : ℝ) := p.coe_nonneg
    nlinarith
  have hc0 : (2 / 3 : ℝ) * tailMass ν < tailMass μ₀ := by
    rw [initial_tailMass ν p hp]
    exact mul_lt_mul_of_pos_right hp_gt hc
  have hgrow : ∀ k : ℕ, k ≤ n - 1 →
      (4 / 3 : ℝ) ^ k * ((2 / 3 : ℝ) * tailMass ν) < tailMass (binaryStep^[k] μ₀) := by
    intro k
    induction k with
    | zero =>
      intro _
      simpa using hc0
    | succ k ih =>
      intro hk
      have ih' := ih (by omega)
      have hbk := hall k (by omega)
      have hstep := tailMass_binaryStep_ge (binaryStep^[k] μ₀)
      rw [← Function.iterate_succ_apply' binaryStep k μ₀] at hstep
      have ht_pos : 0 < tailMass (binaryStep^[k] μ₀) :=
        lt_of_lt_of_le (by positivity) ih'.le
      have h1 : (4 / 3 : ℝ) * tailMass (binaryStep^[k] μ₀) <
          2 * mass (binaryStep^[k] μ₀) 1 * tailMass (binaryStep^[k] μ₀) := by
        nlinarith
      have h2 : (4 / 3 : ℝ) ^ (k + 1) * ((2 / 3 : ℝ) * tailMass ν) <
          (4 / 3 : ℝ) * tailMass (binaryStep^[k] μ₀) := by
        rw [pow_succ']
        have : (4 / 3 : ℝ) * ((4 / 3 : ℝ) ^ k * ((2 / 3 : ℝ) * tailMass ν)) <
            (4 / 3 : ℝ) * tailMass (binaryStep^[k] μ₀) :=
          mul_lt_mul_of_pos_left ih' (by norm_num)
        linarith
      linarith
  have hfinal := hgrow (n - 1) le_rfl
  have hlog : Real.logb (5 / 4) (1 / tailMass ν) < (n : ℝ) := by
    have hfl : Real.logb (5 / 4) (1 / tailMass ν) < (⌊Real.logb (5 / 4) (1 / tailMass ν)⌋₊ : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hn_r : ((⌊Real.logb (5 / 4) (1 / tailMass ν)⌋₊ + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast hn
    push_cast at hn_r
    linarith
  have hpow_gt : 1 / tailMass ν < (5 / 4 : ℝ) ^ n := by
    have h1 : (5 / 4 : ℝ) ^ (Real.logb (5 / 4) (1 / tailMass ν)) < (5 / 4 : ℝ) ^ (n : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hlog
    rw [Real.rpow_logb (by norm_num) (by norm_num) (div_pos one_pos hc), Real.rpow_natCast] at h1
    exact h1
  have hprod_gt : 1 < (5 / 4 : ℝ) ^ n * tailMass ν := by
    have := mul_lt_mul_of_pos_right hpow_gt hc
    rwa [div_mul_cancel₀ _ hc.ne'] at this
  have hrat := pow_ratio_bound n hn1
  have htail_gt : (1 / 3 : ℝ) < tailMass (binaryStep^[n - 1] μ₀) := by
    have h1 : (1 / 3 : ℝ) * ((5 / 4 : ℝ) ^ n * tailMass ν) ≤
        (4 / 3 : ℝ) ^ (n - 1) * ((2 / 3 : ℝ) * tailMass ν) := by
      have := mul_le_mul_of_nonneg_right hrat (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3) hc.le)
      linarith
    linarith
  have hlast_b := hall (n - 1) (by omega)
  have hsum := mass_add_tail_eq_one (binaryStep^[n - 1] μ₀)
  have h0_nn := mass_nonneg (binaryStep^[n - 1] μ₀) 0
  linarith
