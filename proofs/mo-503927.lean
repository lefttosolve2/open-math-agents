import OMAStatements.S_mo_503927

open Set Filter MeasureTheory
open scoped Topology

private theorem slab_bound (g : ℕ → ℝ → ℝ) {C a b η : ℝ} {M : ℕ}
    (hC : 0 < C) (hM : 0 < M) (hη : 0 ≤ η)
    (hδ : 4 * C * (b - a) ≤ Real.log (3 / 2))
    (hcont : ∀ i, 1 ≤ i → i ≤ M → ContinuousOn (g i) (Icc a b))
    (hbnd : ∀ i, 1 ≤ i → i ≤ M → ∀ t ∈ Icc a b, g i t ∈ Icc 0 2)
    (hrec : ∀ i, 1 ≤ i → i < M → ∀ t ∈ Icc a b,
      g i t ≤ C * i * (∫ u in a..t, (g (i + 1) u + g i u)) + η) :
    ∀ n, 1 ≤ n → n ≤ M → ∀ t ∈ Icc a b,
      g n t ≤ (2 : ℝ) ^ (n + 1) * (3 / 4 : ℝ) ^ M +
        4 * η * ((2 : ℝ) ^ n * (3 / 2 : ℝ) ^ M) := by
  let L : ℝ := 4 * C * M
  have hL : 0 < L := by dsimp [L]; positivity
  let w (i : ℕ) (t : ℝ) := (2 : ℝ)^i * Real.exp (L * (t - a))
  have hwpos (i : ℕ) (t : ℝ) : 0 < w i t := by dsimp [w]; positivity
  have hwone (i : ℕ) {t : ℝ} (ht : a ≤ t) : 1 ≤ w i t := by
    have hp : 1 ≤ (2 : ℝ)^i := one_le_pow₀ (by norm_num)
    have he : 1 ≤ Real.exp (L * (t - a)) :=
      Real.one_le_exp (mul_nonneg hL.le (sub_nonneg.mpr ht))
    exact one_le_mul_of_one_le_of_one_le hp he
  let A := insert 0 { x : ℝ | ∃ i, 1 ≤ i ∧ i ≤ M ∧
    ∃ t ∈ Icc a b, x = g i t / w i t }
  let s := sSup A
  have hbd : BddAbove A := by
    refine ⟨2, ?_⟩
    intro x hx
    rcases mem_insert_iff.mp hx with rfl | ⟨i, hi, hiM, t, ht, rfl⟩
    · norm_num
    · apply (div_le_iff₀ (hwpos i t)).2
      have := hwone i ht.1
      linarith [(hbnd i hi hiM t ht).2]
  have hs : 0 ≤ s := le_csSup hbd (mem_insert 0 _)
  have hgs (i : ℕ) (hi : 1 ≤ i) (hiM : i ≤ M) (t : ℝ) (ht : t ∈ Icc a b) :
      g i t ≤ s * w i t :=
    (div_le_iff₀ (hwpos i t)).1 (le_csSup hbd (mem_insert_of_mem _ ⟨i, hi, hiM, t, ht, rfl⟩))
  have hstep (i : ℕ) (hi : 1 ≤ i) (hiM : i < M) (t : ℝ) (ht : t ∈ Icc a b) :
      g i t / w i t ≤ 3 / 4 * s + η := by
    have hi1 : 1 ≤ i + 1 := Nat.succ_le_succ (Nat.zero_le i)
    have hi1M : i + 1 ≤ M := hiM
    have hu (u : ℝ) (hu : u ∈ Icc a t) : g (i + 1) u + g i u ≤
        (3 * s * (2 : ℝ)^i) * Real.exp (L * (u - a)) := by
      have hu' : u ∈ Icc a b := ⟨hu.1, hu.2.trans ht.2⟩
      have h := add_le_add (hgs (i + 1) hi1 hi1M u hu')
        (hgs i hi hiM.le u hu')
      calc
        _ ≤ s * w (i + 1) u + s * w i u := h
        _ = _ := by
          dsimp [w]
          rw [pow_succ]
          ring
    have hgInt : IntervalIntegrable (fun u => g (i + 1) u + g i u) volume a t :=
      (((hcont (i + 1) hi1 hi1M).add (hcont i hi hiM.le)).mono
        (show uIcc a t ⊆ Icc a b by
          rw [uIcc_of_le ht.1]
          exact Icc_subset_Icc_right ht.2)).intervalIntegrable
    have heCont : Continuous (fun u : ℝ => Real.exp (L * (u - a))) := by fun_prop
    have hint := intervalIntegral.integral_mono_on ht.1 hgInt
      ((continuous_const.mul heCont).intervalIntegrable a t) hu
    have heval : (∫ u in a..t, Real.exp (L * (u - a))) =
        (Real.exp (L * (t - a)) - 1) / L := by
      rw [intervalIntegral.integral_comp_sub_right (f := fun x => Real.exp (L * x)),
        intervalIntegral.integral_comp_mul_left (f := Real.exp) hL.ne', integral_exp]
      simp [div_eq_mul_inv, mul_comm]
    change (∫ u in a..t, (g (i + 1) u + g i u)) ≤
      (∫ u in a..t, (3 * s * (2 : ℝ)^i) * Real.exp (L * (u - a))) at hint
    rw [intervalIntegral.integral_const_mul, heval] at hint
    have hexp : (Real.exp (L * (t - a)) - 1) / L ≤
        Real.exp (L * (t - a)) / L := by gcongr; linarith
    have hci : C * (i : ℝ) ≤ L / 4 := by
      have hic : (i : ℝ) ≤ M := by exact_mod_cast hiM.le
      dsimp [L]
      nlinarith [mul_le_mul_of_nonneg_left hic hC.le]
    have hcalc : C * (i : ℝ) * (∫ u in a..t, (g (i + 1) u + g i u)) ≤
        (3 / 4 * s) * w i t := calc
      _ ≤ C * (i : ℝ) * ((3 * s * (2 : ℝ)^i) * (Real.exp (L * (t - a)) / L)) := by
        gcongr
        exact hint.trans (mul_le_mul_of_nonneg_left hexp (by positivity))
      _ ≤ (L / 4) * ((3 * s * (2 : ℝ)^i) * (Real.exp (L * (t - a)) / L)) := by gcongr
      _ = _ := by dsimp [w]; field_simp <;> ring
    apply (div_le_iff₀ (hwpos i t)).2
    have hηw : η ≤ η * w i t := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hwone i ht.1) hη
    calc
      _ ≤ C * (i : ℝ) * (∫ u in a..t, (g (i + 1) u + g i u)) + η := hrec i hi hiM t ht
      _ ≤ (3 / 4 * s) * w i t + η * w i t := add_le_add hcalc hηw
      _ = _ := by ring
  have hsbound : s ≤ 2 / (2 : ℝ)^M + 4 * η := by
    have hmax : s ≤ max (2 / (2 : ℝ)^M) (3 / 4 * s + η) := by
      apply csSup_le ⟨0, mem_insert 0 _⟩
      intro x hx
      rcases mem_insert_iff.mp hx with rfl | ⟨i, hi, hiM, t, ht, rfl⟩
      · exact (by positivity : (0 : ℝ) ≤ 2 / (2 : ℝ)^M).trans (le_max_left _ _)
      · rcases eq_or_lt_of_le hiM with rfl | hiM'
        · apply le_trans _ (le_max_left _ _)
          rw [div_le_div_iff₀ (hwpos i t) (by positivity)]
          have he := Real.one_le_exp (mul_nonneg hL.le (sub_nonneg.mpr ht.1))
          dsimp [w]
          nlinarith [mul_le_mul_of_nonneg_right (hbnd i hi (le_refl i) t ht).2
            (show 0 ≤ (2 : ℝ)^i by positivity),
            mul_le_mul_of_nonneg_left he (show 0 ≤ (2 : ℝ)^i by positivity)]
        · exact (hstep i hi hiM' t ht).trans (le_max_right _ _)
    rcases le_max_iff.mp hmax with h | h
    · linarith
    · linarith [show (0 : ℝ) ≤ 2 / (2 : ℝ)^M by positivity]
  intro n hn hnM t ht
  have he : Real.exp (L * (t - a)) ≤ (3 / 2 : ℝ)^M := by
    have ht' : 4 * C * (t - a) ≤ Real.log (3 / 2) :=
      (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 a) (by positivity)).trans hδ
    have hx := mul_le_mul_of_nonneg_right ht' (Nat.cast_nonneg (α := ℝ) M)
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 3 / 2), ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    dsimp [L]
    nlinarith
  calc
    g n t ≤ s * w n t := hgs n hn hnM t ht
    _ ≤ (2 / (2 : ℝ)^M + 4 * η) * ((2 : ℝ)^n * (3 / 2 : ℝ)^M) := by
      dsimp [w]
      gcongr
    _ = _ := by
      have hratio : (3 / 4 : ℝ)^M = (3 / 2 : ℝ)^M / (2 : ℝ)^M := by
        rw [← div_pow]
        congr 1
        norm_num
      rw [hratio, pow_succ (2 : ℝ) n]
      ring

private theorem forcing_small {C T : ℝ} (hC : 0 < C) (hT : 0 ≤ T)
    (i : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, C * (i : ℝ)^2 / Real.sqrt (N - i : ℕ) * T ≤ ε := by
  let A := C * (i : ℝ)^2 * T
  have hA : 0 ≤ A := by dsimp [A]; positivity
  obtain ⟨k, hk⟩ := exists_nat_gt ((A / ε)^2 + 1)
  filter_upwards [eventually_ge_atTop (k + i)] with N hN
  have hki : (k : ℝ) ≤ (↑(N - i : ℕ) : ℝ) := by exact_mod_cast (show k ≤ N - i by omega)
  have hsq : (A / ε)^2 < (↑(N - i : ℕ) : ℝ) := by linarith
  have hpos : 0 < (↑(N - i : ℕ) : ℝ) := lt_of_le_of_lt (sq_nonneg _) hsq
  have hsqrt := Real.sq_sqrt hpos.le
  have hsqrtp := Real.sqrt_pos.2 hpos
  have hr : A / ε < Real.sqrt (N - i : ℕ) := by
    by_contra! hn
    have h := pow_le_pow_left₀ hsqrtp.le hn 2
    linarith
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ hsqrtp).2
  have hr' := (div_lt_iff₀ hε).1 hr
  dsimp [A] at hr'
  nlinarith

theorem OMA.solution : type_of% @OMA.S_mo_503927.main := by
  intro T C hT hC f hf hrec n hn t ht
  let δ : ℝ := Real.log (3 / 2) / (4 * C)
  have hδ : 0 < δ := div_pos (Real.log_pos (by norm_num)) (by positivity)
  let endpoint (k : ℕ) := min T ((k : ℝ) * δ)
  have hend (k : ℕ) : 0 ≤ endpoint k ∧ endpoint k ≤ T :=
    ⟨le_min hT (by positivity), min_le_left _ _⟩
  have huniform (k : ℕ) : ∀ i : ℕ, 1 ≤ i → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ N : ℕ in atTop, ∀ u ∈ Icc 0 (endpoint k), f N i u ≤ ε := by
    induction k with
    | zero =>
      intro i hi ε hε
      filter_upwards [eventually_ge_atTop i] with N hNi u hu
      have heq : u = 0 := by
        have : endpoint 0 = 0 := by simp [endpoint, hT]
        exact le_antisymm (this ▸ hu.2) hu.1
      simpa [heq, (hf N i hi hNi).2.2] using hε.le
    | succ k ih =>
      intro i hi ε hε
      have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num : (3 / 4 : ℝ) < 1)).const_mul
        ((2 : ℝ)^(i + 1))
      have hsmall : ∀ᶠ M : ℕ in atTop,
          (2 : ℝ)^(i + 1) * (3 / 4 : ℝ)^M < ε / 2 := by
        exact hpow.eventually (p := fun x => x < ε / 2) (by
          change Iio (ε / 2) ∈ nhds ((2 : ℝ) ^ (i + 1) * 0)
          rw [mul_zero]
          exact Iio_mem_nhds (half_pos hε))
      obtain ⟨M, hMi, hMsmall⟩ := ((eventually_ge_atTop i).and hsmall).exists
      have hM : 0 < M := by omega
      let η := ε / (8 * ((2 : ℝ)^i * (3 / 2 : ℝ)^M))
      have hη : 0 < η := by dsimp [η]; positivity
      let e := min ε (η / (4 * C * M * (T + 1)))
      have he : 0 < e := lt_min hε (div_pos hη (by positivity))
      let a := endpoint k
      let b := endpoint (k + 1)
      have ha : 0 ≤ a := (hend k).1
      have hb : b ≤ T := (hend (k + 1)).2
      have hca : (k : ℝ) * δ ≤ ((k + 1 : ℕ) : ℝ) * δ := by push_cast; nlinarith
      have hab : a ≤ b := min_le_min_left _ hca
      have hwidth : 4 * C * (b - a) ≤ Real.log (3 / 2) := by
        have hd : b - a ≤ δ := by
          dsimp [a, b, endpoint]
          push_cast
          rcases le_total T ((k : ℝ) * δ) with h | h
          · rw [min_eq_left h]
            linarith [min_le_left T (((k : ℝ) + 1) * δ)]
          · rw [min_eq_right h]
            linarith [min_le_right T (((k : ℝ) + 1) * δ)]
        have heq : 4 * C * δ = Real.log (3 / 2) := by
          dsimp [δ]
          field_simp
        calc
          _ ≤ 4 * C * δ := mul_le_mul_of_nonneg_left hd (by positivity)
          _ = _ := heq
      have hold : ∀ᶠ N : ℕ in atTop, ∀ j ∈ Finset.Icc 1 M,
          ∀ u ∈ Icc 0 a, f N j u ≤ e := by
        rw [eventually_all_finset]
        intro j hj
        exact ih j (Finset.mem_Icc.mp hj).1 e he
      have hforce : ∀ᶠ N : ℕ in atTop, ∀ j ∈ Finset.Icc 1 M,
          C * (j : ℝ)^2 / Real.sqrt (N - j : ℕ) * T ≤ η / 2 := by
        rw [eventually_all_finset]
        intro j _
        exact forcing_small hC hT j (by positivity)
      filter_upwards [eventually_ge_atTop M, hold, hforce] with N hNM hOld hForce u hu
      by_cases hua : u ≤ a
      · exact (hOld i (Finset.mem_Icc.mpr ⟨hi,hMi⟩) u ⟨hu.1,hua⟩).trans (min_le_left _ _)
      have hdom : Icc a b ⊆ Icc 0 T := Icc_subset_Icc ha hb
      have hsrec : ∀ j, 1 ≤ j → j < M → ∀ v ∈ Icc a b,
          f N j v ≤ C * j * (∫ x in a..v, (f N (j + 1) x + f N j x)) + η := by
        intro j hj hjM v hv
        have hcv : ContinuousOn (fun x => f N (j + 1) x + f N j x) (Icc 0 T) :=
          (hf N (j + 1) (by omega) (by omega)).1.add (hf N j hj (by omega)).1
        have hInt0 := (hcv.mono (show uIcc 0 a ⊆ Icc 0 T by
          rw [uIcc_of_le ha]
          exact Icc_subset_Icc_right (hab.trans hb))).intervalIntegrable (μ := volume)
        have hInt1 := (hcv.mono (show uIcc a v ⊆ Icc 0 T by
          rw [uIcc_of_le hv.1]
          exact Icc_subset_Icc ha (hv.2.trans hb))).intervalIntegrable (μ := volume)
        have hpre : (∫ x in 0..a, (f N (j + 1) x + f N j x)) ≤ 2 * e * a := by
          calc
            _ ≤ ∫ x in 0..a, 2 * e :=
              intervalIntegral.integral_mono_on ha hInt0 intervalIntegrable_const (by
                intro x hx
                have h₁ := hOld j (Finset.mem_Icc.mpr ⟨hj,hjM.le⟩) x hx
                have h₂ := hOld (j + 1) (Finset.mem_Icc.mpr ⟨by omega,by omega⟩) x hx
                linarith)
            _ = _ := by rw [intervalIntegral.integral_const]; simp [mul_comm]
        have hpre' : C * (j : ℝ) * (∫ x in 0..a, (f N (j + 1) x + f N j x)) ≤ η / 2 := by
          have hjR : (j : ℝ) ≤ M := by exact_mod_cast hjM.le
          have he' : (4 * C * M * (T + 1)) * e ≤ η := by
            have hh : 0 < 4 * C * M * (T + 1) := by positivity
            rw [mul_comm]
            exact (le_div_iff₀ hh).1 (show e ≤ η / (4 * C * M * (T + 1)) from min_le_right _ _)
          calc
            _ ≤ C * (j : ℝ) * (2 * e * a) := mul_le_mul_of_nonneg_left hpre (by positivity)
            _ ≤ C * (M : ℝ) * (2 * e * (T + 1)) := by
              gcongr
              linarith [hab.trans hb]
            _ ≤ _ := by linarith only [he' ]
        have hterm := (mul_le_mul_of_nonneg_left (hv.2.trans hb)
          (show 0 ≤ C * (j : ℝ)^2 / Real.sqrt (N - j : ℕ) by positivity)).trans
            (hForce j (Finset.mem_Icc.mpr ⟨hj,hjM.le⟩))
        have hh := hrec N j hj (by omega) v (hdom hv)
        rw [← intervalIntegral.integral_add_adjacent_intervals hInt0 hInt1] at hh
        linarith only [hh, hpre', hterm]
      have hu' : u ∈ Icc a b := ⟨le_of_not_ge hua, hu.2⟩
      have hh := slab_bound (f N) hC hM hη.le hwidth
        (fun j hj hjM => (hf N j hj (hjM.trans hNM)).1.mono hdom)
        (fun j hj hjM v hv => (hf N j hj (hjM.trans hNM)).2.1 (hdom hv))
        hsrec i hi hMi u hu'
      have hηeq : 4 * η * ((2 : ℝ)^i * (3 / 2 : ℝ)^M) = ε / 2 := by
        dsimp [η]
        field_simp
        <;> ring
      rw [hηeq] at hh
      linarith only [hh, hMsmall]
  obtain ⟨k, hk⟩ := exists_nat_ge (T / δ)
  have hTk : endpoint k = T := min_eq_left ((div_le_iff₀ hδ).1 hk)
  apply Metric.tendsto_nhds.2
  intro ε hε
  filter_upwards [huniform k n hn (ε / 2) (by positivity), eventually_ge_atTop n] with N hN hNn
  have h := hN t (hTk.symm ▸ ht)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ((hf N n hn hNn).2.1 ht).1]
  linarith
