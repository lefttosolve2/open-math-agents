import OMAStatements.S_mo_297421

namespace OMA.S_mo_297421

/-! ### Part 1: Weight sum bound and universal upper bound on `halaszL` -/

private lemma pos_weight_sum_le : ∀ k : ℕ, 1 ≤ k →
    (∑ n ∈ Finset.Icc 1 k, (1 : ℝ) / ((n : ℝ) ^ 2 + 1)) ≤ 3 / 2 - 1 / (k : ℝ) := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      norm_num
    | succ k' =>
      have hk1 : 1 ≤ k' + 1 := by omega
      have hih := ih hk1
      have hsplit : Finset.Icc 1 (k' + 2) = insert (k' + 2) (Finset.Icc 1 (k' + 1)) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmem : k' + 2 ∉ Finset.Icc 1 (k' + 1) := by
        simp only [Finset.mem_Icc]
        omega
      rw [hsplit, Finset.sum_insert hnotmem]
      have hpos1 : (0 : ℝ) < (k' + 1 : ℕ) := by positivity
      have hpos2 : (0 : ℝ) < (k' + 2 : ℕ) := by positivity
      have hstep : (1 : ℝ) / (((k' + 2 : ℕ) : ℝ) ^ 2 + 1) ≤
          1 / ((k' + 1 : ℕ) : ℝ) - 1 / ((k' + 2 : ℕ) : ℝ) := by
        rw [div_sub_div _ _ (ne_of_gt hpos1) (ne_of_gt hpos2)]
        have hnum : ((k' + 2 : ℕ) : ℝ) - ((k' + 1 : ℕ) : ℝ) = 1 := by push_cast; ring
        rw [one_mul, mul_one, hnum]
        apply div_le_div_of_nonneg_left (by norm_num) (mul_pos hpos1 hpos2)
        have hcast : ((k' + 2 : ℕ) : ℝ) = ((k' + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
        rw [hcast]
        nlinarith
      linarith

private lemma weight_sum_le_four (M : ℕ) :
    (∑ N ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (1 : ℝ) / ((N : ℝ) ^ 2 + 1)) ≤ 4 := by
  cases M with
  | zero =>
    norm_num
  | succ m =>
    have hsplit : Finset.Icc (-(↑(m + 1) : ℤ)) (↑(m + 1) : ℤ) =
        insert 0 (Finset.Icc (1 : ℤ) (m + 1) ∪ Finset.Icc (-(↑(m + 1) : ℤ)) (-1)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union]
      omega
    have h0_not : (0 : ℤ) ∉ Finset.Icc (1 : ℤ) (m + 1) ∪ Finset.Icc (-(↑(m + 1) : ℤ)) (-1) := by
      simp only [Finset.mem_union, Finset.mem_Icc]
      omega
    have hdisj : Disjoint (Finset.Icc (1 : ℤ) (m + 1)) (Finset.Icc (-(↑(m + 1) : ℤ)) (-1)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_Icc] at hx1 hx2
      omega
    rw [hsplit, Finset.sum_insert h0_not, Finset.sum_union hdisj]
    have hneg_eq : (∑ N ∈ Finset.Icc (-(↑(m + 1) : ℤ)) (-1), (1 : ℝ) / ((N : ℝ) ^ 2 + 1)) =
        ∑ N ∈ Finset.Icc (1 : ℤ) (m + 1), (1 : ℝ) / ((N : ℝ) ^ 2 + 1) := by
      refine Finset.sum_bij (fun N _ => -N) ?_ ?_ ?_ ?_
      · intro N hN
        simp only [Finset.mem_Icc] at hN ⊢
        omega
      · intro a _ b _ hab
        omega
      · intro b hb
        refine ⟨-b, ?_, by omega⟩
        simp only [Finset.mem_Icc] at hb ⊢
        omega
      · intro N _
        simp
    have hpos_eq : (∑ N ∈ Finset.Icc (1 : ℤ) (m + 1), (1 : ℝ) / ((N : ℝ) ^ 2 + 1)) =
        ∑ n ∈ Finset.Icc 1 (m + 1), (1 : ℝ) / ((n : ℝ) ^ 2 + 1) := by
      refine Finset.sum_bij (fun N _ => N.toNat) ?_ ?_ ?_ ?_
      · intro N hN
        simp only [Finset.mem_Icc] at hN ⊢
        omega
      · intro a ha b hb hab
        simp only [Finset.mem_Icc] at ha hb
        omega
      · intro b hb
        refine ⟨(b : ℤ), ?_, by simp⟩
        simp only [Finset.mem_Icc] at hb ⊢
        omega
      · intro N hN
        simp only [Finset.mem_Icc] at hN
        have hcast : ((N.toNat : ℕ) : ℝ) = (N : ℝ) := by
          have : (N.toNat : ℤ) = N := Int.toNat_of_nonneg (by omega)
          exact_mod_cast this
        rw [hcast]
    rw [hneg_eq, hpos_eq]
    have hbound := pos_weight_sum_le (m + 1) (by omega)
    have hinv_pos : (0 : ℝ) < 1 / ((m + 1 : ℕ) : ℝ) := by positivity
    simp only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add,
      div_one]
    linarith

private lemma intervalSup_nonneg (G : ℝ → ℂ) {a b : ℝ} (hab : a ≤ b)
    (hbdd : BddAbove ((fun t => ‖G t‖) '' Set.Icc a b)) :
    0 ≤ intervalSup G a b := by
  have ha : a ∈ Set.Icc a b := ⟨le_refl a, hab⟩
  exact le_trans (norm_nonneg (G a)) (le_csSup hbdd ⟨a, ha, rfl⟩)

private lemma intervalSup_le (G : ℝ → ℂ) {a b B : ℝ} (hab : a ≤ b)
    (hB : ∀ t ∈ Set.Icc a b, ‖G t‖ ≤ B) :
    intervalSup G a b ≤ B := by
  refine csSup_le ⟨‖G a‖, ⟨a, ⟨le_refl a, hab⟩, rfl⟩⟩ ?_
  rintro _ ⟨t, ht, rfl⟩
  exact hB t ht

private lemma halaszL_le_two_mul (G : ℝ → ℂ) (M : ℕ) (B : ℝ) (hB0 : 0 ≤ B)
    (hB : ∀ t ∈ Set.Icc (-(M : ℝ) - 1 / 2) ((M : ℝ) + 1 / 2), ‖G t‖ ≤ B) :
    halaszL G M ≤ 2 * B := by
  unfold halaszL
  rw [Real.sqrt_le_iff]
  refine ⟨by linarith, ?_⟩
  have hterm : ∀ N ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
      (1 / ((N : ℝ) ^ 2 + 1)) * (intervalSup G ((N : ℝ) - 1 / 2) ((N : ℝ) + 1 / 2)) ^ 2 ≤
      (1 / ((N : ℝ) ^ 2 + 1)) * B ^ 2 := by
    intro N hN
    simp only [Finset.mem_Icc] at hN
    have hNle : (-(M : ℝ)) ≤ (N : ℝ) ∧ (N : ℝ) ≤ (M : ℝ) := by
      exact ⟨by exact_mod_cast hN.1, by exact_mod_cast hN.2⟩
    have hsub : Set.Icc ((N : ℝ) - 1 / 2) ((N : ℝ) + 1 / 2) ⊆
        Set.Icc (-(M : ℝ) - 1 / 2) ((M : ℝ) + 1 / 2) := by
      intro t ht
      exact ⟨by linarith [ht.1, hNle.1], by linarith [ht.2, hNle.2]⟩
    have hbdd_N : BddAbove ((fun t => ‖G t‖) '' Set.Icc ((N : ℝ) - 1 / 2) ((N : ℝ) + 1 / 2)) := by
      refine ⟨B, ?_⟩
      rintro _ ⟨t, ht, rfl⟩
      exact hB t (hsub ht)
    have h0 : 0 ≤ intervalSup G ((N : ℝ) - 1 / 2) ((N : ℝ) + 1 / 2) :=
      intervalSup_nonneg G (by linarith) hbdd_N
    have hle : intervalSup G ((N : ℝ) - 1 / 2) ((N : ℝ) + 1 / 2) ≤ B :=
      intervalSup_le G (by linarith) (fun t ht => hB t (hsub ht))
    have hsq : (intervalSup G ((N : ℝ) - 1 / 2) ((N : ℝ) + 1 / 2)) ^ 2 ≤ B ^ 2 := by
      nlinarith
    exact mul_le_mul_of_nonneg_left hsq (by positivity)
  calc
    ∑ N ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        (1 / ((N : ℝ) ^ 2 + 1)) * (intervalSup G ((N : ℝ) - 1 / 2) ((N : ℝ) + 1 / 2)) ^ 2
        ≤ ∑ N ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (1 / ((N : ℝ) ^ 2 + 1)) * B ^ 2 :=
      Finset.sum_le_sum hterm
    _ = (∑ N ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (1 / ((N : ℝ) ^ 2 + 1))) * B ^ 2 := by
      rw [← Finset.sum_mul]
    _ ≤ 4 * B ^ 2 := mul_le_mul_of_nonneg_right (weight_sum_le_four M) (sq_nonneg B)
    _ = (2 * B) ^ 2 := by ring

private lemma halaszL_le_two_mul_intervalSup (G : ℝ → ℂ) (M : ℕ)
    (hbdd : BddAbove ((fun t => ‖G t‖) '' Set.Icc (-(M : ℝ) - 1 / 2) ((M : ℝ) + 1 / 2))) :
    halaszL G M ≤ 2 * intervalSup G (-(M : ℝ) - 1 / 2) ((M : ℝ) + 1 / 2) := by
  have hB0 : 0 ≤ intervalSup G (-(M : ℝ) - 1 / 2) ((M : ℝ) + 1 / 2) :=
    intervalSup_nonneg G (by linarith) hbdd
  exact halaszL_le_two_mul G M _ hB0 (fun t ht => le_csSup hbdd ⟨t, ht, rfl⟩)

/-! ### Part 2: Universal weighted lower bound -/

private lemma weighted_le_halaszL (G : ℝ → ℂ) (M : ℕ)
    (hbdd : BddAbove ((fun t => ‖G t‖) '' Set.Icc (-(M : ℝ) - 1 / 2) ((M : ℝ) + 1 / 2)))
    (t : ℝ) (ht : t ∈ Set.Icc (-(M : ℝ)) (M : ℝ)) :
    ‖G t‖ / (Real.sqrt 2 * (1 + |t|)) ≤ halaszL G M := by
  let N : ℤ := Int.floor (t + 1 / 2)
  have hN_le : (N : ℝ) ≤ t + 1 / 2 := Int.floor_le (t + 1 / 2)
  have hN_gt : t + 1 / 2 < (N : ℝ) + 1 := Int.lt_floor_add_one (t + 1 / 2)
  have ht_Icc : t ∈ Set.Icc ((N : ℝ) - 1 / 2) ((N : ℝ) + 1 / 2) := ⟨by linarith, by linarith⟩
  have hN_mem : N ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) := by
    simp only [Finset.mem_Icc]
    have h1 : ((-(M : ℤ) : ℤ) : ℝ) ≤ t + 1 / 2 := by
      push_cast
      linarith [ht.1]
    have h2 : t + 1 / 2 < ((M : ℤ) + 1 : ℤ) := by
      have : (((M : ℤ) + 1 : ℤ) : ℝ) = (M : ℝ) + 1 := by push_cast; ring
      linarith [ht.2]
    exact ⟨Int.le_floor.mpr h1, Int.lt_add_one_iff.mp (Int.floor_lt.mpr h2)⟩
  have hsub : Set.Icc ((N : ℝ) - 1 / 2) ((N : ℝ) + 1 / 2) ⊆
      Set.Icc (-(M : ℝ) - 1 / 2) ((M : ℝ) + 1 / 2) := by
    intro s hs
    simp only [Finset.mem_Icc] at hN_mem
    have hN1 : -(M : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_mem.1
    have hN2 : (N : ℝ) ≤ (M : ℝ) := by exact_mod_cast hN_mem.2
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hbdd_N : BddAbove ((fun s => ‖G s‖) '' Set.Icc ((N : ℝ) - 1 / 2) ((N : ℝ) + 1 / 2)) :=
    hbdd.mono (Set.image_mono hsub)
  have hGt_le : ‖G t‖ ≤ intervalSup G ((N : ℝ) - 1 / 2) ((N : ℝ) + 1 / 2) :=
    le_csSup hbdd_N ⟨t, ht_Icc, rfl⟩
  have hN_abs : |(N : ℝ)| ≤ |t| + 1 / 2 := by
    rw [abs_le]
    have htl := neg_abs_le t
    have htu := le_abs_self t
    constructor <;> linarith
  have hN_sq : (N : ℝ) ^ 2 + 1 ≤ 2 * (1 + |t|) ^ 2 := by
    have hsq : (N : ℝ) ^ 2 ≤ (|t| + 1 / 2) ^ 2 := by
      rw [← sq_abs (N : ℝ)]
      nlinarith [abs_nonneg (N : ℝ), abs_nonneg t]
    nlinarith [abs_nonneg t]
  have hden_pos : 0 < Real.sqrt 2 * (1 + |t|) := by
    have : 0 ≤ |t| := abs_nonneg t
    positivity
  unfold halaszL
  rw [Real.le_sqrt (div_nonneg (norm_nonneg _) (le_of_lt hden_pos))
    (Finset.sum_nonneg (fun _ _ => by positivity))]
  have hsingle : (1 / ((N : ℝ) ^ 2 + 1)) *
      (intervalSup G ((N : ℝ) - 1 / 2) ((N : ℝ) + 1 / 2)) ^ 2 ≤
      ∑ K ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        (1 / ((K : ℝ) ^ 2 + 1)) * (intervalSup G ((K : ℝ) - 1 / 2) ((K : ℝ) + 1 / 2)) ^ 2 :=
    Finset.single_le_sum
      (f := fun K : ℤ => (1 / ((K : ℝ) ^ 2 + 1)) *
        (intervalSup G ((K : ℝ) - 1 / 2) ((K : ℝ) + 1 / 2)) ^ 2)
      (fun _ _ => by positivity) hN_mem
  have hsq_ge : ‖G t‖ ^ 2 ≤ (intervalSup G ((N : ℝ) - 1 / 2) ((N : ℝ) + 1 / 2)) ^ 2 := by
    nlinarith [norm_nonneg (G t)]
  have hinv_ge : 1 / (2 * (1 + |t|) ^ 2) ≤ 1 / ((N : ℝ) ^ 2 + 1) :=
    one_div_le_one_div_of_le (by positivity) hN_sq
  have hsq_den : (Real.sqrt 2 * (1 + |t|)) ^ 2 = 2 * (1 + |t|) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
  calc
    (‖G t‖ / (Real.sqrt 2 * (1 + |t|))) ^ 2
        = ‖G t‖ ^ 2 / (2 * (1 + |t|) ^ 2) := by rw [div_pow, hsq_den]
    _ = (1 / (2 * (1 + |t|) ^ 2)) * ‖G t‖ ^ 2 := by ring
    _ ≤ (1 / ((N : ℝ) ^ 2 + 1)) * ‖G t‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hinv_ge (sq_nonneg _)
    _ ≤ (1 / ((N : ℝ) ^ 2 + 1)) * (intervalSup G ((N : ℝ) - 1 / 2) ((N : ℝ) + 1 / 2)) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq_ge (by positivity)
    _ ≤ _ := hsingle

/-! ### Part 3: Halasz profile monotonicity and deduction of classical Halasz -/

private lemma halaszProfile_nonneg {u : ℝ} (hu1 : u ≤ 1) : 0 ≤ halaszProfile u := by
  unfold halaszProfile
  split_ifs with h
  · exact le_refl 0
  · push Not at h
    have hlog : Real.log u ≤ 0 := Real.log_nonpos (le_of_lt h) hu1
    nlinarith

private lemma halaszProfile_mono (u v : ℝ) (hu0 : 0 ≤ u) (huv : u ≤ v) (hv1 : v ≤ 1) :
    halaszProfile u ≤ halaszProfile v := by
  rcases eq_or_lt_of_le huv with rfl | hlt
  · exact le_refl _
  · rcases eq_or_lt_of_le hu0 with rfl | hu_pos
    · have : halaszProfile 0 = 0 := by simp [halaszProfile]
      rw [this]
      exact halaszProfile_nonneg hv1
    · have hv_pos : 0 < v := lt_trans hu_pos hlt
      have hfu : halaszProfile u = u * (1 - Real.log u) := by
        simp [halaszProfile, not_le.mpr hu_pos]
      have hfv : halaszProfile v = v * (1 - Real.log v) := by
        simp [halaszProfile, not_le.mpr hv_pos]
      rw [hfu, hfv]
      let f : ℝ → ℝ := fun x => x * (1 - Real.log x)
      have hderiv : ∀ x ∈ Set.Icc u v, HasDerivAt f (-Real.log x) x := by
        intro x hx
        have hx_pos : 0 < x := lt_of_lt_of_le hu_pos hx.1
        have h1 : HasDerivAt (fun t : ℝ => t) 1 x := hasDerivAt_id x
        have h2 : HasDerivAt (fun t : ℝ => 1 - Real.log t) (0 - x⁻¹) x :=
          (hasDerivAt_const x (1 : ℝ)).sub (Real.hasDerivAt_log (ne_of_gt hx_pos))
        have heq : 1 * (1 - Real.log x) + x * (0 - x⁻¹) = -Real.log x := by
          rw [one_mul, zero_sub, mul_neg, mul_inv_cancel₀ (ne_of_gt hx_pos)]
          ring
        rw [← heq]
        exact h1.mul h2
      have hcont : ContinuousOn f (Set.Icc u v) :=
        fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
      rcases exists_hasDerivAt_eq_slope f (fun x => -Real.log x) hlt hcont
        (fun x hx => hderiv x ⟨le_of_lt hx.1, le_of_lt hx.2⟩) with ⟨c, hc, hslope⟩
      have hc_pos : 0 < c := lt_trans hu_pos hc.1
      have hc_le : c ≤ 1 := le_trans (le_of_lt hc.2) hv1
      have hlog_nonpos : Real.log c ≤ 0 := Real.log_nonpos (le_of_lt hc_pos) hc_le
      have hdiv_nonneg : 0 ≤ (f v - f u) / (v - u) := by linarith
      have hvsub : 0 < v - u := sub_pos.mpr hlt
      have hdiff : 0 ≤ f v - f u := by
        have := mul_nonneg hdiv_nonneg (le_of_lt hvsub)
        rwa [div_mul_cancel₀ _ (ne_of_gt hvsub)] at this
      linarith

private lemma halaszProfile_exp_neg (m : ℝ) :
    halaszProfile (Real.exp (-m)) = (1 + m) * Real.exp (-m) := by
  unfold halaszProfile
  rw [if_neg (not_le.mpr (Real.exp_pos (-m))), Real.log_exp]
  ring

private lemma classical_halasz_from_new (G : ℝ → ℂ) (M : ℕ) (x C₀ m : ℝ)
    (hx : 1 < x) (hC₀ : 1 ≤ C₀) (hm : 0 ≤ m)
    (hG : ∀ t ∈ Set.Icc (-(M : ℝ) - 1 / 2) ((M : ℝ) + 1 / 2),
      ‖G t‖ ≤ C₀ * Real.log x * Real.exp (-m)) :
    halaszProfile (min 1 (halaszL G M / Real.log x)) ≤
      2 * C₀ * (1 + m) * Real.exp (-m) := by
  have hlogx : 0 < Real.log x := Real.log_pos hx
  have hB0 : 0 ≤ C₀ * Real.log x * Real.exp (-m) := by positivity
  have hL : halaszL G M ≤ 2 * (C₀ * Real.log x * Real.exp (-m)) :=
    halaszL_le_two_mul G M _ hB0 hG
  have hL0 : 0 ≤ halaszL G M := Real.sqrt_nonneg _
  have hratio_le : halaszL G M / Real.log x ≤ 2 * C₀ * Real.exp (-m) := by
    rw [div_le_iff₀ hlogx]
    linarith
  have hmin0 : 0 ≤ min 1 (halaszL G M / Real.log x) :=
    le_min (by norm_num) (div_nonneg hL0 (le_of_lt hlogx))
  by_cases hcase : 2 * C₀ * Real.exp (-m) ≤ 1
  · have hmin_le : min 1 (halaszL G M / Real.log x) ≤ 2 * C₀ * Real.exp (-m) :=
      le_trans (min_le_right _ _) hratio_le
    have hstep := halaszProfile_mono _ _ hmin0 hmin_le hcase
    have hpos : 0 < 2 * C₀ * Real.exp (-m) := by positivity
    have hprof : halaszProfile (2 * C₀ * Real.exp (-m)) =
        2 * C₀ * Real.exp (-m) * (1 - Real.log (2 * C₀) + m) := by
      unfold halaszProfile
      rw [if_neg (not_le.mpr hpos), Real.log_mul (by positivity) (ne_of_gt (Real.exp_pos _)),
        Real.log_exp]
      ring
    have hlogC : 0 ≤ Real.log (2 * C₀) := Real.log_nonneg (by linarith)
    rw [hprof] at hstep
    have hbound : 2 * C₀ * Real.exp (-m) * (1 - Real.log (2 * C₀) + m) ≤
        2 * C₀ * (1 + m) * Real.exp (-m) := by
      have h1 : 1 - Real.log (2 * C₀) + m ≤ 1 + m := by linarith
      calc
        2 * C₀ * Real.exp (-m) * (1 - Real.log (2 * C₀) + m)
            ≤ 2 * C₀ * Real.exp (-m) * (1 + m) := mul_le_mul_of_nonneg_left h1 (le_of_lt hpos)
        _ = 2 * C₀ * (1 + m) * Real.exp (-m) := by ring
    exact le_trans hstep hbound
  · push Not at hcase
    have hstep := halaszProfile_mono _ _ hmin0 (min_le_left _ _) (le_refl 1)
    have h1 : halaszProfile 1 = 1 := by simp [halaszProfile]
    rw [h1] at hstep
    have hge : 1 ≤ 2 * C₀ * (1 + m) * Real.exp (-m) := by
      have : 2 * C₀ * Real.exp (-m) ≤ 2 * C₀ * (1 + m) * Real.exp (-m) := by
        nlinarith [Real.exp_pos (-m)]
      linarith
    exact le_trans hstep hge

/-! ### Part 4: Elementary harmonic, inverse-square, and MVT bounds for `truncDirichlet` -/

private lemma log_succ_le_harmonic : ∀ X : ℕ, 1 ≤ X →
    Real.log ((X + 1 : ℕ) : ℝ) ≤ ∑ n ∈ Finset.Icc 1 X, (1 : ℝ) / (n : ℝ) := by
  intro X hX
  induction X with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      have h1 : Real.log 2 ≤ 2 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
      norm_num at h1 ⊢
      linarith
    | succ k' =>
      have hk1 : 1 ≤ k' + 1 := by omega
      have hih := ih hk1
      have hsplit : Finset.Icc 1 (k' + 2) = insert (k' + 2) (Finset.Icc 1 (k' + 1)) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmem : k' + 2 ∉ Finset.Icc 1 (k' + 1) := by
        simp only [Finset.mem_Icc]
        omega
      rw [hsplit, Finset.sum_insert hnotmem]
      have hpos2 : (0 : ℝ) < (k' + 2 : ℕ) := by positivity
      have hpos3 : (0 : ℝ) < (k' + 3 : ℕ) := by positivity
      have hlog_step : Real.log ((k' + 3 : ℕ) : ℝ) - Real.log ((k' + 2 : ℕ) : ℝ) ≤
          1 / ((k' + 2 : ℕ) : ℝ) := by
        have h1 : Real.log (((k' + 3 : ℕ) : ℝ) / ((k' + 2 : ℕ) : ℝ)) ≤
            ((k' + 3 : ℕ) : ℝ) / ((k' + 2 : ℕ) : ℝ) - 1 :=
          Real.log_le_sub_one_of_pos (div_pos hpos3 hpos2)
        rw [Real.log_div (ne_of_gt hpos3) (ne_of_gt hpos2)] at h1
        have hdiff : ((k' + 3 : ℕ) : ℝ) / ((k' + 2 : ℕ) : ℝ) - 1 =
            1 / ((k' + 2 : ℕ) : ℝ) := by
          field_simp [ne_of_gt hpos2]
          push_cast
          ring
        linarith
      linarith

private lemma log_le_harmonic (X : ℕ) (hX : 1 ≤ X) :
    Real.log (X : ℝ) ≤ ∑ n ∈ Finset.Icc 1 X, (1 : ℝ) / (n : ℝ) := by
  have h1 : Real.log (X : ℝ) ≤ Real.log ((X + 1 : ℕ) : ℝ) := by
    apply Real.log_le_log (by positivity)
    push_cast
    linarith
  exact le_trans h1 (log_succ_le_harmonic X hX)

private lemma harmonic_le_one_add_log : ∀ X : ℕ, 1 ≤ X →
    (∑ n ∈ Finset.Icc 1 X, (1 : ℝ) / (n : ℝ)) ≤ 1 + Real.log (X : ℝ) := by
  intro X hX
  induction X with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      norm_num
    | succ k' =>
      have hk1 : 1 ≤ k' + 1 := by omega
      have hih := ih hk1
      have hsplit : Finset.Icc 1 (k' + 2) = insert (k' + 2) (Finset.Icc 1 (k' + 1)) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmem : k' + 2 ∉ Finset.Icc 1 (k' + 1) := by
        simp only [Finset.mem_Icc]
        omega
      rw [hsplit, Finset.sum_insert hnotmem]
      have hpos1 : (0 : ℝ) < (k' + 1 : ℕ) := by positivity
      have hpos2 : (0 : ℝ) < (k' + 2 : ℕ) := by positivity
      have hstep : 1 / ((k' + 2 : ℕ) : ℝ) ≤
          Real.log ((k' + 2 : ℕ) : ℝ) - Real.log ((k' + 1 : ℕ) : ℝ) := by
        have h1 : Real.log (((k' + 1 : ℕ) : ℝ) / ((k' + 2 : ℕ) : ℝ)) ≤
            ((k' + 1 : ℕ) : ℝ) / ((k' + 2 : ℕ) : ℝ) - 1 :=
          Real.log_le_sub_one_of_pos (div_pos hpos1 hpos2)
        rw [Real.log_div (ne_of_gt hpos1) (ne_of_gt hpos2)] at h1
        have hdiff : ((k' + 1 : ℕ) : ℝ) / ((k' + 2 : ℕ) : ℝ) - 1 =
            -(1 / ((k' + 2 : ℕ) : ℝ)) := by
          field_simp [ne_of_gt hpos2]
          push_cast
          ring
        linarith
      linarith

private lemma inv_sq_tail_le (K : ℕ) (hK : 1 ≤ K) : ∀ Y : ℕ, K ≤ Y →
    (∑ n ∈ Finset.Icc K Y, (1 : ℝ) / ((n : ℝ) ^ 2)) ≤ 2 / (K : ℝ) - 1 / (Y : ℝ) := by
  intro Y hY
  induction Y with
  | zero => omega
  | succ m ih =>
    by_cases hm : K = m + 1
    · rw [← hm]
      simp only [Finset.Icc_self, Finset.sum_singleton]
      have hKpos : (0 : ℝ) < (K : ℝ) := by positivity
      have h1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
      have h2 : (1 : ℝ) / (K : ℝ) ^ 2 ≤ 1 / (K : ℝ) :=
        one_div_le_one_div_of_le hKpos (by nlinarith)
      have hsub : (2 : ℝ) / (K : ℝ) - 1 / (K : ℝ) = 1 / (K : ℝ) := by ring
      linarith
    · have hKm : K ≤ m := by omega
      have hih := ih hKm
      have hsplit : Finset.Icc K (m + 1) = insert (m + 1) (Finset.Icc K m) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmem : m + 1 ∉ Finset.Icc K m := by
        simp only [Finset.mem_Icc]
        omega
      rw [hsplit, Finset.sum_insert hnotmem]
      have hmpos : (0 : ℝ) < (m : ℝ) := by
        have : 1 ≤ m := by omega
        positivity
      have hm1pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hstep : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2 ≤
          1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) := by
        rw [div_sub_div _ _ (ne_of_gt hmpos) (ne_of_gt hm1pos)]
        have hnum : ((m + 1 : ℕ) : ℝ) - (m : ℝ) = 1 := by push_cast; ring
        rw [one_mul, mul_one, hnum]
        apply div_le_div_of_nonneg_left (by norm_num) (mul_pos hmpos hm1pos)
        have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
        rw [hcast]
        nlinarith
      linarith

private lemma real_mvt_bound {f f' : ℝ → ℝ} {a b B : ℝ} (hab : a ≤ b)
    (hderiv : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (hbound : ∀ x ∈ Set.Ioo a b, |f' x| ≤ B) :
    |f b - f a| ≤ B * (b - a) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · have hcont : ContinuousOn f (Set.Icc a b) :=
      fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
    rcases exists_hasDerivAt_eq_slope f f' hlt hcont
      (fun x hx => hderiv x ⟨le_of_lt hx.1, le_of_lt hx.2⟩) with ⟨c, hc, hslope⟩
    have hdiff_pos : 0 < b - a := sub_pos.mpr hlt
    have h1 : |f b - f a| / (b - a) = |f' c| := by
      rw [← abs_of_pos hdiff_pos, ← abs_div, hslope]
    have h2 : |f b - f a| / (b - a) ≤ B := by
      rw [h1]
      exact hbound c hc
    rwa [div_le_iff₀ hdiff_pos] at h2

private lemma mvt_step_bound (u : ℝ) (hu : u ≠ 0) (n : ℕ) (hn : 1 ≤ n) :
    ‖(Complex.exp (-(u * Real.log ((n + 1 : ℕ) : ℝ)) * Complex.I) -
        Complex.exp (-(u * Real.log (n : ℝ)) * Complex.I)) / (-(u : ℂ) * Complex.I) -
      ((n : ℝ) : ℂ)⁻¹ * Complex.exp (-(u * Real.log (n : ℝ)) * Complex.I)‖ ≤
      2 * (1 + |u|) / (n : ℝ) ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h_inv_sin : ∀ x ∈ Set.Icc (n : ℝ) ((n : ℝ) + 1),
      |x⁻¹ * Real.sin (u * Real.log x) - (n : ℝ)⁻¹ * Real.sin (u * Real.log (n : ℝ))| ≤
      (1 + |u|) / (n : ℝ) ^ 2 := by
    intro x hx
    let φ : ℝ → ℝ := fun t => t⁻¹ * Real.sin (u * Real.log t)
    let φ' : ℝ → ℝ := fun t =>
      -(t ^ 2)⁻¹ * Real.sin (u * Real.log t) + t⁻¹ * (Real.cos (u * Real.log t) * (u * t⁻¹))
    have hφ : ∀ t ∈ Set.Icc (n : ℝ) x, HasDerivAt φ (φ' t) t := by
      intro t ht
      have ht_pos : 0 < t := lt_of_lt_of_le hn_pos ht.1
      have h1 : HasDerivAt (fun s : ℝ => s⁻¹) (-(t ^ 2)⁻¹) t :=
        hasDerivAt_inv (ne_of_gt ht_pos)
      have h2 : HasDerivAt (fun s : ℝ => Real.sin (u * Real.log s))
          (Real.cos (u * Real.log t) * (u * t⁻¹)) t := by
        have hlog : HasDerivAt (fun s : ℝ => u * Real.log s) (u * t⁻¹) t :=
          (Real.hasDerivAt_log (ne_of_gt ht_pos)).const_mul u
        exact hlog.sin
      exact h1.mul h2
    have hbd : ∀ t ∈ Set.Ioo (n : ℝ) x, |φ' t| ≤ (1 + |u|) / (n : ℝ) ^ 2 := by
      intro t ht
      have ht_pos : 0 < t := lt_trans hn_pos ht.1
      have ht_ge : (n : ℝ) ≤ t := le_of_lt ht.1
      have htsq : (n : ℝ) ^ 2 ≤ t ^ 2 := by nlinarith
      calc
        |φ' t| ≤ |-(t ^ 2)⁻¹ * Real.sin (u * Real.log t)| +
            |t⁻¹ * (Real.cos (u * Real.log t) * (u * t⁻¹))| := abs_add_le _ _
        _ = (t ^ 2)⁻¹ * |Real.sin (u * Real.log t)| +
            (t ^ 2)⁻¹ * (|Real.cos (u * Real.log t)| * |u|) := by
          simp only [abs_neg, abs_mul, abs_inv, abs_of_pos (sq_pos_of_pos ht_pos),
            abs_of_pos ht_pos]
          ring
        _ ≤ (t ^ 2)⁻¹ * 1 + (t ^ 2)⁻¹ * (1 * |u|) := by
          gcongr
          · exact Real.abs_sin_le_one _
          · exact Real.abs_cos_le_one _
        _ = (1 + |u|) / t ^ 2 := by ring
        _ ≤ (1 + |u|) / (n : ℝ) ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hn_pos) htsq
    have hmvt := real_mvt_bound hx.1 hφ hbd
    have hsub : x - (n : ℝ) ≤ 1 := by linarith [hx.2]
    calc
      |φ x - φ (n : ℝ)| ≤ (1 + |u|) / (n : ℝ) ^ 2 * (x - (n : ℝ)) := hmvt
      _ ≤ (1 + |u|) / (n : ℝ) ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left hsub (by positivity)
      _ = (1 + |u|) / (n : ℝ) ^ 2 := mul_one _
  have h_inv_cos : ∀ x ∈ Set.Icc (n : ℝ) ((n : ℝ) + 1),
      |x⁻¹ * Real.cos (u * Real.log x) - (n : ℝ)⁻¹ * Real.cos (u * Real.log (n : ℝ))| ≤
      (1 + |u|) / (n : ℝ) ^ 2 := by
    intro x hx
    let ψ : ℝ → ℝ := fun t => t⁻¹ * Real.cos (u * Real.log t)
    let ψ' : ℝ → ℝ := fun t =>
      -(t ^ 2)⁻¹ * Real.cos (u * Real.log t) + t⁻¹ * (-Real.sin (u * Real.log t) * (u * t⁻¹))
    have hψ : ∀ t ∈ Set.Icc (n : ℝ) x, HasDerivAt ψ (ψ' t) t := by
      intro t ht
      have ht_pos : 0 < t := lt_of_lt_of_le hn_pos ht.1
      have h1 : HasDerivAt (fun s : ℝ => s⁻¹) (-(t ^ 2)⁻¹) t :=
        hasDerivAt_inv (ne_of_gt ht_pos)
      have h2 : HasDerivAt (fun s : ℝ => Real.cos (u * Real.log s))
          (-Real.sin (u * Real.log t) * (u * t⁻¹)) t := by
        have hlog : HasDerivAt (fun s : ℝ => u * Real.log s) (u * t⁻¹) t :=
          (Real.hasDerivAt_log (ne_of_gt ht_pos)).const_mul u
        exact hlog.cos
      exact h1.mul h2
    have hbd : ∀ t ∈ Set.Ioo (n : ℝ) x, |ψ' t| ≤ (1 + |u|) / (n : ℝ) ^ 2 := by
      intro t ht
      have ht_pos : 0 < t := lt_trans hn_pos ht.1
      have ht_ge : (n : ℝ) ≤ t := le_of_lt ht.1
      have htsq : (n : ℝ) ^ 2 ≤ t ^ 2 := by nlinarith
      calc
        |ψ' t| ≤ |-(t ^ 2)⁻¹ * Real.cos (u * Real.log t)| +
            |t⁻¹ * (-Real.sin (u * Real.log t) * (u * t⁻¹))| := abs_add_le _ _
        _ = (t ^ 2)⁻¹ * |Real.cos (u * Real.log t)| +
            (t ^ 2)⁻¹ * (|Real.sin (u * Real.log t)| * |u|) := by
          simp only [abs_neg, abs_mul, abs_inv, abs_of_pos (sq_pos_of_pos ht_pos),
            abs_of_pos ht_pos]
          ring
        _ ≤ (t ^ 2)⁻¹ * 1 + (t ^ 2)⁻¹ * (1 * |u|) := by
          gcongr
          · exact Real.abs_cos_le_one _
          · exact Real.abs_sin_le_one _
        _ = (1 + |u|) / t ^ 2 := by ring
        _ ≤ (1 + |u|) / (n : ℝ) ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hn_pos) htsq
    have hmvt := real_mvt_bound hx.1 hψ hbd
    have hsub : x - (n : ℝ) ≤ 1 := by linarith [hx.2]
    calc
      |ψ x - ψ (n : ℝ)| ≤ (1 + |u|) / (n : ℝ) ^ 2 * (x - (n : ℝ)) := hmvt
      _ ≤ (1 + |u|) / (n : ℝ) ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left hsub (by positivity)
      _ = (1 + |u|) / (n : ℝ) ^ 2 := mul_one _
  -- MVT on c_fun and s_fun on [n, n + 1]
  let c_fun : ℝ → ℝ := fun x =>
    Real.cos (u * Real.log x) + u * (n : ℝ)⁻¹ * Real.sin (u * Real.log (n : ℝ)) * (x - (n : ℝ))
  let c_fun' : ℝ → ℝ := fun x =>
    -u * (x⁻¹ * Real.sin (u * Real.log x) - (n : ℝ)⁻¹ * Real.sin (u * Real.log (n : ℝ)))
  have hc_deriv : ∀ x ∈ Set.Icc (n : ℝ) ((n : ℝ) + 1), HasDerivAt c_fun (c_fun' x) x := by
    intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le hn_pos hx.1
    have h1 : HasDerivAt (fun t : ℝ => Real.cos (u * Real.log t))
        (-Real.sin (u * Real.log x) * (u * x⁻¹)) x :=
      ((Real.hasDerivAt_log (ne_of_gt hx_pos)).const_mul u).cos
    have h2 : HasDerivAt
        (fun t : ℝ => u * (n : ℝ)⁻¹ * Real.sin (u * Real.log (n : ℝ)) * (t - (n : ℝ)))
        (u * (n : ℝ)⁻¹ * Real.sin (u * Real.log (n : ℝ)) * (1 - 0)) x :=
      ((hasDerivAt_id x).sub (hasDerivAt_const x (n : ℝ))).const_mul _
    have heq : -Real.sin (u * Real.log x) * (u * x⁻¹) +
        u * (n : ℝ)⁻¹ * Real.sin (u * Real.log (n : ℝ)) * (1 - 0) = c_fun' x := by
      dsimp only [c_fun']
      ring
    rw [← heq]
    exact h1.add h2
  have hc_bd : |c_fun ((n : ℝ) + 1) - c_fun (n : ℝ)| ≤ |u| * ((1 + |u|) / (n : ℝ) ^ 2) := by
    have hm := real_mvt_bound (a := (n : ℝ)) (b := (n : ℝ) + 1) (by linarith) hc_deriv
      (fun x hx => by
        dsimp only [c_fun']
        rw [abs_mul, abs_neg]
        exact mul_le_mul_of_nonneg_left (h_inv_sin x ⟨le_of_lt hx.1, le_of_lt hx.2⟩) (abs_nonneg u))
    have h1 : (n : ℝ) + 1 - (n : ℝ) = 1 := by ring
    rwa [h1, mul_one] at hm
  let s_fun : ℝ → ℝ := fun x =>
    Real.sin (u * Real.log x) - u * (n : ℝ)⁻¹ * Real.cos (u * Real.log (n : ℝ)) * (x - (n : ℝ))
  let s_fun' : ℝ → ℝ := fun x =>
    u * (x⁻¹ * Real.cos (u * Real.log x) - (n : ℝ)⁻¹ * Real.cos (u * Real.log (n : ℝ)))
  have hs_deriv : ∀ x ∈ Set.Icc (n : ℝ) ((n : ℝ) + 1), HasDerivAt s_fun (s_fun' x) x := by
    intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le hn_pos hx.1
    have h1 : HasDerivAt (fun t : ℝ => Real.sin (u * Real.log t))
        (Real.cos (u * Real.log x) * (u * x⁻¹)) x :=
      ((Real.hasDerivAt_log (ne_of_gt hx_pos)).const_mul u).sin
    have h2 : HasDerivAt
        (fun t : ℝ => u * (n : ℝ)⁻¹ * Real.cos (u * Real.log (n : ℝ)) * (t - (n : ℝ)))
        (u * (n : ℝ)⁻¹ * Real.cos (u * Real.log (n : ℝ)) * (1 - 0)) x :=
      ((hasDerivAt_id x).sub (hasDerivAt_const x (n : ℝ))).const_mul _
    have heq : Real.cos (u * Real.log x) * (u * x⁻¹) -
        u * (n : ℝ)⁻¹ * Real.cos (u * Real.log (n : ℝ)) * (1 - 0) = s_fun' x := by
      dsimp only [s_fun']
      ring
    rw [← heq]
    exact h1.sub h2
  have hs_bd : |s_fun ((n : ℝ) + 1) - s_fun (n : ℝ)| ≤ |u| * ((1 + |u|) / (n : ℝ) ^ 2) := by
    have hm := real_mvt_bound (a := (n : ℝ)) (b := (n : ℝ) + 1) (by linarith) hs_deriv
      (fun x hx => by
        dsimp only [s_fun']
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (h_inv_cos x ⟨le_of_lt hx.1, le_of_lt hx.2⟩) (abs_nonneg u))
    have h1 : (n : ℝ) + 1 - (n : ℝ) = 1 := by ring
    rwa [h1, mul_one] at hm
  -- Relate the complex difference to c_fun and s_fun
  have hden_ne : (-(u : ℂ) * Complex.I) ≠ 0 := by
    simp [hu, Complex.I_ne_zero]
  have hden_norm : ‖-(u : ℂ) * Complex.I‖ = |u| := by
    simp [Complex.norm_real]
  set z : ℂ := (Complex.exp (-(u * Real.log ((n + 1 : ℕ) : ℝ)) * Complex.I) -
      Complex.exp (-(u * Real.log (n : ℝ)) * Complex.I)) -
    (-(u : ℂ) * Complex.I) * (((n : ℝ) : ℂ)⁻¹ * Complex.exp (-(u * Real.log (n : ℝ)) * Complex.I))
  have hdiv : (Complex.exp (-(u * Real.log ((n + 1 : ℕ) : ℝ)) * Complex.I) -
        Complex.exp (-(u * Real.log (n : ℝ)) * Complex.I)) / (-(u : ℂ) * Complex.I) -
      ((n : ℝ) : ℂ)⁻¹ * Complex.exp (-(u * Real.log (n : ℝ)) * Complex.I) =
      z / (-(u : ℂ) * Complex.I) := by
    simp only [z, sub_div, mul_div_cancel_left₀ _ hden_ne]
  have hcast_n1 : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
  have hexp_eval : ∀ θ : ℝ,
      Complex.exp (-(θ : ℂ) * Complex.I) = Complex.cos θ - Complex.sin θ * Complex.I := by
    intro θ
    have h1 : -(θ : ℂ) * Complex.I = (-(θ : ℝ) : ℝ) * Complex.I := by push_cast; ring
    rw [h1, Complex.exp_mul_I]
    simp [Complex.cos_neg, Complex.sin_neg]
    ring
  have hz_re : z.re = c_fun ((n : ℝ) + 1) - c_fun (n : ℝ) := by
    have h1 : -(u * Real.log ((n + 1 : ℕ) : ℝ)) * Complex.I =
        -(((u * Real.log ((n : ℝ) + 1) : ℝ) : ℂ)) * Complex.I := by
      rw [hcast_n1]; push_cast; ring
    have h2 : -(u * Real.log (n : ℝ)) * Complex.I =
        -(((u * Real.log (n : ℝ) : ℝ) : ℂ)) * Complex.I := by
      push_cast; ring
    simp only [z, h1, h2, hexp_eval, c_fun, sub_self, mul_zero, add_zero, add_sub_cancel_left,
      mul_one]
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.sub_im, Complex.mul_im,
      Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.inv_re, Complex.inv_im, Complex.normSq_ofReal]
    field_simp [ne_of_gt hn_pos]
    ring
  have hz_im : z.im = -(s_fun ((n : ℝ) + 1) - s_fun (n : ℝ)) := by
    have h1 : -(u * Real.log ((n + 1 : ℕ) : ℝ)) * Complex.I =
        -(((u * Real.log ((n : ℝ) + 1) : ℝ) : ℂ)) * Complex.I := by
      rw [hcast_n1]; push_cast; ring
    have h2 : -(u * Real.log (n : ℝ)) * Complex.I =
        -(((u * Real.log (n : ℝ) : ℝ) : ℂ)) * Complex.I := by
      push_cast; ring
    simp only [z, h1, h2, hexp_eval, s_fun, sub_self, mul_zero, sub_zero, add_sub_cancel_left,
      mul_one]
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.sub_im, Complex.mul_im,
      Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.inv_re, Complex.inv_im, Complex.normSq_ofReal]
    field_simp [ne_of_gt hn_pos]
    ring
  have hz_norm : ‖z‖ ≤ 2 * |u| * ((1 + |u|) / (n : ℝ) ^ 2) := by
    have hle := Complex.norm_le_abs_re_add_abs_im z
    rw [hz_re, hz_im, abs_neg] at hle
    linarith
  rw [hdiv, norm_div, hden_norm, div_le_iff₀ (abs_pos.mpr hu)]
  calc
    ‖z‖ ≤ 2 * |u| * ((1 + |u|) / (n : ℝ) ^ 2) := hz_norm
    _ = 2 * (1 + |u|) / (n : ℝ) ^ 2 * |u| := by ring

private lemma dirichlet_off_peak_bound (u : ℝ) (hu : 1 / 2 ≤ |u|) (X : ℕ) (hX : 1 ≤ X) :
    ‖∑ n ∈ Finset.Icc 1 X,
        ((n : ℝ) : ℂ)⁻¹ * Complex.exp (-(u * Real.log (n : ℝ)) * Complex.I)‖ ≤
      Real.log (1 + |u|) + 18 := by
  have hu_ne : u ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hu
    linarith
  let K : ℕ := Nat.ceil |u|
  have hK_ge_u : |u| ≤ (K : ℝ) := Nat.le_ceil |u|
  have hK_le : (K : ℝ) ≤ |u| + 1 := by
    have := Nat.ceil_lt_add_one (abs_nonneg u)
    linarith
  have hK1 : 1 ≤ K := by
    have : (0 : ℝ) < (K : ℝ) := lt_of_lt_of_le (by linarith) hK_ge_u
    exact_mod_cast (show 0 < K by exact_mod_cast this)
  by_cases hXK : X ≤ K
  · have htri : ‖∑ n ∈ Finset.Icc 1 X,
        ((n : ℝ) : ℂ)⁻¹ * Complex.exp (-(u * Real.log (n : ℝ)) * Complex.I)‖ ≤
        ∑ n ∈ Finset.Icc 1 X, (1 : ℝ) / (n : ℝ) := by
      calc
        ‖∑ n ∈ Finset.Icc 1 X,
            ((n : ℝ) : ℂ)⁻¹ * Complex.exp (-(u * Real.log (n : ℝ)) * Complex.I)‖
            ≤ ∑ n ∈ Finset.Icc 1 X,
              ‖((n : ℝ) : ℂ)⁻¹ * Complex.exp (-(u * Real.log (n : ℝ)) * Complex.I)‖ :=
          norm_sum_le _ _
        _ = ∑ n ∈ Finset.Icc 1 X, (1 : ℝ) / (n : ℝ) := by
          refine Finset.sum_congr rfl (fun n hn => ?_)
          have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
          have hnorm_exp : ‖Complex.exp (-(u * Real.log (n : ℝ)) * Complex.I)‖ = 1 := by
            have h1 : -(u * Real.log (n : ℝ)) * Complex.I =
                ((-(u * Real.log (n : ℝ)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
            rw [h1, Complex.norm_exp_ofReal_mul_I]
          rw [norm_mul, hnorm_exp, mul_one, norm_inv, Complex.norm_real,
            Real.norm_of_nonneg (by positivity), one_div]
    have hharm := harmonic_le_one_add_log X hX
    have hlog_le : Real.log (X : ℝ) ≤ Real.log (1 + |u|) := by
      apply Real.log_le_log (by positivity)
      have : (X : ℝ) ≤ (K : ℝ) := by exact_mod_cast hXK
      linarith
    linarith
  · push Not at hXK
    -- Split sum into [1, K-1], [K, X-1], and {X}
    let term : ℕ → ℂ := fun n =>
      ((n : ℝ) : ℂ)⁻¹ * Complex.exp (-(u * Real.log (n : ℝ)) * Complex.I)
    have hterm_norm : ∀ n : ℕ, 1 ≤ n → ‖term n‖ = 1 / (n : ℝ) := by
      intro n hn
      simp only [term]
      have h1 : -(u * Real.log (n : ℝ)) * Complex.I =
          ((-(u * Real.log (n : ℝ)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [norm_mul, h1, Complex.norm_exp_ofReal_mul_I, mul_one, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), one_div]
    have hsplit : Finset.Icc 1 X =
        Finset.Icc 1 (K - 1) ∪ (Finset.Icc K (X - 1) ∪ {X}) := by
      ext n
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]
      omega
    have hd1 : Disjoint (Finset.Icc 1 (K - 1)) (Finset.Icc K (X - 1) ∪ {X}) := by
      rw [Finset.disjoint_left]
      intro n hn1 hn2
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton] at hn1 hn2
      omega
    have hd2 : Disjoint (Finset.Icc K (X - 1)) {X} := by
      rw [Finset.disjoint_left]
      intro n hn1 hn2
      simp only [Finset.mem_Icc, Finset.mem_singleton] at hn1 hn2
      omega
    have hsum_eq : (∑ n ∈ Finset.Icc 1 X, term n) =
        (∑ n ∈ Finset.Icc 1 (K - 1), term n) +
        (∑ n ∈ Finset.Icc K (X - 1), term n) + term X := by
      rw [hsplit, Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_singleton, add_assoc]
    -- Part A: sum over [1, K-1]
    have hA : ‖∑ n ∈ Finset.Icc 1 (K - 1), term n‖ ≤ 1 + Real.log (1 + |u|) := by
      by_cases hK2 : K = 1
      · have hempty : Finset.Icc 1 (K - 1) = ∅ := by
          rw [hK2]; simp
        rw [hempty, Finset.sum_empty, norm_zero]
        have : 0 ≤ Real.log (1 + |u|) := Real.log_nonneg (by linarith)
        linarith
      · have hK_sub : 1 ≤ K - 1 := by omega
        calc
          ‖∑ n ∈ Finset.Icc 1 (K - 1), term n‖
              ≤ ∑ n ∈ Finset.Icc 1 (K - 1), ‖term n‖ := norm_sum_le _ _
          _ = ∑ n ∈ Finset.Icc 1 (K - 1), (1 : ℝ) / (n : ℝ) :=
            Finset.sum_congr rfl (fun n hn => hterm_norm n (Finset.mem_Icc.mp hn).1)
          _ ≤ 1 + Real.log ((K - 1 : ℕ) : ℝ) := harmonic_le_one_add_log (K - 1) hK_sub
          _ ≤ 1 + Real.log (1 + |u|) := by
            have hle : ((K - 1 : ℕ) : ℝ) ≤ 1 + |u| := by
              have : ((K - 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast Nat.sub_le K 1
              linarith
            have := Real.log_le_log (by positivity) hle
            linarith
    -- Part B: telescoping sum over [K, X-1]
    let g : ℕ → ℂ := fun n => Complex.exp (-(u * Real.log (n : ℝ)) * Complex.I)
    have htele : (∑ n ∈ Finset.Icc K (X - 1), (g (n + 1) - g n)) = g X - g K := by
      have hrec : ∀ m : ℕ, K ≤ m →
          (∑ n ∈ Finset.Icc K m, (g (n + 1) - g n)) = g (m + 1) - g K := by
        intro m hm
        induction m with
        | zero => omega
        | succ m' ihm =>
          by_cases hKm' : K = m' + 1
          · rw [← hKm']
            simp
          · have hsplit' : Finset.Icc K (m' + 1) = insert (m' + 1) (Finset.Icc K m') := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            have hnm : m' + 1 ∉ Finset.Icc K m' := by simp only [Finset.mem_Icc]; omega
            rw [hsplit', Finset.sum_insert hnm, ihm (by omega)]
            ring
      have h := hrec (X - 1) (by omega)
      have hXeq : X - 1 + 1 = X := by omega
      rwa [hXeq] at h
    have hdiff_B : (∑ n ∈ Finset.Icc K (X - 1),
        ((g (n + 1) - g n) / (-(u : ℂ) * Complex.I) - term n)) =
        (g X - g K) / (-(u : ℂ) * Complex.I) - ∑ n ∈ Finset.Icc K (X - 1), term n := by
      rw [Finset.sum_sub_distrib]
      congr 1
      simp only [div_eq_mul_inv, ← Finset.sum_mul, htele]
    have hB_err : ‖(g X - g K) / (-(u : ℂ) * Complex.I) -
        ∑ n ∈ Finset.Icc K (X - 1), term n‖ ≤ 12 := by
      rw [← hdiff_B]
      calc
        ‖∑ n ∈ Finset.Icc K (X - 1),
            ((g (n + 1) - g n) / (-(u : ℂ) * Complex.I) - term n)‖
            ≤ ∑ n ∈ Finset.Icc K (X - 1),
              ‖(g (n + 1) - g n) / (-(u : ℂ) * Complex.I) - term n‖ := norm_sum_le _ _
        _ ≤ ∑ n ∈ Finset.Icc K (X - 1), 2 * (1 + |u|) / (n : ℝ) ^ 2 := by
          refine Finset.sum_le_sum (fun n hn => ?_)
          have hn1 : 1 ≤ n := le_trans hK1 (Finset.mem_Icc.mp hn).1
          exact mvt_step_bound u hu_ne n hn1
        _ = 2 * (1 + |u|) * ∑ n ∈ Finset.Icc K (X - 1), (1 : ℝ) / (n : ℝ) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun n _ => by ring)
        _ ≤ 2 * (1 + |u|) * (2 / (K : ℝ)) := by
          have htail := inv_sq_tail_le K hK1 (X - 1) (by omega)
          have hinv0 : (0 : ℝ) ≤ 1 / ((X - 1 : ℕ) : ℝ) := by positivity
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = 4 * ((1 + |u|) / (K : ℝ)) := by ring
        _ ≤ 4 * 3 := by
          have hdiv : (1 + |u|) / (K : ℝ) ≤ 3 := by
            rw [div_le_iff₀ (by positivity)]
            linarith
          linarith
        _ = 12 := by norm_num
    have hmain_B : ‖(g X - g K) / (-(u : ℂ) * Complex.I)‖ ≤ 4 := by
      have hg_norm : ∀ m : ℕ, ‖g m‖ = 1 := by
        intro m
        simp only [g]
        have h1 : -(u * Real.log (m : ℝ)) * Complex.I =
            ((-(u * Real.log (m : ℝ)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [h1, Complex.norm_exp_ofReal_mul_I]
      have hden_norm : ‖-(u : ℂ) * Complex.I‖ = |u| := by simp [Complex.norm_real]
      rw [norm_div, hden_norm, div_le_iff₀ (abs_pos.mpr hu_ne)]
      have hsub : ‖g X - g K‖ ≤ 2 := by
        calc
          ‖g X - g K‖ ≤ ‖g X‖ + ‖g K‖ := norm_sub_le _ _
          _ = 2 := by rw [hg_norm X, hg_norm K]; norm_num
      linarith
    have hB : ‖∑ n ∈ Finset.Icc K (X - 1), term n‖ ≤ 16 := by
      have hrew : (∑ n ∈ Finset.Icc K (X - 1), term n) =
          (g X - g K) / (-(u : ℂ) * Complex.I) -
          ((g X - g K) / (-(u : ℂ) * Complex.I) - ∑ n ∈ Finset.Icc K (X - 1), term n) := by ring
      rw [hrew]
      calc
        ‖(g X - g K) / (-(u : ℂ) * Complex.I) -
            ((g X - g K) / (-(u : ℂ) * Complex.I) - ∑ n ∈ Finset.Icc K (X - 1), term n)‖
            ≤ ‖(g X - g K) / (-(u : ℂ) * Complex.I)‖ +
              ‖(g X - g K) / (-(u : ℂ) * Complex.I) - ∑ n ∈ Finset.Icc K (X - 1), term n‖ :=
          norm_sub_le _ _
        _ ≤ 4 + 12 := by linarith
        _ = 16 := by norm_num
    have hC : ‖term X‖ ≤ 1 := by
      rw [hterm_norm X hX, div_le_iff₀ (by positivity), one_mul]
      exact_mod_cast hX
    change ‖∑ n ∈ Finset.Icc 1 X, term n‖ ≤ Real.log (1 + |u|) + 18
    rw [hsum_eq]
    have htri2 := norm_add_le (∑ n ∈ Finset.Icc 1 (K - 1), term n)
      (∑ n ∈ Finset.Icc K (X - 1), term n)
    calc
      ‖(∑ n ∈ Finset.Icc 1 (K - 1), term n) + (∑ n ∈ Finset.Icc K (X - 1), term n) + term X‖
          ≤ ‖(∑ n ∈ Finset.Icc 1 (K - 1), term n) + (∑ n ∈ Finset.Icc K (X - 1), term n)‖ +
            ‖term X‖ := norm_add_le _ _
      _ ≤ ‖∑ n ∈ Finset.Icc 1 (K - 1), term n‖ + ‖∑ n ∈ Finset.Icc K (X - 1), term n‖ +
            ‖term X‖ := by linarith
      _ ≤ (1 + Real.log (1 + |u|)) + 16 + 1 := by linarith
      _ = Real.log (1 + |u|) + 18 := by ring

private lemma counterexample_lower_bound (c : ℝ) (hc : 0 < c) :
    ∃ (X : ℕ) (f : ℕ → ℂ),
      3 ≤ X ∧
      IsCompletelyMultiplicativeBounded f ∧
      halaszL (truncDirichlet f X) (Nat.floor ((Real.log (X : ℝ)) ^ 2) + 1) <
        c * intervalSup (truncDirichlet f X)
          (-((Real.log (X : ℝ)) ^ 2)) ((Real.log (X : ℝ)) ^ 2) := by
  let Y : ℝ := max 4 ((52 / c) ^ 2 + 1)
  have hY4 : 4 ≤ Y := le_max_left _ _
  have hYc : (52 / c) ^ 2 + 1 ≤ Y := le_max_right _ _
  let X : ℕ := Nat.ceil (Real.exp Y) + 3
  have hX3 : 3 ≤ X := by omega
  have hX1 : 1 ≤ X := by omega
  have hX_ge_exp : Real.exp Y ≤ (X : ℝ) := by
    have h1 : Real.exp Y ≤ (Nat.ceil (Real.exp Y) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (Real.exp Y) : ℝ) ≤ (X : ℝ) := by
      simp only [X]; push_cast; linarith
    linarith
  set y : ℝ := Real.log (X : ℝ)
  have hyY : Y ≤ y := by
    have := Real.log_le_log (Real.exp_pos Y) hX_ge_exp
    rwa [Real.log_exp] at this
  have hy4 : 4 ≤ y := le_trans hY4 hyY
  have hy_pos : 0 < y := by linarith
  let N₀ : ℕ := Nat.floor (y ^ 2)
  let M : ℕ := N₀ + 1
  let f : ℕ → ℂ := fun n => Complex.exp (((N₀ : ℝ) * Real.log (n : ℝ) : ℝ) * Complex.I)
  have hf_mult : IsCompletelyMultiplicativeBounded f := by
    refine ⟨?_, ?_, ?_⟩
    · simp [f]
    · intro m n hm hn
      simp only [f]
      rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
      have harg : (((N₀ : ℝ) * (Real.log (m : ℝ) + Real.log (n : ℝ)) : ℝ) : ℂ) * Complex.I =
          (((N₀ : ℝ) * Real.log (m : ℝ) : ℝ) : ℂ) * Complex.I +
          (((N₀ : ℝ) * Real.log (n : ℝ) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.exp_add]
    · intro n
      simp only [f]
      rw [Complex.norm_exp_ofReal_mul_I]
  -- Simplify truncDirichlet f X t as a shifted zeta partial sum
  have hD_eq : ∀ t : ℝ, truncDirichlet f X t =
      ∑ n ∈ Finset.Icc 1 X,
        ((n : ℝ) : ℂ)⁻¹ * Complex.exp (-((t - (N₀ : ℝ)) * Real.log (n : ℝ)) * Complex.I) := by
    intro t
    unfold truncDirichlet
    refine Finset.sum_congr rfl (fun n _ => ?_)
    simp only [f]
    have hmul : Complex.exp (((N₀ : ℝ) * Real.log (n : ℝ) : ℝ) * Complex.I) * ((n : ℝ) : ℂ)⁻¹ *
        Complex.exp (-(t * Real.log (n : ℝ)) * Complex.I) =
        ((n : ℝ) : ℂ)⁻¹ * (Complex.exp (((N₀ : ℝ) * Real.log (n : ℝ) : ℝ) * Complex.I) *
          Complex.exp (-(t * Real.log (n : ℝ)) * Complex.I)) := by ring
    rw [hmul, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  -- Global uniform bound on truncDirichlet f X t (for BddAbove and peak term)
  have hD_le_harm : ∀ t : ℝ, ‖truncDirichlet f X t‖ ≤ 1 + y := by
    intro t
    rw [hD_eq t]
    calc
      ‖∑ n ∈ Finset.Icc 1 X,
          ((n : ℝ) : ℂ)⁻¹ * Complex.exp (-((t - (N₀ : ℝ)) * Real.log (n : ℝ)) * Complex.I)‖
          ≤ ∑ n ∈ Finset.Icc 1 X,
            ‖((n : ℝ) : ℂ)⁻¹ * Complex.exp (-((t - (N₀ : ℝ)) * Real.log (n : ℝ)) * Complex.I)‖ :=
        norm_sum_le _ _
      _ = ∑ n ∈ Finset.Icc 1 X, (1 : ℝ) / (n : ℝ) := by
        refine Finset.sum_congr rfl (fun n hn => ?_)
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
        have h1 : -((t - (N₀ : ℝ)) * Real.log (n : ℝ)) * Complex.I =
            ((-((t - (N₀ : ℝ)) * Real.log (n : ℝ)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [norm_mul, h1, Complex.norm_exp_ofReal_mul_I, mul_one, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (by positivity), one_div]
      _ ≤ 1 + y := harmonic_le_one_add_log X hX1
  -- Lower bound on intervalSup over [-y^2, y^2] at t = N₀
  have hN₀_le : (N₀ : ℝ) ≤ y ^ 2 := Nat.floor_le (sq_nonneg y)
  have hN₀_gt : y ^ 2 - 1 < (N₀ : ℝ) := by
    have := Nat.lt_floor_add_one (y ^ 2)
    linarith
  have hsup_ge : y ≤ intervalSup (truncDirichlet f X) (-(y ^ 2)) (y ^ 2) := by
    have hbdd : BddAbove ((fun t => ‖truncDirichlet f X t‖) '' Set.Icc (-(y ^ 2)) (y ^ 2)) := by
      refine ⟨1 + y, ?_⟩
      rintro _ ⟨t, _, rfl⟩
      exact hD_le_harm t
    have hmem : (N₀ : ℝ) ∈ Set.Icc (-(y ^ 2)) (y ^ 2) := ⟨by nlinarith, hN₀_le⟩
    have hpeak : ‖truncDirichlet f X (N₀ : ℝ)‖ = ∑ n ∈ Finset.Icc 1 X, (1 : ℝ) / (n : ℝ) := by
      rw [hD_eq (N₀ : ℝ)]
      have hsimp : (∑ n ∈ Finset.Icc 1 X,
          ((n : ℝ) : ℂ)⁻¹ * Complex.exp (-(((N₀ : ℝ) - (N₀ : ℝ)) * Real.log (n : ℝ)) * Complex.I)) =
          ((∑ n ∈ Finset.Icc 1 X, (1 : ℝ) / (n : ℝ) : ℝ) : ℂ) := by
        push_cast
        refine Finset.sum_congr rfl (fun n _ => ?_)
        simp [one_div]
      rw [hsimp, Complex.norm_real, Real.norm_of_nonneg
        (Finset.sum_nonneg (fun n _ => by positivity))]
    calc
      y ≤ ∑ n ∈ Finset.Icc 1 X, (1 : ℝ) / (n : ℝ) := log_le_harmonic X hX1
      _ = ‖truncDirichlet f X (N₀ : ℝ)‖ := hpeak.symm
      _ ≤ intervalSup (truncDirichlet f X) (-(y ^ 2)) (y ^ 2) :=
        le_csSup hbdd ⟨(N₀ : ℝ), hmem, rfl⟩
  -- Upper bound on halaszL (truncDirichlet f X) M
  have hL_upper : halaszL (truncDirichlet f X) M ≤ 52 * Real.sqrt y := by
    unfold halaszL
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    -- Separate N = (N₀ : ℤ) from N ≠ (N₀ : ℤ)
    have hN₀_mem : (N₀ : ℤ) ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) := by
      simp only [Finset.mem_Icc, M]
      omega
    rw [← Finset.add_sum_erase _ _ hN₀_mem]
    -- Peak term N = N₀: bounded by 4
    have hpeak_term :
        (1 / (((N₀ : ℤ) : ℝ) ^ 2 + 1)) *
          (intervalSup (truncDirichlet f X) (((N₀ : ℤ) : ℝ) - 1 / 2) (((N₀ : ℤ) : ℝ) + 1 / 2)) ^ 2 ≤
        4 := by
      have hbdd : BddAbove ((fun t => ‖truncDirichlet f X t‖) ''
          Set.Icc (((N₀ : ℤ) : ℝ) - 1 / 2) (((N₀ : ℤ) : ℝ) + 1 / 2)) := by
        refine ⟨1 + y, ?_⟩; rintro _ ⟨t, _, rfl⟩; exact hD_le_harm t
      have h0 : 0 ≤ intervalSup (truncDirichlet f X) (((N₀ : ℤ) : ℝ) - 1 / 2) (((N₀ : ℤ) : ℝ) + 1 / 2) :=
        intervalSup_nonneg _ (by linarith) hbdd
      have hle : intervalSup (truncDirichlet f X) (((N₀ : ℤ) : ℝ) - 1 / 2) (((N₀ : ℤ) : ℝ) + 1 / 2) ≤ 1 + y :=
        intervalSup_le _ (by linarith) (fun t _ => hD_le_harm t)
      have hN₀_half : y ^ 2 / 2 ≤ ((N₀ : ℤ) : ℝ) := by
        have : ((N₀ : ℤ) : ℝ) = (N₀ : ℝ) := by simp
        rw [this]
        nlinarith
      have hden : y ^ 4 / 4 ≤ ((N₀ : ℤ) : ℝ) ^ 2 + 1 := by
        nlinarith
      have hnum : (intervalSup (truncDirichlet f X) (((N₀ : ℤ) : ℝ) - 1 / 2) (((N₀ : ℤ) : ℝ) + 1 / 2)) ^ 2 ≤
          4 * y ^ 2 := by
        nlinarith
      rw [one_div, inv_mul_le_iff₀ (by positivity)]
      nlinarith
    -- Off-peak bound: for every N ≠ N₀ with |N| ≤ M, intervalSup ≤ 20 + 4 * √y
    have hoff_bound : ∀ N ∈ (Finset.Icc (-(M : ℤ)) (M : ℤ)).erase (N₀ : ℤ),
        (1 / ((N : ℝ) ^ 2 + 1)) *
          (intervalSup (truncDirichlet f X) ((N : ℝ) - 1 / 2) ((N : ℝ) + 1 / 2)) ^ 2 ≤
        (1 / ((N : ℝ) ^ 2 + 1)) * (20 + 4 * Real.sqrt y) ^ 2 := by
      intro N hN
      have hne : N ≠ (N₀ : ℤ) := (Finset.mem_erase.mp hN).1
      have hN_mem := Finset.mem_Icc.mp (Finset.mem_erase.mp hN).2
      have hbdd : BddAbove ((fun t => ‖truncDirichlet f X t‖) ''
          Set.Icc ((N : ℝ) - 1 / 2) ((N : ℝ) + 1 / 2)) := by
        refine ⟨1 + y, ?_⟩; rintro _ ⟨t, _, rfl⟩; exact hD_le_harm t
      have h0 : 0 ≤ intervalSup (truncDirichlet f X) ((N : ℝ) - 1 / 2) ((N : ℝ) + 1 / 2) :=
        intervalSup_nonneg _ (by linarith) hbdd
      have hle : intervalSup (truncDirichlet f X) ((N : ℝ) - 1 / 2) ((N : ℝ) + 1 / 2) ≤
          20 + 4 * Real.sqrt y := by
        refine intervalSup_le _ (by linarith) (fun t ht => ?_)
        rw [hD_eq t]
        have hdiff_int : (1 : ℝ) ≤ |(N : ℝ) - (N₀ : ℝ)| := by
          have : (1 : ℤ) ≤ |N - (N₀ : ℤ)| := Int.one_le_abs (sub_ne_zero.mpr hne)
          have hcast : ((|N - (N₀ : ℤ)| : ℤ) : ℝ) = |(N : ℝ) - (N₀ : ℝ)| := by
            push_cast; rfl
          rw [← hcast]
          exact_mod_cast this
        have hu_ge : 1 / 2 ≤ |t - (N₀ : ℝ)| := by
          have htN : |t - (N : ℝ)| ≤ 1 / 2 := by
            rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
          have htri := abs_sub_abs_le_abs_sub ((N : ℝ) - (N₀ : ℝ)) ((N : ℝ) - t)
          have heq : (N : ℝ) - (N₀ : ℝ) - ((N : ℝ) - t) = t - (N₀ : ℝ) := by ring
          rw [heq, abs_sub_comm (N : ℝ) t] at htri
          linarith
        have hdir := dirichlet_off_peak_bound (t - (N₀ : ℝ)) hu_ge X hX1
        have hN_abs : |(N : ℝ)| ≤ y ^ 2 + 1 := by
          rw [abs_le]
          have h1 : -(M : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_mem.1
          have h2 : (N : ℝ) ≤ (M : ℝ) := by exact_mod_cast hN_mem.2
          have hM_eq : (M : ℝ) = (N₀ : ℝ) + 1 := by simp [M]
          constructor <;> linarith
        have hu_le : 1 + |t - (N₀ : ℝ)| ≤ 3 * y ^ 2 := by
          have htN : |t - (N : ℝ)| ≤ 1 / 2 := by
            rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
          have htri : |t - (N₀ : ℝ)| ≤ |t - (N : ℝ)| + |(N : ℝ)| + (N₀ : ℝ) := by
            calc
              |t - (N₀ : ℝ)| = |(t - (N : ℝ)) + ((N : ℝ) - (N₀ : ℝ))| := by ring_nf
              _ ≤ |t - (N : ℝ)| + |(N : ℝ) - (N₀ : ℝ)| := abs_add_le _ _
              _ ≤ |t - (N : ℝ)| + (|(N : ℝ)| + |(N₀ : ℝ)|) := by
                linarith [abs_sub (N : ℝ) (N₀ : ℝ)]
              _ = |t - (N : ℝ)| + |(N : ℝ)| + (N₀ : ℝ) := by
                have hN0_abs : |(N₀ : ℝ)| = (N₀ : ℝ) := abs_of_nonneg (Nat.cast_nonneg N₀)
                linarith
          nlinarith
        have hlog_bd : Real.log (1 + |t - (N₀ : ℝ)|) ≤ 2 + 4 * Real.sqrt y := by
          have h1 : Real.log (1 + |t - (N₀ : ℝ)|) ≤ Real.log (3 * y ^ 2) :=
            Real.log_le_log (by positivity) hu_le
          have h2 : Real.log (3 * y ^ 2) = Real.log 3 + 2 * Real.log y := by
            rw [Real.log_mul (by norm_num) (ne_of_gt (sq_pos_of_pos hy_pos)), Real.log_pow]
            ring
          have hlog3 : Real.log 3 ≤ 2 := by
            have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
            linarith
          have hlogy : Real.log y ≤ 2 * Real.sqrt y := by
            have hsq : y = (Real.sqrt y) ^ 2 := (Real.sq_sqrt (le_of_lt hy_pos)).symm
            conv_lhs => rw [hsq]
            rw [Real.log_pow]
            have hsr := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hy_pos)
            push_cast
            linarith
          linarith
        have hdir' : ‖∑ n ∈ Finset.Icc 1 X,
            ((n : ℝ) : ℂ)⁻¹ * Complex.exp (-(((t : ℂ) - ((N₀ : ℝ) : ℂ)) * (Real.log (n : ℝ) : ℂ)) * Complex.I)‖ ≤
            Real.log (1 + |t - (N₀ : ℝ)|) + 18 := by
          simpa [Complex.ofReal_sub] using hdir
        linarith
      have hsq : (intervalSup (truncDirichlet f X) ((N : ℝ) - 1 / 2) ((N : ℝ) + 1 / 2)) ^ 2 ≤
          (20 + 4 * Real.sqrt y) ^ 2 := by
        nlinarith [Real.sqrt_nonneg y]
      exact mul_le_mul_of_nonneg_left hsq (by positivity)
    have hoff_sum :
        (∑ N ∈ (Finset.Icc (-(M : ℤ)) (M : ℤ)).erase (N₀ : ℤ),
          (1 / ((N : ℝ) ^ 2 + 1)) *
            (intervalSup (truncDirichlet f X) ((N : ℝ) - 1 / 2) ((N : ℝ) + 1 / 2)) ^ 2) ≤
        4 * (20 + 4 * Real.sqrt y) ^ 2 := by
      calc
        _ ≤ ∑ N ∈ (Finset.Icc (-(M : ℤ)) (M : ℤ)).erase (N₀ : ℤ),
            (1 / ((N : ℝ) ^ 2 + 1)) * (20 + 4 * Real.sqrt y) ^ 2 :=
          Finset.sum_le_sum hoff_bound
        _ = (∑ N ∈ (Finset.Icc (-(M : ℤ)) (M : ℤ)).erase (N₀ : ℤ),
            (1 / ((N : ℝ) ^ 2 + 1))) * (20 + 4 * Real.sqrt y) ^ 2 := by
          rw [← Finset.sum_mul]
        _ ≤ (∑ N ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (1 / ((N : ℝ) ^ 2 + 1))) *
            (20 + 4 * Real.sqrt y) ^ 2 := by
          apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
            (fun _ _ _ => by positivity)
        _ ≤ 4 * (20 + 4 * Real.sqrt y) ^ 2 :=
          mul_le_mul_of_nonneg_right (weight_sum_le_four M) (sq_nonneg _)
    have hsq_sr : (Real.sqrt y) ^ 2 = y := Real.sq_sqrt (le_of_lt hy_pos)
    have hsr2 : 2 ≤ Real.sqrt y := by
      rw [Real.le_sqrt (by norm_num) (le_of_lt hy_pos)]
      linarith
    have hfinal : 4 + 4 * (20 + 4 * Real.sqrt y) ^ 2 ≤ (52 * Real.sqrt y) ^ 2 := by
      nlinarith [Real.sqrt_nonneg y]
    linarith
  -- Conclude halaszL < c * intervalSup
  have h52_lt : 52 * Real.sqrt y < c * y := by
    have hsr_gt : 52 / c < Real.sqrt y := by
      rw [Real.lt_sqrt (by positivity)]
      linarith
    have h1 : 52 < c * Real.sqrt y := by
      have := mul_lt_mul_of_pos_left hsr_gt hc
      rwa [mul_div_cancel₀ _ (ne_of_gt hc)] at this
    have h2 : 52 * Real.sqrt y < c * Real.sqrt y * Real.sqrt y :=
      mul_lt_mul_of_pos_right h1 (Real.sqrt_pos.mpr hy_pos)
    rw [mul_assoc, Real.mul_self_sqrt (le_of_lt hy_pos)] at h2
    exact h2
  refine ⟨X, f, hX3, hf_mult, ?_⟩
  have hcy : c * y ≤ c * intervalSup (truncDirichlet f X) (-(y ^ 2)) (y ^ 2) :=
    mul_le_mul_of_nonneg_left hsup_ge (le_of_lt hc)
  exact lt_of_le_of_lt hL_upper (lt_of_lt_of_le h52_lt hcy)

theorem solution :
    (∀ (G : ℝ → ℂ) (M : ℕ) (B : ℝ), 0 ≤ B →
      (∀ t ∈ Set.Icc (-(M : ℝ) - 1 / 2) ((M : ℝ) + 1 / 2), ‖G t‖ ≤ B) →
      halaszL G M ≤ 2 * B) ∧
    (∀ (G : ℝ → ℂ) (M : ℕ),
      BddAbove ((fun t => ‖G t‖) '' Set.Icc (-(M : ℝ) - 1 / 2) ((M : ℝ) + 1 / 2)) →
      halaszL G M ≤ 2 * intervalSup G (-(M : ℝ) - 1 / 2) ((M : ℝ) + 1 / 2)) ∧
    (∀ (G : ℝ → ℂ) (M : ℕ),
      BddAbove ((fun t => ‖G t‖) '' Set.Icc (-(M : ℝ) - 1 / 2) ((M : ℝ) + 1 / 2)) →
      ∀ t ∈ Set.Icc (-(M : ℝ)) (M : ℝ),
        ‖G t‖ / (Real.sqrt 2 * (1 + |t|)) ≤ halaszL G M) ∧
    (∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 → halaszProfile u ≤ halaszProfile v) ∧
    (∀ m : ℝ, 0 ≤ m → halaszProfile (Real.exp (-m)) = (1 + m) * Real.exp (-m)) ∧
    (∀ (G : ℝ → ℂ) (M : ℕ) (x C₀ m : ℝ), 1 < x → 1 ≤ C₀ → 0 ≤ m →
      (∀ t ∈ Set.Icc (-(M : ℝ) - 1 / 2) ((M : ℝ) + 1 / 2),
        ‖G t‖ ≤ C₀ * Real.log x * Real.exp (-m)) →
      halaszProfile (min 1 (halaszL G M / Real.log x)) ≤
        2 * C₀ * (1 + m) * Real.exp (-m)) ∧
    (∀ c : ℝ, 0 < c →
      ∃ (X : ℕ) (f : ℕ → ℂ),
        3 ≤ X ∧
        IsCompletelyMultiplicativeBounded f ∧
        halaszL (truncDirichlet f X) (Nat.floor ((Real.log (X : ℝ)) ^ 2) + 1) <
          c * intervalSup (truncDirichlet f X)
            (-((Real.log (X : ℝ)) ^ 2)) ((Real.log (X : ℝ)) ^ 2)) :=
  ⟨halaszL_le_two_mul,
   halaszL_le_two_mul_intervalSup,
   weighted_le_halaszL,
   halaszProfile_mono,
   fun m _ => halaszProfile_exp_neg m,
   classical_halasz_from_new,
   counterexample_lower_bound⟩

end OMA.S_mo_297421

theorem OMA.solution : type_of% @OMA.S_mo_297421.main :=
  OMA.S_mo_297421.solution
