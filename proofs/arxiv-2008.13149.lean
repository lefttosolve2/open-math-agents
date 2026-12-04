import OMAStatements.S_arxiv_2008_13149

open OMA.S_arxiv_2008_13149

private lemma root_pow_2m (n k : ℕ) (hn : 1 ≤ n) :
    (Complex.exp (Real.pi * Complex.I / 2 ^ n) ^ (2 * k + 1)) ^ (2 ^ n) = -1 := by
  rw [← pow_mul, ← Complex.exp_nat_mul]
  have hpow : ((2 * k + 1) * 2 ^ n : ℕ) = (2 * k + 1) * 2 ^ n := rfl
  have harg : (((2 * k + 1) * 2 ^ n : ℕ) : ℂ) * (Real.pi * Complex.I / 2 ^ n) =
      ((2 * k + 1 : ℕ) : ℂ) * (Real.pi * Complex.I) := by
    push_cast
    have h2n : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    field_simp
  rw [harg, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
  exact Odd.neg_one_pow ⟨k, rfl⟩

private lemma denom_ne_zero (n k : ℕ) (hn : 1 ≤ n) (z : ℂ) (hz : z ^ (2 ^ n) ≠ -1) :
    1 - Complex.exp (Real.pi * Complex.I / 2 ^ n) ^ (2 * k + 1) * z ≠ 0 ∧
    1 - (Complex.exp (Real.pi * Complex.I / 2 ^ n) ^ (2 * k + 1))⁻¹ * z ≠ 0 := by
  set ζ := Complex.exp (Real.pi * Complex.I / 2 ^ n) ^ (2 * k + 1)
  have hζ : ζ ^ (2 ^ n) = -1 := root_pow_2m n k hn
  have hζinv : (ζ⁻¹) ^ (2 ^ n) = -1 := by rw [inv_pow, hζ, inv_neg, inv_one]
  constructor
  · intro h
    have h1 : ζ * z = 1 := sub_eq_zero.1 h |>.symm
    have h2 : (ζ * z) ^ (2 ^ n) = 1 := by rw [h1, one_pow]
    rw [mul_pow, hζ] at h2
    apply hz
    linear_combination -h2
  · intro h
    have h1 : ζ⁻¹ * z = 1 := sub_eq_zero.1 h |>.symm
    have h2 : (ζ⁻¹ * z) ^ (2 ^ n) = 1 := by rw [h1, one_pow]
    rw [mul_pow, hζinv] at h2
    apply hz
    linear_combination -h2

private lemma sum_roots_pow (n r : ℕ) (hn : 1 ≤ n) (hr0 : 1 ≤ r) (hr : r < 2 ^ n) :
    ∑ k ∈ Finset.range (2 ^ (n - 1)),
      ((Complex.exp (Real.pi * Complex.I / 2 ^ n) ^ (2 * k + 1)) ^ r +
       ((Complex.exp (Real.pi * Complex.I / 2 ^ n) ^ (2 * k + 1))⁻¹) ^ r) = 0 := by
  set m := 2 ^ (n - 1)
  set q := Complex.exp (Real.pi * Complex.I / 2 ^ n)
  have h2m : 2 * m = 2 ^ n := by
    have : n = (n - 1) + 1 := by omega
    conv_rhs => rw [this, pow_succ]
    ring
  have hqm : q ^ (2 ^ n) = -1 := by
    simpa [pow_one] using root_pow_2m n 0 hn
  have hq_ne : q ≠ 0 := Complex.exp_ne_zero _
  by_cases hodd : Odd r
  · have hpair : ∀ k ∈ Finset.range m,
        ((q ^ (2 * (m - 1 - k) + 1)) ^ r) = -(((q ^ (2 * k + 1))⁻¹) ^ r) := by
      intro k hk
      have hkm : k < m := Finset.mem_range.1 hk
      have hidx : 2 * (m - 1 - k) + 1 + (2 * k + 1) = 2 ^ n := by omega
      have hmul : q ^ (2 * (m - 1 - k) + 1) * q ^ (2 * k + 1) = -1 := by
        rw [← pow_add, hidx, hqm]
      have hrel : q ^ (2 * (m - 1 - k) + 1) = -(q ^ (2 * k + 1))⁻¹ := by
        have hne : q ^ (2 * k + 1) ≠ 0 := pow_ne_zero _ hq_ne
        apply mul_right_cancel₀ hne
        rw [hmul, neg_mul, inv_mul_cancel₀ hne]
      rw [hrel, neg_pow, hodd.neg_one_pow, neg_one_mul]
    rw [Finset.sum_add_distrib]
    have hrev : ∑ k ∈ Finset.range m, (q ^ (2 * k + 1)) ^ r =
        ∑ k ∈ Finset.range m, (q ^ (2 * (m - 1 - k) + 1)) ^ r :=
      (Finset.sum_range_reflect (fun k => (q ^ (2 * k + 1)) ^ r) m).symm
    rw [hrev]
    have hsum_neg : ∑ k ∈ Finset.range m, (q ^ (2 * (m - 1 - k) + 1)) ^ r =
        - ∑ k ∈ Finset.range m, ((q ^ (2 * k + 1))⁻¹) ^ r := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl hpair
    rw [hsum_neg, neg_add_cancel]
  · rw [Nat.not_odd_iff_even] at hodd
    rcases hodd with ⟨t, rfl⟩
    have ht0 : 1 ≤ t := by omega
    have htm : t < m := by omega
    have hgeom : ∀ w : ℂ, w ≠ 1 → w ^ m = 1 → ∑ k ∈ Finset.range m, w ^ k = 0 := by
      intro w hw1 hwm
      have h := geom_sum_mul w m
      rw [hwm, sub_self] at h
      exact (mul_eq_zero.1 h).resolve_right (sub_ne_zero.2 hw1)
    have hq2r_pow : (q ^ (2 * (t + t))) ^ m = 1 := by
      rw [← pow_mul, ← Complex.exp_nat_mul]
      have harg : (((2 * (t + t)) * m : ℕ) : ℂ) * (Real.pi * Complex.I / 2 ^ n) =
          ((2 * t : ℕ) : ℂ) * (Real.pi * Complex.I) := by
        have h1 : 2 * (t + t) * m = 2 * t * 2 ^ n := by
          calc 2 * (t + t) * m = 2 * t * (2 * m) := by ring
            _ = 2 * t * 2 ^ n := by rw [h2m]
        rw [h1]
        push_cast
        have h2n : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
        field_simp
      rw [harg, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
      exact (even_two_mul t).neg_one_pow
    have hq2r_ne : q ^ (2 * (t + t)) ≠ 1 := by
      rw [← Complex.exp_nat_mul]
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨j, hj⟩
      have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have harg_im : ((((2 * (t + t) : ℕ) : ℂ) * (Real.pi * Complex.I / 2 ^ n))).im =
          ((2 * (t + t) : ℕ) : ℝ) * Real.pi / 2 ^ n := by
        have h1 : (((2 * (t + t) : ℕ) : ℂ) * (Real.pi * Complex.I / 2 ^ n)) =
            ((((2 * (t + t) : ℕ) : ℝ) * Real.pi / 2 ^ n : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [h1, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
        ring
      have hj_im : ((j : ℂ) * (2 * Real.pi * Complex.I)).im = (j : ℝ) * (2 * Real.pi) := by
        have h1 : (j : ℂ) * (2 * Real.pi * Complex.I) = (((j : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [h1, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
        ring
      have hEq := congrArg Complex.im hj
      rw [harg_im, hj_im] at hEq
      push_cast at hEq
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      have hj_eq : (t : ℝ) = (j : ℝ) * (m : ℝ) := by
        have h2m_r : (2 : ℝ) ^ n = 2 * (m : ℝ) := by exact_mod_cast h2m.symm
        rw [h2m_r] at hEq
        have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
        field_simp [hpi, ne_of_gt hm_pos] at hEq
        linarith
      have hj_int : (t : ℤ) = j * (m : ℤ) := by exact_mod_cast hj_eq
      have h0 : 0 < (t : ℤ) := by omega
      have h1 : (t : ℤ) < (m : ℤ) := by omega
      have hj_pos : 0 < j := by nlinarith
      nlinarith
    have hs1 : ∑ k ∈ Finset.range m, (q ^ (2 * k + 1)) ^ (t + t) = 0 := by
      have hrew : ∀ k, (q ^ (2 * k + 1)) ^ (t + t) = q ^ (t + t) * (q ^ (2 * (t + t))) ^ k := by
        intro k
        rw [← pow_mul, ← pow_mul, ← pow_add]
        congr 1; ring
      simp_rw [hrew, ← Finset.mul_sum, hgeom _ hq2r_ne hq2r_pow, mul_zero]
    have hq2rinv_pow : ((q ^ (2 * (t + t)))⁻¹) ^ m = 1 := by rw [inv_pow, hq2r_pow, inv_one]
    have hq2rinv_ne : (q ^ (2 * (t + t)))⁻¹ ≠ 1 := by
      intro h; exact hq2r_ne (inv_eq_one.1 h)
    have hs2 : ∑ k ∈ Finset.range m, ((q ^ (2 * k + 1))⁻¹) ^ (t + t) = 0 := by
      have hrew : ∀ k, ((q ^ (2 * k + 1))⁻¹) ^ (t + t) =
          (q ^ (t + t))⁻¹ * ((q ^ (2 * (t + t)))⁻¹) ^ k := by
        intro k
        rw [inv_pow, inv_pow, ← pow_mul, ← pow_mul, ← mul_inv, ← pow_add]
        congr 2; ring
      simp_rw [hrew, ← Finset.mul_sum, hgeom _ hq2rinv_ne hq2rinv_pow, mul_zero]
    rw [Finset.sum_add_distrib, hs1, hs2, add_zero]

private lemma main_of_sq_ne_one (n : ℕ) (hn : 1 ≤ n) (z : ℂ)
    (hz : z ^ (2 ^ n) ≠ -1) (hz2 : z ^ 2 ≠ 1) :
    (1 / (2 ^ (n - 1) : ℂ)) * ∑ k ∈ Finset.range (2 ^ (n - 1)),
        (1 + z ^ (2 ^ n)) /
          ((1 - Complex.exp (Real.pi * Complex.I / 2 ^ n) ^ (2 * k + 1) * z) *
            (1 - (Complex.exp (Real.pi * Complex.I / 2 ^ n) ^ (2 * k + 1))⁻¹ * z)) =
      ∑ j ∈ Finset.range (2 ^ (n - 1)), z ^ (2 * j) := by
  set m := 2 ^ (n - 1)
  set q := Complex.exp (Real.pi * Complex.I / 2 ^ n)
  have h2m : 2 * m = 2 ^ n := by
    have : n = (n - 1) + 1 := by omega
    conv_rhs => rw [this, pow_succ]
    ring
  have hgeom_rhs : (1 - z ^ 2) * ∑ j ∈ Finset.range m, z ^ (2 * j) = 1 - z ^ (2 ^ n) := by
    have h1 : ∀ j, z ^ (2 * j) = (z ^ 2) ^ j := fun j => pow_mul z 2 j
    simp_rw [h1]
    have hg := mul_geom_sum (z ^ 2) m
    have hpow : (z ^ 2) ^ m = z ^ (2 ^ n) := by rw [← pow_mul, h2m]
    rw [hpow] at hg
    linear_combination -hg
  have hterm : ∀ k ∈ Finset.range m,
      (1 - z ^ 2) * ((1 + z ^ (2 ^ n)) /
        ((1 - q ^ (2 * k + 1) * z) * (1 - (q ^ (2 * k + 1))⁻¹ * z))) =
      (∑ r ∈ Finset.range (2 ^ n), ((q ^ (2 * k + 1)) ^ r + ((q ^ (2 * k + 1))⁻¹) ^ r) * z ^ r) -
        (1 + z ^ (2 ^ n)) := by
    intro k _
    set ζ := q ^ (2 * k + 1)
    have hζ_ne : ζ ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
    obtain ⟨hd1, hd2⟩ := denom_ne_zero n k hn z hz
    change 1 - ζ * z ≠ 0 at hd1
    change 1 - ζ⁻¹ * z ≠ 0 at hd2
    have hpf : (1 - z ^ 2) / ((1 - ζ * z) * (1 - ζ⁻¹ * z)) =
        1 / (1 - ζ * z) + 1 / (1 - ζ⁻¹ * z) - 1 := by
      have hinv : ζ * ζ⁻¹ = 1 := mul_inv_cancel₀ hζ_ne
      rw [div_eq_iff (mul_ne_zero hd1 hd2)]
      have h1 : 1 / (1 - ζ * z) * ((1 - ζ * z) * (1 - ζ⁻¹ * z)) = 1 - ζ⁻¹ * z := by
        rw [← mul_assoc, one_div_mul_cancel hd1, one_mul]
      have h2 : 1 / (1 - ζ⁻¹ * z) * ((1 - ζ * z) * (1 - ζ⁻¹ * z)) = 1 - ζ * z := by
        rw [mul_comm (1 - ζ * z), ← mul_assoc, one_div_mul_cancel hd2, one_mul]
      rw [sub_mul, add_mul, h1, h2, one_mul]
      linear_combination z ^ 2 * hinv
    have hmul : (1 - z ^ 2) * ((1 + z ^ (2 ^ n)) / ((1 - ζ * z) * (1 - ζ⁻¹ * z))) =
        (1 + z ^ (2 ^ n)) * (1 / (1 - ζ * z) + 1 / (1 - ζ⁻¹ * z) - 1) := by
      rw [← hpf]; ring
    rw [hmul]
    have hs1 : (1 + z ^ (2 ^ n)) / (1 - ζ * z) = ∑ r ∈ Finset.range (2 ^ n), (ζ * z) ^ r := by
      have hg := mul_geom_sum (ζ * z) (2 ^ n)
      have hpow : (ζ * z) ^ (2 ^ n) = -(z ^ (2 ^ n)) := by
        rw [mul_pow, root_pow_2m n k hn, neg_one_mul]
      rw [hpow] at hg
      have hnum : (1 - ζ * z) * ∑ r ∈ Finset.range (2 ^ n), (ζ * z) ^ r = 1 + z ^ (2 ^ n) := by
        linear_combination -hg
      exact (div_eq_iff hd1).2 (by linear_combination -hnum)
    have hs2 : (1 + z ^ (2 ^ n)) / (1 - ζ⁻¹ * z) = ∑ r ∈ Finset.range (2 ^ n), (ζ⁻¹ * z) ^ r := by
      have hg := mul_geom_sum (ζ⁻¹ * z) (2 ^ n)
      have hpow : (ζ⁻¹ * z) ^ (2 ^ n) = -(z ^ (2 ^ n)) := by
        rw [mul_pow, inv_pow, root_pow_2m n k hn, inv_neg, inv_one, neg_one_mul]
      rw [hpow] at hg
      have hnum : (1 - ζ⁻¹ * z) * ∑ r ∈ Finset.range (2 ^ n), (ζ⁻¹ * z) ^ r = 1 + z ^ (2 ^ n) := by
        linear_combination -hg
      exact (div_eq_iff hd2).2 (by linear_combination -hnum)
    have hsplit : (1 + z ^ (2 ^ n)) * (1 / (1 - ζ * z) + 1 / (1 - ζ⁻¹ * z) - 1) =
        (1 + z ^ (2 ^ n)) / (1 - ζ * z) + (1 + z ^ (2 ^ n)) / (1 - ζ⁻¹ * z) - (1 + z ^ (2 ^ n)) := by
      ring
    rw [hsplit, hs1, hs2, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [mul_pow, mul_pow]; ring
  have hsum : (1 - z ^ 2) * ∑ k ∈ Finset.range m,
      (1 + z ^ (2 ^ n)) / ((1 - q ^ (2 * k + 1) * z) * (1 - (q ^ (2 * k + 1))⁻¹ * z)) =
      (m : ℂ) * (1 - z ^ (2 ^ n)) := by
    rw [Finset.mul_sum, Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, Finset.sum_comm]
    have houter : ∑ r ∈ Finset.range (2 ^ n), ∑ k ∈ Finset.range m,
        ((q ^ (2 * k + 1)) ^ r + ((q ^ (2 * k + 1))⁻¹) ^ r) * z ^ r = 2 * (m : ℂ) := by
      have hpos : 0 < 2 ^ n := by positivity
      rw [Finset.sum_eq_single 0]
      · simp [Finset.sum_const, nsmul_eq_mul]; ring
      · intro r hr hr0
        rw [← Finset.sum_mul, sum_roots_pow n r hn (Nat.pos_of_ne_zero hr0) (Finset.mem_range.1 hr), zero_mul]
      · intro h; exact absurd (Finset.mem_range.2 hpos) h
    rw [houter]; ring
  have hm_ne : (m : ℂ) ≠ 0 := by exact_mod_cast (show 0 < m by positivity).ne'
  have h1z2 : 1 - z ^ 2 ≠ 0 := sub_ne_zero.2 hz2.symm
  apply mul_left_cancel₀ h1z2
  rw [hgeom_rhs]
  have hL : (1 - z ^ 2) * ((1 / (m : ℂ)) * ∑ k ∈ Finset.range m,
      (1 + z ^ (2 ^ n)) / ((1 - q ^ (2 * k + 1) * z) * (1 - (q ^ (2 * k + 1))⁻¹ * z))) =
      (1 / (m : ℂ)) * ((1 - z ^ 2) * ∑ k ∈ Finset.range m,
      (1 + z ^ (2 ^ n)) / ((1 - q ^ (2 * k + 1) * z) * (1 - (q ^ (2 * k + 1))⁻¹ * z))) := by ring
  have hm_cast : (2 : ℂ) ^ (n - 1) = (m : ℂ) := by simp [m]
  rw [hm_cast, hL, hsum]
  field_simp [hm_ne]

theorem OMA.solution : type_of% @OMA.S_arxiv_2008_13149.main := by
  intro n hn z hz
  constructor
  · by_cases hz2 : z ^ 2 ≠ 1
    · exact main_of_sq_ne_one n hn z hz hz2
    · push_neg at hz2
      let F : ℂ → ℂ := fun w =>
        (1 / (2 ^ (n - 1) : ℂ)) * ∑ k ∈ Finset.range (2 ^ (n - 1)),
          (1 + w ^ (2 ^ n)) /
            ((1 - Complex.exp (Real.pi * Complex.I / 2 ^ n) ^ (2 * k + 1) * w) *
              (1 - (Complex.exp (Real.pi * Complex.I / 2 ^ n) ^ (2 * k + 1))⁻¹ * w))
      let G : ℂ → ℂ := fun w => ∑ j ∈ Finset.range (2 ^ (n - 1)), w ^ (2 * j)
      have hsum_cont : ∀ (s : Finset ℕ) (f : ℕ → ℂ → ℂ),
          (∀ k ∈ s, ContinuousAt (f k) z) → ContinuousAt (fun w => ∑ k ∈ s, f k w) z := by
        classical
        intro s f hf
        induction s using Finset.induction_on with
        | empty => simpa using continuousAt_const
        | insert a s ha ih =>
          have h1 : (fun w => ∑ k ∈ insert a s, f k w) = fun w => f a w + ∑ k ∈ s, f k w := by
            funext w; exact Finset.sum_insert ha
          rw [h1]
          exact (hf a (Finset.mem_insert_self a s)).add (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))
      have hF : ContinuousAt F z := by
        refine ContinuousAt.mul continuousAt_const ?_
        refine hsum_cont _ _ fun k _ => ?_
        obtain ⟨hd1, hd2⟩ := denom_ne_zero n k hn z hz
        refine ContinuousAt.div (continuousAt_const.add (continuousAt_id.pow _))
          ((continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).mul
           (continuousAt_const.sub (continuousAt_const.mul continuousAt_id))) (mul_ne_zero hd1 hd2)
      have hG : ContinuousAt G z :=
        hsum_cont _ _ fun j _ => continuousAt_id.pow _
      let seq : ℕ → ℂ := fun t => z + (1 / ((t : ℂ) + 10))
      have hseq_tend : Filter.Tendsto seq Filter.atTop (nhds z) := by
        have h1 : Filter.Tendsto (fun t : ℕ => ((t : ℂ) + 10)⁻¹) Filter.atTop (nhds 0) := by
          have hr : Filter.Tendsto (fun t : ℕ => ((t : ℝ) + 10)⁻¹) Filter.atTop (nhds 0) :=
            tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          have := (Complex.continuous_ofReal.tendsto 0).comp hr
          simpa [Function.comp_def] using this
        have h2 := tendsto_const_nhds (x := z) |>.add h1
        simpa [seq, one_div] using h2
      have hseq_eq : ∀ᶠ t in Filter.atTop, F (seq t) = G (seq t) := by
        have hne_neg1 : ∀ᶠ w in nhds z, w ^ (2 ^ n) ≠ -1 :=
          (continuousAt_id.pow (2 ^ n)).eventually_ne hz
        have hne_sq : ∀ᶠ t : ℕ in Filter.atTop, (seq t) ^ 2 ≠ 1 := by
          filter_upwards [Filter.eventually_ge_atTop 1] with t ht
          intro h
          have h1 : (seq t - z) * (seq t + z) = 0 := by linear_combination h - hz2
          have hdiff : seq t - z = 1 / ((t : ℂ) + 10) := by simp [seq]
          have hne0 : (1 / ((t : ℂ) + 10)) ≠ 0 := by
            have : ((t : ℂ) + 10) ≠ 0 := by
              intro hc
              have := congrArg Complex.re hc
              simp at this
              linarith
            exact one_div_ne_zero this
          have hsum0 : seq t + z = 0 := (mul_eq_zero.1 (by rwa [hdiff] at h1)).resolve_left hne0
          have hz_val : z = -1 / (2 * ((t : ℂ) + 10)) := by
            have : 2 * z + 1 / ((t : ℂ) + 10) = 0 := by linear_combination hsum0
            have h10 : ((t : ℂ) + 10) ≠ 0 := by
              intro hc; have := congrArg Complex.re hc; simp at this; linarith
            field_simp [h10] at this ⊢; linear_combination this
          have hnorm : ‖z‖ = 1 := by
            have : ‖z ^ 2‖ = 1 := by rw [hz2]; simp
            rw [norm_pow] at this
            nlinarith [norm_nonneg z]
          have hnorm2 : ‖z‖ ≤ 1 / 20 := by
            rw [hz_val, norm_div, norm_neg, norm_one, norm_mul, Complex.norm_ofNat]
            have hre : (10 : ℝ) ≤ ‖(t : ℂ) + 10‖ := by
              have h1 : (10 : ℝ) ≤ ((t : ℂ) + 10).re := by simp
              exact h1.trans (Complex.re_le_norm _)
            have hden : (20 : ℝ) ≤ 2 * ‖(t : ℂ) + 10‖ := by linarith
            exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden
          linarith
        filter_upwards [hseq_tend.eventually hne_neg1, hne_sq] with t ht1 ht2
        exact main_of_sq_ne_one n hn (seq t) ht1 ht2
      exact tendsto_nhds_unique ((hF.tendsto.comp hseq_tend).congr' hseq_eq) (hG.tendsto.comp hseq_tend)
  · intro hz2
    have h2m : 2 * 2 ^ (n - 1) = 2 ^ n := by
      have : n = (n - 1) + 1 := by omega
      conv_rhs => rw [this, pow_succ]
      ring
    have h1 : ∀ j, z ^ (2 * j) = (z ^ 2) ^ j := fun j => pow_mul z 2 j
    simp_rw [h1]
    have hg := mul_geom_sum (z ^ 2) (2 ^ (n - 1))
    rw [← pow_mul, h2m] at hg
    have hden : 1 - z ^ 2 ≠ 0 := sub_ne_zero.2 hz2.symm
    exact (div_eq_iff hden).2 (by linear_combination hg)
