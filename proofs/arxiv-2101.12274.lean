import OMAStatements.S_arxiv_2101_12274

open OMA.S_arxiv_2101_12274
open scoped BigOperators

private theorem half_le_sin_ratio (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ Real.pi / 2) :
    u / Real.pi ≤ Real.sin u := by
  have hsmall (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) : x / 2 ≤ Real.sin x := by
    have hb := Real.sin_bound (x := x) (by rwa [abs_of_nonneg hx])
    rw [abs_of_nonneg hx] at hb
    have h3 : x ^ 3 ≤ x := by simpa using pow_le_pow_of_le_one hx hx' (show 1 ≤ 3 by decide)
    have h5 : x ^ 5 ≤ x := by simpa using pow_le_pow_of_le_one hx hx' (show 1 ≤ 5 by decide)
    linarith [(abs_le.mp hb).1]
  by_cases h : u ≤ 1
  · exact (div_le_div_of_nonneg_left hu (by norm_num) (by linarith [Real.one_le_pi_div_two])).trans (hsmall u hu h)
  · have hmono : Real.sin 1 ≤ Real.sin u :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hu' (le_of_not_ge h)
    calc
      u / Real.pi ≤ 1 / 2 := by
        apply (div_le_iff₀ Real.pi_pos).2
        linarith
      _ ≤ Real.sin 1 := hsmall 1 zero_le_one le_rfl
      _ ≤ Real.sin u := hmono

private theorem sin_strip_bound {ε u : ℝ} (hε : 0 < ε) (hεπ : ε < Real.pi)
    (hu : 0 ≤ u) (hu' : u ≤ Real.pi - ε / 2) :
    u * Real.sin (ε / 2) / Real.pi ≤ Real.sin u := by
  by_cases h : u ≤ Real.pi / 2
  · refine le_trans ?_ (half_le_sin_ratio u hu h)
    gcongr
    have hs := Real.sin_le_one (ε / 2)
    nlinarith
  · have hmono : Real.sin (ε / 2) ≤ Real.sin (Real.pi - u) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
        (by linarith) (by linarith)
    rw [Real.sin_pi_sub] at hmono
    have hs : 0 ≤ Real.sin (ε / 2) :=
      Real.sin_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
    apply le_trans _ hmono
    exact (div_le_iff₀ Real.pi_pos).2 (by nlinarith)

private theorem strip_exp_bound (C ε : ℝ) (hε : 0 < ε) (hεπ : ε < Real.pi)
    (z w : ℂ) (hz : z ∈ region C ε) (hw : w ∈ region C ε) :
    |(z - w).im| ≤ Real.pi * Real.exp C / Real.sin (ε / 2) * ‖Complex.exp w - Complex.exp z‖ := by
  obtain ⟨hzr, hzi, hzit⟩ := hz
  obtain ⟨hwr, hwi, hwit⟩ := hw
  let u := |z.im - w.im| / 2
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hu' : u ≤ Real.pi - ε / 2 := by
    dsimp [u]
    have habs : |z.im - w.im| ≤ 2 * Real.pi - ε := by
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  have hsin : 0 ≤ Real.sin u :=
    Real.sin_nonneg_of_mem_Icc ⟨hu, by linarith⟩
  have hcross :
      ((Complex.exp w) * (starRingEnd ℂ) (Complex.exp z)).re =
        Real.exp w.re * Real.exp z.re * Real.cos (w.im - z.im) := by
    rw [← Complex.exp_conj, ← Complex.exp_add, Complex.exp_re]
    simp [Real.exp_add, sub_eq_add_neg]
  have hcos : Real.cos (w.im - z.im) = Real.cos (2 * u) := by
    rw [show 2 * u = |w.im - z.im| by simp [u, abs_sub_comm, two_mul, add_halves], Real.cos_abs]
  have hsq : ‖Complex.exp w - Complex.exp z‖ ^ 2 =
      (Real.exp w.re - Real.exp z.re) ^ 2 +
        4 * (Real.exp w.re * Real.exp z.re) * Real.sin u ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_sub, hcross, hcos]
    simp only [Complex.normSq_eq_norm_sq, Complex.norm_exp, Real.sin_sq_eq_half_sub]
    ring
  have hprod : Real.exp (-C) ^ 2 ≤ Real.exp w.re * Real.exp z.re := by
    rw [pow_two]
    exact mul_le_mul (Real.exp_le_exp.mpr (abs_le.mp hwr).1)
      (Real.exp_le_exp.mpr (abs_le.mp hzr).1) (Real.exp_pos _).le (Real.exp_pos _).le
  have hnorm : 2 * Real.exp (-C) * Real.sin u ≤ ‖Complex.exp w - Complex.exp z‖ := by
    apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
    rw [hsq]
    nlinarith [mul_le_mul_of_nonneg_right hprod (sq_nonneg (Real.sin u)),
      sq_nonneg (Real.exp w.re - Real.exp z.re)]
  have he : Real.exp C * Real.exp (-C) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hspos : 0 < Real.sin (ε / 2) :=
    Real.sin_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  calc
    |(z - w).im| = 2 * u := by simp [u, Complex.sub_im, two_mul, add_halves]
    _ = (Real.pi * Real.exp C / Real.sin (ε / 2)) *
          (2 * Real.exp (-C) * (u * Real.sin (ε / 2) / Real.pi)) := by
      symm
      calc
        _ = (Real.exp C * Real.exp (-C)) * (2 * u) := by
          field_simp [Real.pi_ne_zero, hspos.ne']
        _ = _ := by rw [he, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left (sin_strip_bound hε hεπ hu hu') (by positivity)).trans hnorm)
      (by positivity)

private theorem exp_quadratic_error (z : ℂ) :
    ‖1 + z - Complex.exp z‖ ≤ (1 / 2 : ℝ) * ‖z‖ ^ 2 * Real.exp ‖z‖ := by
  rw [norm_sub_rev, ← CauSeq.lim_const (abv := norm) (1 + z), Complex.exp, sub_eq_add_neg,
    ← CauSeq.lim_neg, CauSeq.lim_add, ← Complex.lim_norm]
  apply CauSeq.lim_le
  refine CauSeq.le_of_exists ⟨2, fun j hj => ?_⟩
  change ‖(∑ m ∈ Finset.range j, z ^ m / (m.factorial : ℂ)) + -(1 + z)‖ ≤ _
  have hsum : (∑ m ∈ Finset.range 2, z ^ m / (m.factorial : ℂ)) = 1 + z := by
    norm_num [Finset.sum_range_succ]
  rw [← sub_eq_add_neg, ← hsum, ← Finset.sum_Ico_eq_sub _ hj]
  calc
    _ ≤ ∑ m ∈ Finset.Ico 2 j, ‖z ^ m / (m.factorial : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ m ∈ Finset.Ico 2 j,
        ((1 / 2 : ℝ) * ‖z‖ ^ 2) * (‖z‖ ^ (m - 2) / ((m - 2).factorial : ℝ)) := by
      apply Finset.sum_le_sum
      intro m hm
      have h2 := (Finset.mem_Ico.mp hm).1
      have hfac (n : ℕ) : (2 : ℝ) * (n.factorial : ℝ) ≤ ((n + 2).factorial : ℝ) := by
        exact_mod_cast (show 2 * n.factorial ≤ (n + 2).factorial by
          rw [Nat.factorial_succ, Nat.factorial_succ, ← mul_assoc]
          exact Nat.mul_le_mul_right _ (by nlinarith))
      have hden : (2 : ℝ) * ((m - 2).factorial : ℝ) ≤ (m.factorial : ℝ) := by
        simpa [Nat.sub_add_cancel h2] using hfac (m - 2)
      rw [Complex.norm_div, Complex.norm_pow, Complex.norm_natCast]
      rw [show ‖z‖ ^ m = ‖z‖ ^ 2 * ‖z‖ ^ (m - 2) by
        rw [← pow_add, Nat.add_sub_cancel' h2]]
      -- Separate the first two powers and compare the factorials.
      calc
        _ ≤ (‖z‖ ^ 2 * ‖z‖ ^ (m - 2)) / (2 * ((m - 2).factorial : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden
        _ = _ := by ring
    _ = ((1 / 2 : ℝ) * ‖z‖ ^ 2) *
        ∑ m ∈ Finset.range (j - 2), ‖z‖ ^ m / (m.factorial : ℝ) := by
      rw [← Finset.mul_sum, Finset.sum_Ico_eq_sum_range]
      simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg (norm_nonneg _) _) (by positivity)

private theorem prod_exp_error {ι : Type*} (l : ι → ℂ) (s : Finset ι) :
    ‖(∏ i ∈ s, (1 + l i)) - Complex.exp (∑ i ∈ s, l i)‖ ≤
      (1 / 2 : ℝ) * (∑ i ∈ s, ‖l i‖ ^ 2) * Real.exp (∑ i ∈ s, ‖l i‖) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Complex.exp_add,
      Finset.sum_insert ha, Finset.sum_insert ha, Real.exp_add]
    let p := ∏ i ∈ s, (1 + l i)
    let q := Complex.exp (∑ i ∈ s, l i)
    have hadd : ‖1 + l a‖ ≤ Real.exp ‖l a‖ := by
      exact (norm_add_le _ _).trans (by simpa [add_comm] using Real.add_one_le_exp ‖l a‖)
    have hexp : ‖q‖ ≤ Real.exp (∑ i ∈ s, ‖l i‖) :=
      (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr (norm_sum_le _ _))
    change ‖(1 + l a) * p - Complex.exp (l a) * q‖ ≤ _
    rw [show (1 + l a) * p - Complex.exp (l a) * q =
      (1 + l a) * (p - q) + (1 + l a - Complex.exp (l a)) * q by ring]
    calc
      _ ≤ ‖1 + l a‖ * ‖p - q‖ + ‖1 + l a - Complex.exp (l a)‖ * ‖q‖ := by
        simpa only [Complex.norm_mul] using norm_add_le ((1 + l a) * (p - q))
          ((1 + l a - Complex.exp (l a)) * q)
      _ ≤ Real.exp ‖l a‖ * ((1 / 2 : ℝ) * (∑ i ∈ s, ‖l i‖ ^ 2) *
          Real.exp (∑ i ∈ s, ‖l i‖)) +
          ((1 / 2 : ℝ) * ‖l a‖ ^ 2 * Real.exp ‖l a‖) *
            Real.exp (∑ i ∈ s, ‖l i‖) := by
        exact add_le_add (mul_le_mul hadd ih (norm_nonneg _) (Real.exp_pos _).le)
          (mul_le_mul (exp_quadratic_error _) hexp (norm_nonneg _) (by positivity))
      _ = _ := by ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2101_12274.main :=
  ⟨fun C ε _ hε hεπ z hz w hw => strip_exp_bound C ε hε hεπ z w hz hw,
    fun _ l => prod_exp_error l Finset.univ⟩
