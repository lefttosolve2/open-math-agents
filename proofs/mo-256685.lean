import OMAStatements.S_mo_256685

namespace MO256685

open Complex Filter Topology


open Complex Filter Topology

/-- Triangular numbers `tri j = j (j - 1) / 2`. -/
def tri : ℕ → ℕ
  | 0 => 0
  | j + 1 => tri j + j

lemma tri_zero : tri 0 = 0 := rfl

lemma tri_succ (j : ℕ) : tri (j + 1) = tri j + j := rfl

lemma two_mul_tri (j : ℕ) : (2 * tri j : ℤ) = j * (j - 1) := by
  induction j with
  | zero => simp [tri]
  | succ j ih => simp only [tri]; push_cast at ih ⊢; linear_combination ih

/-- Gaussian binomial coefficients via the `q`-Pascal recursion. -/
noncomputable def gb (Q : ℂ) : ℕ → ℕ → ℂ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | M + 1, j + 1 => gb Q M (j + 1) + Q ^ (M - j) * gb Q M j

lemma gb_zero_right (Q : ℂ) (M : ℕ) : gb Q M 0 = 1 := by
  cases M <;> simp [gb]

lemma gb_eq_zero_of_lt (Q : ℂ) : ∀ M j : ℕ, M < j → gb Q M j = 0 := by
  intro M
  induction M with
  | zero => intro j hj; obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0); simp [gb]
  | succ M ih =>
    intro j hj
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    simp only [gb]
    rw [ih (k + 1) (by omega), ih k (by omega)]; ring

/-- Finite `q`-truncated products `A Q k = ∏_{m < k} (1 - Q^(m+1))`. -/
noncomputable def A (Q : ℂ) (k : ℕ) : ℂ := ∏ m ∈ Finset.range k, (1 - Q ^ (m + 1))

lemma A_zero (Q : ℂ) : A Q 0 = 1 := by simp [A]

lemma A_succ (Q : ℂ) (k : ℕ) : A Q (k + 1) = A Q k * (1 - Q ^ (k + 1)) := by
  simp [A, Finset.prod_range_succ]

/-- Closed form for the Gaussian binomials (multiplicative form, no division). -/
lemma gb_mul_A (Q : ℂ) : ∀ M j d : ℕ, j + d = M → gb Q M j * (A Q j * A Q d) = A Q M := by
  intro M
  induction M with
  | zero => intro j d h; obtain ⟨rfl, rfl⟩ : j = 0 ∧ d = 0 := by omega
            simp [gb, A_zero]
  | succ M ih =>
    intro j d h
    cases j with
    | zero => simp only [gb_zero_right, A_zero, one_mul]; congr 1; omega
    | succ j =>
      cases d with
      | zero =>
        have hj : j = M := by omega
        subst hj
        simp only [gb, Nat.sub_self, pow_zero, one_mul, gb_eq_zero_of_lt Q j (j+1) (by omega), zero_add,
          A_zero, mul_one]
        have := ih j 0 (by omega)
        rw [A_zero, mul_one] at this
        rw [A_succ]
        linear_combination (1 - Q ^ (j + 1)) * this
      | succ d =>
        have hd : M - j = d + 1 := by omega
        simp only [gb, hd]
        have h1 := ih (j + 1) d (by omega)
        have h2 := ih j (d + 1) (by omega)
        rw [A_succ Q j, A_succ Q d, A_succ Q M] at *
        have hQ : Q ^ (M + 1) = Q ^ (j + 1) * Q ^ (d + 1) := by rw [← pow_add]; congr 1; omega
        rw [hQ]
        linear_combination (1 - Q ^ (d + 1)) * h1 + Q ^ (d + 1) * (1 - Q ^ (j + 1)) * h2

/-- The Cauchy `q`-binomial theorem. -/
lemma cauchy_binomial (Q : ℂ) : ∀ (M : ℕ) (w : ℂ),
    ∏ k ∈ Finset.range M, (1 + w * Q ^ k) =
      ∑ j ∈ Finset.range (M + 1), Q ^ tri j * gb Q M j * w ^ j := by
  intro M
  induction M with
  | zero => intro w; simp [gb, tri]
  | succ M ih =>
    intro w
    rw [Finset.prod_range_succ, ih, Finset.sum_range_succ' (fun j => Q ^ tri j * gb Q (M + 1) j * w ^ j)]
    simp only [gb, tri_zero, tri_succ, pow_zero, mul_one]
    have key : ∀ j ∈ Finset.range (M + 1),
        Q ^ (tri j + j) * (gb Q M (j + 1) + Q ^ (M - j) * gb Q M j) * w ^ (j + 1) =
          Q ^ tri (j + 1) * gb Q M (j + 1) * w ^ (j + 1) +
            (Q ^ tri j * gb Q M j * w ^ j) * (w * Q ^ M) := by
      intro j hj
      have hjM : j ≤ M := by simpa [Nat.lt_succ_iff] using hj
      have : Q ^ M = Q ^ j * Q ^ (M - j) := by rw [← pow_add]; congr 1; omega
      rw [this]; simp only [tri_succ]; ring
    rw [Finset.sum_congr rfl key, Finset.sum_add_distrib, ← Finset.sum_mul]
    have h2 : ∑ j ∈ Finset.range (M + 1), Q ^ tri (j + 1) * gb Q M (j + 1) * w ^ (j + 1) + 1 =
        ∑ j ∈ Finset.range (M + 1), Q ^ tri j * gb Q M j * w ^ j := by
      have := Finset.sum_range_succ' (fun j => Q ^ tri j * gb Q M j * w ^ j) (M + 1)
      simp only [tri_zero, gb_zero_right, pow_zero, mul_one] at this
      rw [← this, Finset.sum_range_succ, gb_eq_zero_of_lt Q M (M + 1) (by omega)]; ring
    linear_combination -h2


/-- The finite Jacobi product `∏_{k<N} (1 + z q^(2k+1)) (1 + z⁻¹ q^(2k+1))`. -/
noncomputable def Pfin (q z : ℂ) (N : ℕ) : ℂ :=
  ∏ k ∈ Finset.range N, ((1 + z * q ^ (2 * k + 1)) * (1 + z⁻¹ * q ^ (2 * k + 1)))

lemma Pfin_succ (q z : ℂ) (N : ℕ) :
    Pfin q z (N + 1) = Pfin q z N * ((1 + z * q ^ (2 * N + 1)) * (1 + z⁻¹ * q ^ (2 * N + 1))) := by
  simp [Pfin, Finset.prod_range_succ]

/-- Auxiliary product `∏_{k<2N} (1 + z q^(1 - 2N + 2k))`. -/
noncomputable def prodW (q z : ℂ) (N : ℕ) : ℂ :=
  ∏ k ∈ Finset.range (2 * N), (1 + z * q ^ ((1 : ℤ) - 2 * (N : ℤ) + 2 * (k : ℤ)))

lemma prodW_eq {q z : ℂ} (hq : q ≠ 0) (hz : z ≠ 0) (N : ℕ) :
    prodW q z N = z ^ N * q ^ (-(N : ℤ) ^ 2) * Pfin q z N := by
  induction N with
  | zero => simp [prodW, Pfin]
  | succ N ih =>
    rw [prodW, show 2 * (N + 1) = 2 * N + 1 + 1 by ring, Finset.prod_range_succ,
      Finset.prod_range_succ']
    have hshift : ∀ k ∈ Finset.range (2 * N),
        (1 + z * q ^ ((1 : ℤ) - 2 * ((N + 1 : ℕ) : ℤ) + 2 * ((k + 1 : ℕ) : ℤ))) =
          (1 + z * q ^ ((1 : ℤ) - 2 * (N : ℤ) + 2 * (k : ℤ))) := by
      intro k _
      congr 3; push_cast; ring
    rw [Finset.prod_congr rfl hshift]
    have hP : ∏ k ∈ Finset.range (2 * N), (1 + z * q ^ ((1 : ℤ) - 2 * (N : ℤ) + 2 * (k : ℤ))) =
        prodW q z N := rfl
    rw [hP, ih, show (1 : ℤ) - 2 * ((N + 1 : ℕ) : ℤ) + 2 * ((0 : ℕ) : ℤ) = -(2 * N + 1) by push_cast; ring,
      show (1 : ℤ) - 2 * ((N + 1 : ℕ) : ℤ) + 2 * ((2 * N + 1 : ℕ) : ℤ) = ((2 * N + 1 : ℕ) : ℤ) by
        push_cast; ring, zpow_natCast, Pfin_succ]
    have hq1 : q ^ (-((N + 1 : ℕ) : ℤ) ^ 2) = q ^ (-(N : ℤ) ^ 2) * q ^ (-(2 * (N : ℤ) + 1)) := by
      rw [← zpow_add₀ hq]; congr 1; push_cast; ring
    have hq2 : q ^ (-(2 * (N : ℤ) + 1)) * q ^ (2 * N + 1) = 1 := by
      rw [← zpow_natCast, ← zpow_add₀ hq]; push_cast; simp
    have hz' : z * z⁻¹ = 1 := mul_inv_cancel₀ hz
    rw [hq1, pow_succ z N]
    generalize q ^ (-(N : ℤ) ^ 2) = a at *
    generalize q ^ (-(2 * (N : ℤ) + 1)) = b at *
    generalize q ^ (2 * N + 1) = c at *
    generalize Pfin q z N = P at *
    linear_combination (-(z ^ N * a * P * (1 + z * c))) * hz' +
      (-(z ^ N * a * P * (1 + z * c) * z * z⁻¹)) * hq2

lemma prodW_eq_cauchy {q z : ℂ} (hq : q ≠ 0) (N : ℕ) :
    prodW q z N = ∑ j ∈ Finset.range (2 * N + 1),
      (q ^ 2) ^ tri j * gb (q ^ 2) (2 * N) j * (z * q ^ ((1 : ℤ) - 2 * (N : ℤ))) ^ j := by
  rw [← cauchy_binomial, prodW]
  refine Finset.prod_congr rfl fun k _ => ?_
  have : (q ^ 2) ^ k = q ^ ((2 * k : ℕ) : ℤ) := by rw [zpow_natCast, pow_mul]
  rw [this, mul_assoc, ← zpow_add₀ hq,
    show (1 : ℤ) - 2 * (N : ℤ) + ((2 * k : ℕ) : ℤ) = 1 - 2 * (N : ℤ) + 2 * (k : ℤ) by push_cast; ring]

lemma cauchy_term_eq {q z : ℂ} (hq : q ≠ 0) (hz : z ≠ 0) (N a : ℕ) (G : ℂ) :
    (q ^ 2) ^ tri a * G * (z * q ^ ((1 : ℤ) - 2 * (N : ℤ))) ^ a =
      z ^ N * q ^ (-(N : ℤ) ^ 2) * (G * q ^ (((a : ℤ) - N) ^ 2) * z ^ ((a : ℤ) - N)) := by
  have hz' : z ^ a = z ^ N * z ^ ((a : ℤ) - N) := by
    rw [← zpow_natCast z a, ← zpow_natCast z N, ← zpow_add₀ hz]; congr 1; ring
  have hq' : q ^ ((2 * tri a : ℕ) : ℤ) * q ^ (((1 : ℤ) - 2 * (N : ℤ)) * (a : ℤ)) =
      q ^ (-(N : ℤ) ^ 2) * q ^ (((a : ℤ) - N) ^ 2) := by
    rw [← zpow_add₀ hq, ← zpow_add₀ hq]; congr 1
    have := two_mul_tri a
    push_cast at this ⊢; linear_combination this
  rw [mul_pow, ← zpow_natCast (q ^ ((1 : ℤ) - 2 * (N : ℤ))) a, ← zpow_mul, ← pow_mul,
    ← zpow_natCast q (2 * tri a), hz']
  generalize q ^ ((2 * tri a : ℕ) : ℤ) = A1 at *
  generalize q ^ (((1 : ℤ) - 2 * (N : ℤ)) * (a : ℤ)) = A2 at *
  generalize q ^ (-(N : ℤ) ^ 2) = A3 at *
  generalize q ^ (((a : ℤ) - N) ^ 2) = A4 at *
  generalize z ^ ((a : ℤ) - N) = Z1 at *
  linear_combination (G * z ^ N * Z1) * hq'

/-- The symmetric finite Jacobi identity. -/
lemma Pfin_eq_sum {q z : ℂ} (hq : q ≠ 0) (hz : z ≠ 0) (N : ℕ) :
    Pfin q z N = ∑ n ∈ Finset.Icc (-(N : ℤ)) N,
      gb (q ^ 2) (2 * N) (N + n).toNat * q ^ (n ^ 2) * z ^ n := by
  have h0 : z ^ N * q ^ (-(N : ℤ) ^ 2) ≠ 0 := mul_ne_zero (pow_ne_zero _ hz) (zpow_ne_zero _ hq)
  refine mul_left_cancel₀ h0 ?_
  rw [← prodW_eq hq hz, prodW_eq_cauchy hq, Finset.mul_sum]
  refine Finset.sum_nbij' (fun a : ℕ => (a : ℤ) - N) (fun n : ℤ => (N + n).toNat) ?_ ?_ ?_ ?_ ?_
  · intro a ha; simp only [Finset.mem_range] at ha; simp only [Finset.mem_Icc]; omega
  · intro n hn; simp only [Finset.mem_Icc] at hn; simp only [Finset.mem_range]; omega
  · intro a _; simp
  · intro n hn; simp only [Finset.mem_Icc] at hn; omega
  · intro a _
    rw [cauchy_term_eq hq hz]
    congr 3
    rw [show (N : ℤ) + ((a : ℤ) - N) = a by ring, Int.toNat_natCast]


/-! Analytic facts about the truncated products `A Q k` -/

lemma summable_norm_pow_succ {Q : ℂ} (hQ : ‖Q‖ < 1) : Summable (fun m : ℕ => ‖Q‖ ^ (m + 1)) :=
  ((summable_geometric_of_lt_one (norm_nonneg _) hQ).mul_left ‖Q‖).congr (fun m => by ring)

lemma one_sub_pow_ne_zero {Q : ℂ} (hQ : ‖Q‖ < 1) (m : ℕ) : (1 - Q ^ (m + 1)) ≠ 0 := by
  intro h
  have : ‖Q ^ (m + 1)‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hQ (by omega)
  rw [sub_eq_zero] at h; rw [← h, norm_one] at this; exact lt_irrefl _ this

lemma A_ne_zero {Q : ℂ} (hQ : ‖Q‖ < 1) (k : ℕ) : A Q k ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun m _ => one_sub_pow_ne_zero hQ m

lemma multipliable_A {Q : ℂ} (hQ : ‖Q‖ < 1) : Multipliable (fun m : ℕ => 1 - Q ^ (m + 1)) := by
  have := multipliable_one_add_of_summable (f := fun m : ℕ => -(Q ^ (m + 1)))
    (by simpa using summable_norm_pow_succ hQ)
  simpa only [← sub_eq_add_neg] using this

lemma tendsto_A {Q : ℂ} (hQ : ‖Q‖ < 1) :
    Tendsto (A Q) atTop (𝓝 (∏' m : ℕ, (1 - Q ^ (m + 1)))) :=
  (multipliable_A hQ).tendsto_prod_tprod_nat

lemma tprod_A_ne_zero {Q : ℂ} (hQ : ‖Q‖ < 1) : ∏' m : ℕ, (1 - Q ^ (m + 1)) ≠ 0 := by
  have := tprod_one_add_ne_zero_of_summable (f := fun m : ℕ => -(Q ^ (m + 1)))
    (fun m => by rw [← sub_eq_add_neg]; exact one_sub_pow_ne_zero hQ m)
    (by simpa using summable_norm_pow_succ hQ)
  simpa only [← sub_eq_add_neg] using this

/-- `exp (-(x/(1-r))) ≤ 1 - x` for `0 ≤ x ≤ r < 1`. -/
lemma exp_neg_le_one_sub {x r : ℝ} (hx : 0 ≤ x) (hxr : x ≤ r) (hr : r < 1) :
    Real.exp (-(x / (1 - r))) ≤ 1 - x := by
  have h1r : 0 < 1 - r := by linarith
  have h1x : 0 < 1 - x := by linarith
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) h1x]
  calc (1 - x)⁻¹ ≤ 1 + x / (1 - r) := by
        rw [inv_eq_one_div, div_le_iff₀ h1x]
        have h2 : x ≤ x * (1 - x) / (1 - r) := by rw [le_div_iff₀ h1r]; nlinarith
        have h3 : (1 + x / (1 - r)) * (1 - x) = 1 - x + x * (1 - x) / (1 - r) := by ring
        linarith
    _ ≤ Real.exp (x / (1 - r)) := by linarith [Real.add_one_le_exp (x / (1 - r))]

/-- `Sg Q = ∑ ‖Q‖^(m+1)`. -/
noncomputable def Sg (Q : ℂ) : ℝ := ∑' m : ℕ, ‖Q‖ ^ (m + 1)

/-- A positive lower bound for `‖A Q k‖`. -/
noncomputable def Dlow (Q : ℂ) : ℝ := Real.exp (-(Sg Q / (1 - ‖Q‖)))

lemma Dlow_pos (Q : ℂ) : 0 < Dlow Q := Real.exp_pos _

lemma norm_A_le {Q : ℂ} (hQ : ‖Q‖ < 1) (k : ℕ) : ‖A Q k‖ ≤ Real.exp (Sg Q) := by
  rw [A, norm_prod]
  calc ∏ m ∈ Finset.range k, ‖1 - Q ^ (m + 1)‖
      ≤ ∏ m ∈ Finset.range k, Real.exp (‖Q‖ ^ (m + 1)) := by
        apply Finset.prod_le_prod (fun m _ => norm_nonneg _) (fun m _ => ?_)
        calc ‖1 - Q ^ (m + 1)‖ ≤ ‖(1 : ℂ)‖ + ‖Q ^ (m + 1)‖ := norm_sub_le _ _
          _ = ‖Q‖ ^ (m + 1) + 1 := by rw [norm_one, norm_pow]; ring
          _ ≤ Real.exp (‖Q‖ ^ (m + 1)) := Real.add_one_le_exp _
    _ = Real.exp (∑ m ∈ Finset.range k, ‖Q‖ ^ (m + 1)) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (Sg Q) := Real.exp_le_exp.mpr
        (Summable.sum_le_tsum _ (fun m _ => by positivity) (summable_norm_pow_succ hQ))

lemma Dlow_le_norm_A {Q : ℂ} (hQ : ‖Q‖ < 1) (k : ℕ) : Dlow Q ≤ ‖A Q k‖ := by
  rw [A, norm_prod]
  have h1r : 0 < 1 - ‖Q‖ := by linarith
  calc Dlow Q = Real.exp (-(Sg Q / (1 - ‖Q‖))) := rfl
    _ ≤ Real.exp (-((∑ m ∈ Finset.range k, ‖Q‖ ^ (m + 1)) / (1 - ‖Q‖))) := by
        apply Real.exp_le_exp.mpr
        apply neg_le_neg
        apply div_le_div_of_nonneg_right _ h1r.le
        exact Summable.sum_le_tsum _ (fun m _ => by positivity) (summable_norm_pow_succ hQ)
    _ = ∏ m ∈ Finset.range k, Real.exp (-(‖Q‖ ^ (m + 1) / (1 - ‖Q‖))) := by
        rw [← Real.exp_sum]; congr 1; rw [Finset.sum_neg_distrib, Finset.sum_div]
    _ ≤ ∏ m ∈ Finset.range k, ‖1 - Q ^ (m + 1)‖ := by
        apply Finset.prod_le_prod (fun m _ => (Real.exp_pos _).le) (fun m _ => ?_)
        calc Real.exp (-(‖Q‖ ^ (m + 1) / (1 - ‖Q‖))) ≤ 1 - ‖Q‖ ^ (m + 1) :=
              exp_neg_le_one_sub (by positivity)
                (pow_le_of_le_one (norm_nonneg _) hQ.le (by omega)) hQ
          _ = ‖(1 : ℂ)‖ - ‖Q ^ (m + 1)‖ := by rw [norm_one, norm_pow]
          _ ≤ ‖1 - Q ^ (m + 1)‖ := norm_sub_norm_le _ _

/-- Uniform bound for the Gaussian binomials. -/
noncomputable def Cb (Q : ℂ) : ℝ := Real.exp (Sg Q) / Dlow Q ^ 2

lemma Cb_nonneg (Q : ℂ) : 0 ≤ Cb Q := div_nonneg (Real.exp_pos _).le (pow_pos (Dlow_pos Q) 2).le

lemma norm_gb_le {Q : ℂ} (hQ : ‖Q‖ < 1) {M j : ℕ} (hj : j ≤ M) : ‖gb Q M j‖ ≤ Cb Q := by
  rw [Cb, le_div_iff₀ (pow_pos (Dlow_pos Q) 2)]
  calc ‖gb Q M j‖ * Dlow Q ^ 2 = ‖gb Q M j‖ * (Dlow Q * Dlow Q) := by ring
    _ ≤ ‖gb Q M j‖ * (‖A Q j‖ * ‖A Q (M - j)‖) := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        exact mul_le_mul (Dlow_le_norm_A hQ _) (Dlow_le_norm_A hQ _) (Dlow_pos Q).le (norm_nonneg _)
    _ = ‖A Q M‖ := by rw [← norm_mul, ← norm_mul, gb_mul_A Q M j (M - j) (by omega)]
    _ ≤ Real.exp (Sg Q) := norm_A_le hQ M

/-! Summability of the dominating series -/

lemma summable_bound {q z : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hz : z ≠ 0) :
    Summable (fun n : ℤ => ‖q‖ ^ (n ^ 2) * ‖z‖ ^ n) := by
  have hq' : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  have hz' : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hlog : Real.log ‖q‖ < 0 := Real.log_neg hq' hq
  have hTpos : 0 < -Real.log ‖q‖ / Real.pi := div_pos (by linarith) Real.pi_pos
  have h := summable_pow_mul_jacobiTheta₂_term_bound (|Real.log ‖z‖| / (2 * Real.pi)) hTpos 0
  simp only [pow_zero, one_mul] at h
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) h
  have e1 : ‖q‖ ^ (n ^ 2) = Real.exp (Real.log ‖q‖ * (n : ℝ) ^ 2) := by
    rw [← Real.rpow_intCast, Real.rpow_def_of_pos hq']; push_cast; ring_nf
  have e2 : ‖z‖ ^ n = Real.exp (Real.log ‖z‖ * (n : ℝ)) := by
    rw [← Real.rpow_intCast, Real.rpow_def_of_pos hz']
  rw [e1, e2, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have : -Real.pi * (-Real.log ‖q‖ / Real.pi * (n : ℝ) ^ 2 -
      2 * (|Real.log ‖z‖| / (2 * Real.pi)) * |(n : ℝ)|) =
      Real.log ‖q‖ * (n : ℝ) ^ 2 + |Real.log ‖z‖| * |(n : ℝ)| := by
    field_simp; ring
  rw [Int.cast_abs, this]
  have := le_abs_self (Real.log ‖z‖ * n)
  rw [abs_mul] at this
  linarith

/-! The limit `N → ∞` -/

/-- The summand of the finite identity, extended by zero. -/
noncomputable def fN (q z : ℂ) (N : ℕ) (n : ℤ) : ℂ :=
  if n ∈ Finset.Icc (-(N : ℤ)) N then gb (q ^ 2) (2 * N) (N + n).toNat * q ^ (n ^ 2) * z ^ n else 0

/-- `Ainf q = ∏ (1 - q^(2m+2))`. -/
noncomputable def Ainf (q : ℂ) : ℂ := ∏' m : ℕ, (1 - (q ^ 2) ^ (m + 1))

lemma norm_sq_lt_one {q : ℂ} (hq : ‖q‖ < 1) : ‖q ^ 2‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq two_ne_zero

lemma hasSum_fN {q z : ℂ} (hq : q ≠ 0) (hz : z ≠ 0) (N : ℕ) : HasSum (fN q z N) (Pfin q z N) := by
  have h : HasSum (fN q z N) (∑ n ∈ Finset.Icc (-(N : ℤ)) N, fN q z N n) :=
    hasSum_sum_of_ne_finset_zero (fun n hn => if_neg hn)
  rw [Pfin_eq_sum hq hz]
  convert h using 1
  exact Finset.sum_congr rfl (fun n hn => (if_pos hn).symm)

lemma fN_eq_of_le {q z : ℂ} (hq : ‖q‖ < 1) (N : ℕ) (n : ℤ) (hn : n.natAbs ≤ N) :
    fN q z N n = A (q ^ 2) (2 * N) / (A (q ^ 2) (N + n).toNat * A (q ^ 2) (N - n).toNat) *
      (q ^ (n ^ 2) * z ^ n) := by
  have hQ := norm_sq_lt_one hq
  have hmem : n ∈ Finset.Icc (-(N : ℤ)) N := by simp only [Finset.mem_Icc]; omega
  rw [fN, if_pos hmem, mul_assoc]
  congr 1
  rw [eq_div_iff (mul_ne_zero (A_ne_zero hQ _) (A_ne_zero hQ _))]
  exact gb_mul_A (q ^ 2) (2 * N) _ _ (by omega)

lemma tendsto_fN {q z : ℂ} (hq : ‖q‖ < 1) (n : ℤ) :
    Tendsto (fun N => fN q z N n) atTop
      (𝓝 (Ainf q / (Ainf q * Ainf q) * (q ^ (n ^ 2) * z ^ n))) := by
  have hQ := norm_sq_lt_one hq
  have hA : Tendsto (A (q ^ 2)) atTop (𝓝 (Ainf q)) := tendsto_A hQ
  have h1 : Tendsto (fun N : ℕ => 2 * N) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨b, fun N hN => by omega⟩
  have h2 : Tendsto (fun N : ℕ => (N + n).toNat) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨b + n.natAbs, fun N hN => by omega⟩
  have h3 : Tendsto (fun N : ℕ => (N - n).toNat) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨b + n.natAbs, fun N hN => by omega⟩
  have hAne : Ainf q ≠ 0 := tprod_A_ne_zero hQ
  have hlim : Tendsto (fun N => A (q ^ 2) (2 * N) /
      (A (q ^ 2) (N + n).toNat * A (q ^ 2) (N - n).toNat) * (q ^ (n ^ 2) * z ^ n)) atTop
      (𝓝 (Ainf q / (Ainf q * Ainf q) * (q ^ (n ^ 2) * z ^ n))) :=
    ((hA.comp h1).div ((hA.comp h2).mul (hA.comp h3)) (mul_ne_zero hAne hAne)).mul_const _
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop n.natAbs] with N hN
  exact (fN_eq_of_le hq N n hN).symm

lemma norm_fN_le {q z : ℂ} (hq : ‖q‖ < 1) (N : ℕ) (n : ℤ) :
    ‖fN q z N n‖ ≤ Cb (q ^ 2) * (‖q‖ ^ (n ^ 2) * ‖z‖ ^ n) := by
  have hQ := norm_sq_lt_one hq
  have h0 : 0 ≤ ‖q‖ ^ (n ^ 2) * ‖z‖ ^ n :=
    mul_nonneg (zpow_nonneg (norm_nonneg _) _) (zpow_nonneg (norm_nonneg _) _)
  unfold fN; split_ifs with hmem
  · rw [norm_mul, norm_mul, norm_zpow, norm_zpow, mul_assoc]
    apply mul_le_mul_of_nonneg_right _ h0
    apply norm_gb_le hQ
    simp only [Finset.mem_Icc] at hmem; omega
  · rw [norm_zero]; exact mul_nonneg (Cb_nonneg _) h0

/-! The Jacobi triple product -/

theorem jacobi_triple_product {q z : ℂ} (hq : ‖q‖ < 1) (hz : z ≠ 0) :
    HasSum (fun n : ℤ => q ^ (n ^ 2) * z ^ n)
      (∏' n : ℕ, ((1 - q ^ (2 * n + 2)) * (1 + z * q ^ (2 * n + 1)) * (1 + z⁻¹ * q ^ (2 * n + 1)))) := by
  rcases eq_or_ne q 0 with rfl | hq0
  · have h1 : ∀ n : ℕ, (0 : ℂ) ^ (2 * n + 2) = 0 := fun n => zero_pow (by omega)
    have h2 : ∀ n : ℕ, (0 : ℂ) ^ (2 * n + 1) = 0 := fun n => zero_pow (by omega)
    simp only [h1, h2, sub_zero, mul_zero, add_zero, mul_one, tprod_one]
    convert hasSum_ite_eq (0 : ℤ) (1 : ℂ) using 1
    funext n
    split_ifs with hn
    · subst hn; simp
    · rw [zero_zpow _ (pow_ne_zero 2 hn), zero_mul]
  · have hQ := norm_sq_lt_one hq
    have hqr : 0 ≤ ‖q‖ := norm_nonneg q
    have hsum_norm : Summable (fun n : ℤ => ‖q ^ (n ^ 2) * z ^ n‖) := by
      refine (summable_bound hq0 hq hz).congr fun n => ?_
      rw [norm_mul, norm_zpow, norm_zpow]
    have hsum : Summable (fun n : ℤ => q ^ (n ^ 2) * z ^ n) := hsum_norm.of_norm
    have hgeo : Summable (fun k : ℕ => ‖q‖ ^ (2 * k + 1)) := by
      have := (summable_geometric_of_lt_one (by positivity : (0 : ℝ) ≤ ‖q‖ ^ 2)
        (pow_lt_one₀ hqr hq two_ne_zero)).mul_left ‖q‖
      refine this.congr fun k => ?_
      rw [← pow_mul, pow_succ, mul_comm]
    have hm1 : Multipliable (fun k : ℕ => 1 + z * q ^ (2 * k + 1)) := by
      apply multipliable_one_add_of_summable
      refine (hgeo.mul_left ‖z‖).congr fun k => ?_
      rw [norm_mul, norm_pow]
    have hm2 : Multipliable (fun k : ℕ => 1 + z⁻¹ * q ^ (2 * k + 1)) := by
      apply multipliable_one_add_of_summable
      refine (hgeo.mul_left ‖z⁻¹‖).congr fun k => ?_
      rw [norm_mul, norm_pow]
    have hmL : Multipliable (fun k : ℕ => (1 + z * q ^ (2 * k + 1)) * (1 + z⁻¹ * q ^ (2 * k + 1))) :=
      hm1.mul hm2
    have hmE : Multipliable (fun k : ℕ => 1 - q ^ (2 * k + 2)) := by
      refine (multipliable_A hQ).congr fun k => ?_
      rw [← pow_mul, show 2 * (k + 1) = 2 * k + 2 by ring]
    have hEeq : Ainf q = ∏' k : ℕ, (1 - q ^ (2 * k + 2)) := by
      unfold Ainf
      exact tprod_congr fun k => by rw [← pow_mul, show 2 * (k + 1) = 2 * k + 2 by ring]
    have hT := tendsto_tsum_of_dominated_convergence (f := fN q z)
      (g := fun n : ℤ => Ainf q / (Ainf q * Ainf q) * (q ^ (n ^ 2) * z ^ n))
      (bound := fun n : ℤ => Cb (q ^ 2) * (‖q‖ ^ (n ^ 2) * ‖z‖ ^ n))
      ((summable_bound hq0 hq hz).mul_left _) (tendsto_fN hq)
      (Filter.Eventually.of_forall fun N n => norm_fN_le hq N n)
    have hPfin : Tendsto (fun N => ∑' n, fN q z N n) atTop
        (𝓝 (∏' k : ℕ, ((1 + z * q ^ (2 * k + 1)) * (1 + z⁻¹ * q ^ (2 * k + 1))))) := by
      refine hmL.tendsto_prod_tprod_nat.congr fun N => ?_
      exact ((hasSum_fN hq0 hz N).tsum_eq).symm
    have hAne : Ainf q ≠ 0 := tprod_A_ne_zero hQ
    have hLeq : ∏' k : ℕ, ((1 + z * q ^ (2 * k + 1)) * (1 + z⁻¹ * q ^ (2 * k + 1))) =
        Ainf q / (Ainf q * Ainf q) * ∑' n : ℤ, q ^ (n ^ 2) * z ^ n := by
      rw [← tsum_mul_left]; exact tendsto_nhds_unique hPfin hT
    have htsum : ∑' n : ℤ, q ^ (n ^ 2) * z ^ n =
        Ainf q * ∏' k : ℕ, ((1 + z * q ^ (2 * k + 1)) * (1 + z⁻¹ * q ^ (2 * k + 1))) := by
      rw [hLeq, ← mul_assoc, show Ainf q * (Ainf q / (Ainf q * Ainf q)) = 1 by field_simp, one_mul]
    have hprod : ∏' n : ℕ, ((1 - q ^ (2 * n + 2)) * (1 + z * q ^ (2 * n + 1)) *
        (1 + z⁻¹ * q ^ (2 * n + 1))) =
        Ainf q * ∏' k : ℕ, ((1 + z * q ^ (2 * k + 1)) * (1 + z⁻¹ * q ^ (2 * k + 1))) := by
      rw [hEeq, ← Multipliable.tprod_mul hmE hmL]
      exact tprod_congr fun n => by ring
    rw [hprod, ← htsum]
    exact hsum.hasSum



open Complex Filter Topology

/-- Products over arithmetic progressions: `Pa a b y = ∏_{k ≥ 0} (1 - y ^ (a k + b))`. -/
noncomputable def Pa (a b : ℕ) (y : ℂ) : ℂ := ∏' k : ℕ, (1 - y ^ (a * k + b))

/-- Euler's product `P y = ∏_{n ≥ 1} (1 - y ^ n)`. -/
noncomputable def P (y : ℂ) : ℂ := Pa 1 1 y

lemma summable_norm_pow_progression {y : ℂ} (hy : ‖y‖ < 1) (a b : ℕ) (ha : a ≠ 0) :
    Summable fun k : ℕ => ‖-(y ^ (a * k + b))‖ := by
  have h0 : 0 ≤ ‖y‖ := norm_nonneg y
  have hlt : ‖y‖ ^ a < 1 := pow_lt_one₀ h0 hy ha
  have hs : Summable fun k : ℕ => ‖y‖ ^ b * (‖y‖ ^ a) ^ k :=
    (summable_geometric_of_lt_one (by positivity) hlt).mul_left _
  refine hs.congr fun k => ?_
  rw [norm_neg, norm_pow, pow_add, pow_mul, mul_comm]

lemma hasProd_Pa {y : ℂ} (hy : ‖y‖ < 1) (a b : ℕ) (ha : a ≠ 0) :
    HasProd (fun k : ℕ => (1 - y ^ (a * k + b))) (Pa a b y) := by
  have := multipliable_one_add_of_summable (summable_norm_pow_progression hy a b ha)
  simp only [← sub_eq_add_neg] at this
  exact this.hasProd

lemma Pa_ne_zero {y : ℂ} (hy : ‖y‖ < 1) (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) :
    Pa a b y ≠ 0 := by
  have h := tprod_one_add_ne_zero_of_summable (f := fun k : ℕ => -(y ^ (a * k + b)))
    (fun k => ?_) (summable_norm_pow_progression hy a b ha)
  · simpa only [Pa, ← sub_eq_add_neg] using h
  · rw [← sub_eq_add_neg, sub_ne_zero]
    intro h
    have : ‖y ^ (a * k + b)‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hy (by positivity)
    rw [← h, norm_one] at this
    exact lt_irrefl _ this

lemma P_ne_zero {y : ℂ} (hy : ‖y‖ < 1) : P y ≠ 0 := Pa_ne_zero hy 1 1 one_ne_zero one_ne_zero

lemma hasProd_P {y : ℂ} (hy : ‖y‖ < 1) : HasProd (fun n : ℕ => (1 - y ^ (n + 1))) (P y) := by
  rw [P]
  simpa only [one_mul] using hasProd_Pa hy 1 1 one_ne_zero

/-- `P y = ∏' n, (1 - y ^ (n+1))`, matching Mathlib's `eta` product. -/
lemma P_eq_tprod (y : ℂ) : P y = ∏' n : ℕ, (1 - y ^ (n + 1)) := by
  simp only [P, Pa, one_mul]

/-- Grouping an infinite product over `ℕ` into blocks of `d` consecutive terms. -/
lemma hasProd_group_nat {f : ℕ → ℂ} {a : ℂ} (hf : HasProd f a) (d : ℕ) (hd : d ≠ 0) :
    HasProd (fun k : ℕ => ∏ j : Fin d, f (k * d + j)) a := by
  have : NeZero d := ⟨hd⟩
  have h1 : HasProd (f ∘ (Nat.divModEquiv d).symm) a := (Nat.divModEquiv d).symm.hasProd_iff.mpr hf
  refine HasProd.prod_fiberwise h1 fun k => ?_
  have := hasProd_fintype (fun j : Fin d => f (k * d + j))
  convert this using 2 with j
  simp [Nat.divModEquiv]

/-- Refining an arithmetic-progression product into `d` sub-progressions. -/
lemma Pa_refine {y : ℂ} (hy : ‖y‖ < 1) (a b : ℕ) (ha : a ≠ 0) (d : ℕ) (hd : d ≠ 0) :
    Pa a b y = ∏ j : Fin d, Pa (d * a) (a * j + b) y := by
  have h1 := hasProd_group_nat (hasProd_Pa hy a b ha) d hd
  have h2 : HasProd (fun k : ℕ => ∏ j : Fin d, (1 - y ^ ((d * a) * k + (a * j + b))))
      (∏ j : Fin d, Pa (d * a) (a * j + b) y) :=
    hasProd_prod fun j _ => hasProd_Pa hy (d * a) (a * j + b) (mul_ne_zero hd ha)
  refine HasProd.unique h1 (h2.congr_fun fun k => ?_)
  refine Finset.prod_congr rfl fun j _ => ?_
  congr 2
  ring

lemma Pa_pow {y : ℂ} (a b c : ℕ) : Pa a b (y ^ c) = Pa (a * c) (b * c) y := by
  unfold Pa
  refine tprod_congr fun k => ?_
  rw [← pow_mul]
  congr 2
  ring

lemma P_pow (y : ℂ) (c : ℕ) : P (y ^ c) = Pa c c y := by
  simp [P, Pa_pow]


/-! ### Products with a coefficient -/

/-- `Pc c a b y = ∏_{k ≥ 0} (1 - c * y ^ (a k + b))`. -/
noncomputable def Pc (c : ℂ) (a b : ℕ) (y : ℂ) : ℂ := ∏' k : ℕ, (1 - c * y ^ (a * k + b))

lemma hasProd_Pc {y : ℂ} (hy : ‖y‖ < 1) (c : ℂ) (a b : ℕ) (ha : a ≠ 0) :
    HasProd (fun k : ℕ => (1 - c * y ^ (a * k + b))) (Pc c a b y) := by
  have hs : Summable fun k : ℕ => ‖-(c * y ^ (a * k + b))‖ := by
    have := (summable_norm_pow_progression hy a b ha).mul_left ‖c‖
    refine this.congr fun k => ?_
    simp only [norm_neg, norm_mul]
  have := multipliable_one_add_of_summable hs
  simp only [← sub_eq_add_neg] at this
  exact this.hasProd

lemma Pa_refine2 {y : ℂ} (hy : ‖y‖ < 1) (a b : ℕ) (ha : a ≠ 0) :
    Pa a b y = Pa (2 * a) b y * Pa (2 * a) (a + b) y := by
  rw [Pa_refine hy a b ha 2 two_ne_zero, Fin.prod_univ_two]
  simp

lemma Pa_refine3 {y : ℂ} (hy : ‖y‖ < 1) (a b : ℕ) (ha : a ≠ 0) :
    Pa a b y = Pa (3 * a) b y * Pa (3 * a) (a + b) y * Pa (3 * a) (2 * a + b) y := by
  rw [Pa_refine hy a b ha 3 three_ne_zero, Fin.prod_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, mul_zero, zero_add, mul_one]
  rw [mul_comm a 2]

/-- Odd part: `P y = Pa 2 1 y * P (y^2)`. -/
lemma P_odd_split {y : ℂ} (hy : ‖y‖ < 1) : P y = Pa 2 1 y * P (y ^ 2) := by
  rw [P, Pa_refine2 hy 1 1 one_ne_zero, P_pow]

/-- Mod-3 part: `P y = Pa 3 1 y * Pa 3 2 y * P (y^3)`. -/
lemma P_mod3_split {y : ℂ} (hy : ‖y‖ < 1) : P y = Pa 3 1 y * Pa 3 2 y * P (y ^ 3) := by
  rw [P, Pa_refine3 hy 1 1 one_ne_zero, P_pow]

lemma norm_pow_lt_one {y : ℂ} (hy : ‖y‖ < 1) {n : ℕ} (hn : n ≠ 0) : ‖y ^ n‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hy hn

/-- B1: `P(-y) P(y) P(y⁴) = P(y²)³`. -/
lemma P_neg_mul {y : ℂ} (hy : ‖y‖ < 1) : P (-y) * P y * P (y ^ 4) = P (y ^ 2) ^ 3 := by
  have hy2 : ‖y ^ 2‖ < 1 := norm_pow_lt_one hy two_ne_zero
  have hny : ‖-y‖ < 1 := by rwa [norm_neg]
  -- key: P(-y) * Pa 2 1 y = Pa 4 2 y * Pa 2 2 y
  have key : P (-y) * Pa 2 1 y = Pa 4 2 y * Pa 2 2 y := by
    have h1 := (hasProd_group_nat (hasProd_P hny) 2 two_ne_zero).mul (hasProd_Pa hy 2 1 two_ne_zero)
    have h2 := (hasProd_Pa hy 4 2 four_ne_zero).mul (hasProd_Pa hy 2 2 two_ne_zero)
    refine HasProd.unique h1 (h2.congr_fun fun k => ?_)
    simp only [Fin.prod_univ_two, Fin.val_zero, Fin.val_one, add_zero]
    have e1 : (-y) ^ (k * 2 + 1) = -(y ^ (2 * k + 1)) := by
      rw [show k * 2 + 1 = 2 * k + 1 by ring]; exact Odd.neg_pow ⟨k, rfl⟩ y
    have e2 : (-y) ^ (k * 2 + 1 + 1) = y ^ (2 * k + 2) := by
      rw [show k * 2 + 1 + 1 = 2 * (k + 1) by ring]
      rw [Even.neg_pow ⟨k + 1, by ring⟩]; ring_nf
    rw [e1, e2]
    have e3 : y ^ (4 * k + 2) = (y ^ (2 * k + 1)) ^ 2 := by rw [← pow_mul]; ring_nf
    rw [e3]; ring
  have h3 : Pa 4 2 y = Pa 2 1 (y ^ 2) := by rw [Pa_pow]
  have h4 : Pa 2 2 y = P (y ^ 2) := by rw [P_pow]
  have h5 : P (y ^ 4) = P ((y ^ 2) ^ 2) := by rw [← pow_mul]
  rw [h3, h4] at key
  have hO := P_odd_split hy
  have hO2 := P_odd_split hy2
  rw [h5, hO]
  linear_combination (P (y ^ 2) * P ((y ^ 2) ^ 2)) * key - (P (y ^ 2)) ^ 2 * hO2

/-! ### Cube roots of unity -/

lemma cube_factor {ω : ℂ} (hω : ω ^ 2 + ω + 1 = 0) (t : ℂ) :
    (1 - t) * (1 - ω * t) * (1 - ω ^ 2 * t) = 1 - t ^ 3 := by
  linear_combination (-t * (t - 1) * (t * ω - t - 1)) * hω

lemma omega_pow_three {ω : ℂ} (hω : ω ^ 2 + ω + 1 = 0) : ω ^ 3 = 1 := by
  linear_combination (ω - 1) * hω

lemma omega_norm {ω : ℂ} (hω : ω ^ 2 + ω + 1 = 0) : ‖ω‖ = 1 := by
  have h := congrArg norm (omega_pow_three hω)
  rw [norm_pow, norm_one] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) three_ne_zero).mp h

lemma omega_sq_pow_three {ω : ℂ} (hω : ω ^ 2 + ω + 1 = 0) : (ω ^ 2) ^ 3 = 1 := by
  have h3 := omega_pow_three hω
  linear_combination (ω ^ 3 + 1) * h3

lemma omega_sq_sq {ω : ℂ} (hω : ω ^ 2 + ω + 1 = 0) : (ω ^ 2) ^ 2 = ω := by
  have h3 := omega_pow_three hω
  linear_combination ω * h3

lemma omega_inv {ω : ℂ} (hω : ω ^ 2 + ω + 1 = 0) : ω⁻¹ = ω ^ 2 := by
  have h3 := omega_pow_three hω
  exact inv_eq_of_mul_eq_one_right (by linear_combination h3)

lemma norm_omega_mul_lt_one {ω y : ℂ} (hω : ω ^ 2 + ω + 1 = 0) (hy : ‖y‖ < 1) : ‖ω * y‖ < 1 := by
  rw [norm_mul, omega_norm hω, one_mul]; exact hy

lemma norm_omega_sq_mul_lt_one {ω y : ℂ} (hω : ω ^ 2 + ω + 1 = 0) (hy : ‖y‖ < 1) :
    ‖ω ^ 2 * y‖ < 1 := by
  rw [norm_mul, norm_pow, omega_norm hω, one_pow, one_mul]; exact hy

/-- Termwise identity behind B2. -/
lemma term3_omega {ω y : ℂ} (hω : ω ^ 2 + ω + 1 = 0) (k : ℕ) :
    (∏ j : Fin 3, (1 - y ^ (k * 3 + (j : ℕ) + 1))) * (∏ j : Fin 3, (1 - (ω * y) ^ (k * 3 + (j : ℕ) + 1))) *
      (∏ j : Fin 3, (1 - (ω ^ 2 * y) ^ (k * 3 + (j : ℕ) + 1))) * (1 - y ^ (9 * k + 9)) =
    (1 - y ^ (3 * k + 3)) ^ 3 * ((1 - y ^ (9 * k + 3)) * (1 - y ^ (9 * k + 6)) * (1 - y ^ (9 * k + 9))) := by
  have h3 := omega_pow_three hω
  have h6 := omega_sq_pow_three hω
  have h4 := omega_sq_sq hω
  simp only [Fin.prod_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, add_zero]
  rw [show k * 3 + 2 + 1 = 3 * k + 3 by ring, show k * 3 + 1 + 1 = 3 * k + 2 by ring,
    show k * 3 + 1 = 3 * k + 1 by ring]
  have e1 : (ω * y) ^ (3 * k + 1) = ω * y ^ (3 * k + 1) := by
    rw [mul_pow, pow_add, pow_mul, h3, one_pow, one_mul, pow_one]
  have e2 : (ω * y) ^ (3 * k + 2) = ω ^ 2 * y ^ (3 * k + 2) := by
    rw [mul_pow, pow_add, pow_mul, h3, one_pow, one_mul]
  have e3 : (ω * y) ^ (3 * k + 3) = y ^ (3 * k + 3) := by
    rw [mul_pow, pow_add, pow_mul, h3, one_pow, one_mul, one_mul]
  have f1 : (ω ^ 2 * y) ^ (3 * k + 1) = ω ^ 2 * y ^ (3 * k + 1) := by
    rw [mul_pow, pow_add, pow_mul, h6, one_pow, one_mul, pow_one]
  have f2 : (ω ^ 2 * y) ^ (3 * k + 2) = ω * y ^ (3 * k + 2) := by
    rw [mul_pow, pow_add, pow_mul, h6, one_pow, one_mul, h4]
  have f3 : (ω ^ 2 * y) ^ (3 * k + 3) = y ^ (3 * k + 3) := by
    rw [mul_pow, pow_add, pow_mul, h6, one_pow, one_mul, one_mul]
  rw [e1, e2, e3, f1, f2, f3]
  have c1 := cube_factor hω (y ^ (3 * k + 1))
  have c2 := cube_factor hω (y ^ (3 * k + 2))
  have p1 : (y ^ (3 * k + 1)) ^ 3 = y ^ (9 * k + 3) := by rw [← pow_mul]; ring_nf
  have p2 : (y ^ (3 * k + 2)) ^ 3 = y ^ (9 * k + 6) := by rw [← pow_mul]; ring_nf
  rw [p1] at c1; rw [p2] at c2
  linear_combination ((1 - y ^ (3 * k + 2)) * (1 - ω ^ 2 * y ^ (3 * k + 2)) * (1 - ω * y ^ (3 * k + 2)) *
      (1 - y ^ (3 * k + 3)) ^ 3 * (1 - y ^ (9 * k + 9))) * c1 +
    ((1 - y ^ (9 * k + 3)) * (1 - y ^ (3 * k + 3)) ^ 3 * (1 - y ^ (9 * k + 9))) * c2

/-- B2: `P(y) P(ωy) P(ω²y) P(y⁹) = P(y³)⁴`. -/
lemma P_omega_mul {ω y : ℂ} (hω : ω ^ 2 + ω + 1 = 0) (hy : ‖y‖ < 1) :
    P y * P (ω * y) * P (ω ^ 2 * y) * P (y ^ 9) = P (y ^ 3) ^ 4 := by
  have h1 := hasProd_group_nat (hasProd_P hy) 3 three_ne_zero
  have h2 := hasProd_group_nat (hasProd_P (norm_omega_mul_lt_one hω hy)) 3 three_ne_zero
  have h3 := hasProd_group_nat (hasProd_P (norm_omega_sq_mul_lt_one hω hy)) 3 three_ne_zero
  have h4 := hasProd_Pa hy 9 9 (by norm_num)
  have hL : HasProd (fun k : ℕ => (∏ j : Fin 3, (1 - y ^ (k * 3 + (j : ℕ) + 1))) *
      (∏ j : Fin 3, (1 - (ω * y) ^ (k * 3 + (j : ℕ) + 1))) *
      (∏ j : Fin 3, (1 - (ω ^ 2 * y) ^ (k * 3 + (j : ℕ) + 1))) * (1 - y ^ (9 * k + 9)))
      (P y * P (ω * y) * P (ω ^ 2 * y) * Pa 9 9 y) := ((h1.mul h2).mul h3).mul h4
  have hR : HasProd (fun k : ℕ => (1 - y ^ (3 * k + 3)) ^ 3 *
      ((1 - y ^ (9 * k + 3)) * (1 - y ^ (9 * k + 6)) * (1 - y ^ (9 * k + 9))))
      (Pa 3 3 y ^ 3 * (Pa 9 3 y * Pa 9 6 y * Pa 9 9 y)) :=
    ((hasProd_Pa hy 3 3 three_ne_zero).pow 3).mul
      (((hasProd_Pa hy 9 3 (by norm_num)).mul (hasProd_Pa hy 9 6 (by norm_num))).mul
        (hasProd_Pa hy 9 9 (by norm_num)))
  have hsplit := Pa_refine3 hy 3 3 three_ne_zero
  norm_num at hsplit
  have heq : P y * P (ω * y) * P (ω ^ 2 * y) * Pa 9 9 y =
      Pa 3 3 y ^ 3 * (Pa 9 3 y * Pa 9 6 y * Pa 9 9 y) :=
    HasProd.unique hL (hR.congr_fun fun k => term3_omega hω k)
  rw [P_pow y 9, P_pow y 3, heq, hsplit]
  ring

/-! ### Conversions of Jacobi products into `P`-quotients -/

lemma S1_conv {y : ℂ} (hy : ‖y‖ < 1) :
    Pa 2 2 y * (Pa 2 1 y * Pa 2 1 y) * P (y ^ 2) = P y ^ 2 := by
  rw [P_odd_split hy, P_pow]; ring

lemma S2_conv {ω y : ℂ} (hω : ω ^ 2 + ω + 1 = 0) (hy : ‖y‖ < 1) :
    Pc ω 2 1 y * Pc (ω ^ 2) 2 1 y * Pa 2 1 y = Pa 2 1 (y ^ 3) := by
  rw [Pa_pow, show 2 * 3 = 6 by rfl, show 1 * 3 = 3 by rfl]
  have hL := ((hasProd_Pc hy ω 2 1 two_ne_zero).mul (hasProd_Pc hy (ω ^ 2) 2 1 two_ne_zero)).mul
    (hasProd_Pa hy 2 1 two_ne_zero)
  have hR := hasProd_Pa hy 6 3 (by norm_num)
  refine HasProd.unique hL (hR.congr_fun fun k => ?_)
  have c := cube_factor hω (y ^ (2 * k + 1))
  have p : (y ^ (2 * k + 1)) ^ 3 = y ^ (6 * k + 3) := by rw [← pow_mul]; ring_nf
  rw [p] at c
  linear_combination c

lemma S3_conv {y : ℂ} (hy : ‖y‖ < 1) :
    Pa 18 3 y * Pa 18 15 y * Pa 2 1 (y ^ 9) = Pa 2 1 (y ^ 3) := by
  have h := Pa_refine3 hy 6 3 (by norm_num)
  norm_num at h
  rw [Pa_pow, Pa_pow]
  norm_num
  rw [h]; ring


/-! ### Splitting a sum over `ℤ` into residue classes mod 3 -/

lemma tsum_int_mod3 {f : ℤ → ℂ} (hf : Summable f) :
    ∑' n, f n = ∑' k, f (k * 3) + ∑' k, f (k * 3 + 1) + ∑' k, f (k * 3 + 2) := by
  let e : ℤ × Fin 3 ≃ ℤ := (Int.divModEquiv 3).symm
  have h1 : HasSum (f ∘ e) (∑' n, f n) := e.hasSum_iff.mpr hf.hasSum
  have h2 : HasSum ((f ∘ e) ∘ (Equiv.prodComm (Fin 3) ℤ)) (∑' n, f n) :=
    (Equiv.prodComm (Fin 3) ℤ).hasSum_iff.mpr h1
  have hinj : ∀ j : Fin 3, Function.Injective (fun k : ℤ => k * 3 + ((j : ℕ) : ℤ)) := by
    intro j a b hab
    have : a * 3 = b * 3 := by simpa using hab
    exact mul_right_cancel₀ (by norm_num) this
  have h3 : HasSum (fun j : Fin 3 => ∑' k : ℤ, f (k * 3 + ((j : ℕ) : ℤ))) (∑' n, f n) := by
    refine HasSum.prod_fiberwise h2 fun j => ?_
    have := (hf.comp_injective (hinj j)).hasSum
    simp only [Function.comp_def] at this
    refine HasSum.congr_fun this fun k => ?_
    simp [e, Int.divModEquiv]
  have h4 := (hasSum_fintype (fun j : Fin 3 => ∑' k : ℤ, f (k * 3 + ((j : ℕ) : ℤ)))).unique h3
  rw [← h4, Fin.sum_univ_three]
  simp

/-! ### The theta series -/

/-- `phiN y = ∑_{n ∈ ℤ} (-1)^n y^(n²)` (this is `φ(-y)` in Ramanujan's notation). -/
noncomputable def phiN (y : ℂ) : ℂ := ∑' n : ℤ, (-1 : ℂ) ^ n * y ^ (n ^ 2)

/-- `Wsum ω y = ∑_{n ∈ ℤ} (-1)^n ω^n y^(n²)`. -/
noncomputable def Wsum (ω y : ℂ) : ℂ := ∑' n : ℤ, (-1 : ℂ) ^ n * ω ^ n * y ^ (n ^ 2)

/-- `Dsum y = ∑_{n ∈ ℤ} (-1)^n y^(9n² - 6n)` (this is `f(-y³, -y¹⁵)`). -/
noncomputable def Dsum (y : ℂ) : ℂ := ∑' n : ℤ, (-1 : ℂ) ^ n * y ^ (9 * n ^ 2 - 6 * n)

lemma neg_one_zpow_mul_three (k : ℤ) : (-1 : ℂ) ^ (k * 3) = (-1) ^ k := by
  rw [mul_comm, zpow_mul]; norm_num

lemma neg_one_zpow_add_one (k : ℤ) : (-1 : ℂ) ^ (k + 1) = -((-1) ^ k) := by
  rw [zpow_add₀ (by norm_num) k 1, zpow_one]; ring

lemma neg_one_zpow_add_two (k : ℤ) : (-1 : ℂ) ^ (k + 2) = (-1) ^ k := by
  rw [zpow_add₀ (by norm_num) k 2]; norm_num

lemma neg_one_zpow_inv (k : ℤ) : ((-1 : ℂ) ^ k)⁻¹ = (-1) ^ k := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [← zpow_add₀ (by norm_num), ← two_mul, zpow_mul]; norm_num

/-- The reindexing `k ↦ -k-1` on `ℤ`. -/
def negSucc : ℤ ≃ ℤ := (Equiv.addRight 1).trans (Equiv.neg ℤ)

lemma negSucc_apply (k : ℤ) : negSucc k = -(k + 1) := rfl

lemma Dsum_eq_pos {y : ℂ} (hy : y ≠ 0) :
    Dsum y = ∑' k : ℤ, (-1 : ℂ) ^ k * y ^ (9 * k ^ 2 + 6 * k) := by
  unfold Dsum
  rw [← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun k => ?_
  simp only [Equiv.neg_apply, zpow_neg, neg_sq]
  rw [show 9 * k ^ 2 - 6 * -k = 9 * k ^ 2 + 6 * k by ring, neg_one_zpow_inv]

/-- Dissection of `φ(-y)` mod 3. -/
lemma phiN_dissect {y : ℂ} (hy : y ≠ 0) (hs : Summable fun n : ℤ => (-1 : ℂ) ^ n * y ^ (n ^ 2)) :
    phiN y = phiN (y ^ 9) - 2 * y * Dsum y := by
  rw [Dsum_eq_pos hy]
  unfold phiN
  rw [tsum_int_mod3 hs]
  have f0 : ∀ k : ℤ, (-1 : ℂ) ^ (k * 3) * y ^ ((k * 3) ^ 2) = (-1) ^ k * (y ^ 9) ^ (k ^ 2) := by
    intro k
    rw [neg_one_zpow_mul_three, ← zpow_natCast, ← zpow_mul]
    congr 2; ring
  have f1 : ∀ k : ℤ, (-1 : ℂ) ^ (k * 3 + 1) * y ^ ((k * 3 + 1) ^ 2) =
      -(y * ((-1) ^ k * y ^ (9 * k ^ 2 + 6 * k))) := by
    intro k
    rw [neg_one_zpow_add_one, neg_one_zpow_mul_three,
      show (k * 3 + 1) ^ 2 = 1 + (9 * k ^ 2 + 6 * k) by ring, zpow_add₀ hy, zpow_one]
    ring
  have f2 : ∀ k : ℤ, (-1 : ℂ) ^ (negSucc k * 3 + 2) * y ^ ((negSucc k * 3 + 2) ^ 2) =
      (-1 : ℂ) ^ (k * 3 + 1) * y ^ ((k * 3 + 1) ^ 2) := by
    intro k
    rw [negSucc_apply, show -(k + 1) * 3 + 2 = -(k * 3 + 1) by ring, zpow_neg,
      show (-(k * 3 + 1)) ^ 2 = (k * 3 + 1) ^ 2 by ring, neg_one_zpow_add_one, neg_one_zpow_mul_three,
      inv_neg, neg_one_zpow_inv]
  have h2 : ∑' k : ℤ, (-1 : ℂ) ^ (k * 3 + 2) * y ^ ((k * 3 + 2) ^ 2) =
      ∑' k : ℤ, (-1 : ℂ) ^ (k * 3 + 1) * y ^ ((k * 3 + 1) ^ 2) := by
    rw [← negSucc.tsum_eq]
    exact tsum_congr f2
  have hm : ∑' k : ℤ, -(y * ((-1 : ℂ) ^ k * y ^ (9 * k ^ 2 + 6 * k))) =
      -(y * ∑' k : ℤ, (-1 : ℂ) ^ k * y ^ (9 * k ^ 2 + 6 * k)) := by
    rw [tsum_neg, tsum_mul_left]
  rw [h2, tsum_congr f0, tsum_congr f1, hm]
  ring

/-- Dissection of `Wsum` mod 3. -/
lemma Wsum_dissect {ω y : ℂ} (hω : ω ^ 2 + ω + 1 = 0) (hy : y ≠ 0)
    (hs : Summable fun n : ℤ => (-1 : ℂ) ^ n * ω ^ n * y ^ (n ^ 2)) :
    Wsum ω y = phiN (y ^ 9) + y * Dsum y := by
  have h3 := omega_pow_three hω
  have hω0 : ω ≠ 0 := by rintro rfl; norm_num at h3
  have hω3 : ∀ k : ℤ, ω ^ (k * 3) = 1 := by
    intro k; rw [mul_comm, zpow_mul, zpow_ofNat, h3, one_zpow]
  rw [Dsum_eq_pos hy]
  unfold Wsum phiN
  rw [tsum_int_mod3 hs]
  have f0 : ∀ k : ℤ, (-1 : ℂ) ^ (k * 3) * ω ^ (k * 3) * y ^ ((k * 3) ^ 2) =
      (-1) ^ k * (y ^ 9) ^ (k ^ 2) := by
    intro k
    rw [neg_one_zpow_mul_three, hω3, mul_one, ← zpow_natCast, ← zpow_mul]
    congr 2; ring
  have f1 : ∀ k : ℤ, (-1 : ℂ) ^ (k * 3 + 1) * ω ^ (k * 3 + 1) * y ^ ((k * 3 + 1) ^ 2) =
      -(ω * (y * ((-1) ^ k * y ^ (9 * k ^ 2 + 6 * k)))) := by
    intro k
    rw [neg_one_zpow_add_one, neg_one_zpow_mul_three, zpow_add₀ hω0, hω3, zpow_one,
      show (k * 3 + 1) ^ 2 = 1 + (9 * k ^ 2 + 6 * k) by ring, zpow_add₀ hy, zpow_one]
    ring
  have f2 : ∀ k : ℤ, (-1 : ℂ) ^ (negSucc k * 3 + 2) * ω ^ (negSucc k * 3 + 2) *
      y ^ ((negSucc k * 3 + 2) ^ 2) =
      -(ω ^ 2 * (y * ((-1) ^ k * y ^ (9 * k ^ 2 + 6 * k)))) := by
    intro k
    have e1 : (-1 : ℂ) ^ (negSucc k * 3 + 2) = -((-1) ^ k) := by
      rw [negSucc_apply, show -(k + 1) * 3 + 2 = -(k * 3 + 1) by ring, zpow_neg,
        neg_one_zpow_add_one, neg_one_zpow_mul_three, inv_neg, neg_one_zpow_inv]
    have e2 : ω ^ (negSucc k * 3 + 2) = ω ^ 2 := by
      rw [negSucc_apply, show -(k + 1) * 3 + 2 = (-(k + 1)) * 3 + 2 by ring, zpow_add₀ hω0, hω3,
        one_mul, zpow_ofNat]
    have e3 : y ^ ((negSucc k * 3 + 2) ^ 2) = y * y ^ (9 * k ^ 2 + 6 * k) := by
      rw [negSucc_apply, show (-(k + 1) * 3 + 2) ^ 2 = 1 + (9 * k ^ 2 + 6 * k) by ring, zpow_add₀ hy,
        zpow_one]
    rw [e1, e2, e3]; ring
  have h2 : ∑' k : ℤ, (-1 : ℂ) ^ (k * 3 + 2) * ω ^ (k * 3 + 2) * y ^ ((k * 3 + 2) ^ 2) =
      ∑' k : ℤ, -(ω ^ 2 * (y * ((-1) ^ k * y ^ (9 * k ^ 2 + 6 * k)))) := by
    rw [← negSucc.tsum_eq]
    exact tsum_congr f2
  have hm1 : ∑' k : ℤ, -(ω * (y * ((-1 : ℂ) ^ k * y ^ (9 * k ^ 2 + 6 * k)))) =
      -(ω * (y * ∑' k : ℤ, (-1 : ℂ) ^ k * y ^ (9 * k ^ 2 + 6 * k))) := by
    rw [tsum_neg, tsum_mul_left, tsum_mul_left]
  have hm2 : ∑' k : ℤ, -(ω ^ 2 * (y * ((-1 : ℂ) ^ k * y ^ (9 * k ^ 2 + 6 * k)))) =
      -(ω ^ 2 * (y * ∑' k : ℤ, (-1 : ℂ) ^ k * y ^ (9 * k ^ 2 + 6 * k))) := by
    rw [tsum_neg, tsum_mul_left, tsum_mul_left]
  rw [h2, tsum_congr f0, tsum_congr f1, hm1, hm2]
  linear_combination (-(y * ∑' k : ℤ, (-1 : ℂ) ^ k * y ^ (9 * k ^ 2 + 6 * k))) * hω


/-! ### Specializations of the Jacobi triple product -/


lemma hasProd_jtp_terms {y : ℂ} (hy : ‖y‖ < 1) (c : ℂ) :
    HasProd (fun n : ℕ => (1 - y ^ (2 * n + 2)) * (1 - c * y ^ (2 * n + 1)) * (1 - c⁻¹ * y ^ (2 * n + 1)))
      (Pa 2 2 y * Pc c 2 1 y * Pc c⁻¹ 2 1 y) :=
  ((hasProd_Pa hy 2 2 two_ne_zero).mul (hasProd_Pc hy c 2 1 two_ne_zero)).mul (hasProd_Pc hy c⁻¹ 2 1 two_ne_zero)

/-- JTP with `z = -c`: the product equals `Pa 2 2 y * Pc c 2 1 y * Pc c⁻¹ 2 1 y`. -/
lemma jtp_neg {y c : ℂ} (hy : ‖y‖ < 1) (hc : c ≠ 0) :
    HasSum (fun n : ℤ => y ^ (n ^ 2) * (-c) ^ n) (Pa 2 2 y * Pc c 2 1 y * Pc c⁻¹ 2 1 y) := by
  have h := jacobi_triple_product hy (neg_ne_zero.mpr hc)
  have hp : (∏' n : ℕ, ((1 - y ^ (2 * n + 2)) * (1 + (-c) * y ^ (2 * n + 1)) * (1 + (-c)⁻¹ * y ^ (2 * n + 1)))) =
      Pa 2 2 y * Pc c 2 1 y * Pc c⁻¹ 2 1 y := by
    refine ((hasProd_jtp_terms hy c).congr_fun fun n => ?_).tprod_eq
    rw [inv_neg]; ring
  rwa [hp] at h

lemma Pc_one_two_one {y : ℂ} : Pc 1 2 1 y = Pa 2 1 y := by
  simp only [Pc, Pa, one_mul]

/-- S1: `φ(-y) P(y²) = P(y)²`. -/
lemma S1 {y : ℂ} (hy : ‖y‖ < 1) :
    HasSum (fun n : ℤ => (-1 : ℂ) ^ n * y ^ (n ^ 2)) (phiN y) ∧ phiN y * P (y ^ 2) = P y ^ 2 := by
  have h := jtp_neg hy one_ne_zero
  simp only [inv_one, Pc_one_two_one] at h
  have h' : HasSum (fun n : ℤ => (-1 : ℂ) ^ n * y ^ (n ^ 2)) (Pa 2 2 y * Pa 2 1 y * Pa 2 1 y) :=
    h.congr_fun fun n => by ring
  have hval : phiN y = Pa 2 2 y * Pa 2 1 y * Pa 2 1 y := h'.tsum_eq
  refine ⟨hval ▸ h', ?_⟩
  rw [hval, ← S1_conv hy]; ring

/-- S2: `Wsum ω y * P y * P (y⁶) = P(y²)² P(y³)`. -/
lemma S2 {ω y : ℂ} (hω : ω ^ 2 + ω + 1 = 0) (hy : ‖y‖ < 1) :
    HasSum (fun n : ℤ => (-1 : ℂ) ^ n * ω ^ n * y ^ (n ^ 2)) (Wsum ω y) ∧
      Wsum ω y * P y * P (y ^ 6) = P (y ^ 2) ^ 2 * P (y ^ 3) := by
  have hω0 : ω ≠ 0 := by rintro rfl; norm_num at hω
  have h := jtp_neg hy hω0
  rw [omega_inv hω] at h
  have h' : HasSum (fun n : ℤ => (-1 : ℂ) ^ n * ω ^ n * y ^ (n ^ 2)) (Pa 2 2 y * Pc ω 2 1 y * Pc (ω ^ 2) 2 1 y) :=
    h.congr_fun fun n => by rw [show -ω = -1 * ω by ring, mul_zpow]; ring
  have hval : Wsum ω y = Pa 2 2 y * Pc ω 2 1 y * Pc (ω ^ 2) 2 1 y := h'.tsum_eq
  refine ⟨hval ▸ h', ?_⟩
  have hc := S2_conv hω hy
  have hy3 : ‖y ^ 3‖ < 1 := norm_pow_lt_one hy three_ne_zero
  have hO1 := P_odd_split hy
  have hO3 := P_odd_split hy3
  have hP6 : P (y ^ 6) = P ((y ^ 3) ^ 2) := by rw [← pow_mul]
  rw [hval, hP6, hO1, hO3, P_pow y 2]
  linear_combination (Pa 2 2 y * Pa 2 2 y * P ((y ^ 3) ^ 2)) * hc

/-- S3: `Dsum y * P(y⁶) P(y⁹) = P(y³) P(y¹⁸)²`. -/
lemma S3 {y : ℂ} (hy0 : y ≠ 0) (hy : ‖y‖ < 1) :
    Dsum y * P (y ^ 6) * P (y ^ 9) = P (y ^ 3) * P (y ^ 18) ^ 2 := by
  have hy9 : ‖y ^ 9‖ < 1 := norm_pow_lt_one hy (by norm_num)
  have hc : (y ^ 6)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero 6 hy0)
  have h := jtp_neg hy9 hc
  rw [inv_inv] at h
  have h' : HasSum (fun n : ℤ => (-1 : ℂ) ^ n * y ^ (9 * n ^ 2 - 6 * n))
      (Pa 2 2 (y ^ 9) * Pc (y ^ 6)⁻¹ 2 1 (y ^ 9) * Pc (y ^ 6) 2 1 (y ^ 9)) := by
    refine h.congr_fun fun n => ?_
    rw [show -(y ^ 6)⁻¹ = -1 * (y ^ 6)⁻¹ by ring, mul_zpow, inv_zpow, ← zpow_neg, ← zpow_natCast,
      ← zpow_natCast, ← zpow_mul, ← zpow_mul]
    rw [show (9 : ℤ) * n ^ 2 - 6 * n = ((9 : ℕ) : ℤ) * n ^ 2 + -(((6 : ℕ) : ℤ) * n) by push_cast; ring,
      zpow_add₀ hy0]
    ring
  have hval : Dsum y = Pa 2 2 (y ^ 9) * Pc (y ^ 6)⁻¹ 2 1 (y ^ 9) * Pc (y ^ 6) 2 1 (y ^ 9) := h'.tsum_eq
  -- identify the two `Pc` factors as `Pa 18 3 y` and `Pa 18 15 y`
  have hA : Pc (y ^ 6)⁻¹ 2 1 (y ^ 9) = Pa 18 3 y := by
    unfold Pc Pa
    refine tprod_congr fun k => ?_
    congr 1
    rw [← pow_mul, show 9 * (2 * k + 1) = 6 + (18 * k + 3) by ring, pow_add, inv_mul_cancel_left₀ (pow_ne_zero 6 hy0)]
  have hB : Pc (y ^ 6) 2 1 (y ^ 9) = Pa 18 15 y := by
    unfold Pc Pa
    refine tprod_congr fun k => ?_
    congr 1
    rw [← pow_mul, ← pow_add, show 6 + 9 * (2 * k + 1) = 18 * k + 15 by ring]
  have hc3 := S3_conv hy
  have hy3 : ‖y ^ 3‖ < 1 := norm_pow_lt_one hy three_ne_zero
  have hO3 := P_odd_split hy3
  have hO9 := P_odd_split hy9
  have e1 : P (y ^ 6) = P ((y ^ 3) ^ 2) := by rw [← pow_mul]
  have e2 : P (y ^ 18) = P ((y ^ 9) ^ 2) := by rw [← pow_mul]
  rw [hval, hA, hB, e1, e2, hO3, hO9, ← P_pow (y ^ 9) 2]
  linear_combination (P ((y ^ 9) ^ 2) ^ 2 * P ((y ^ 3) ^ 2)) * hc3


/-! ### Analytic input: the identity theorem step -/


lemma P_zero : P 0 = 1 := by
  simp only [P, Pa, one_mul]
  have : ∀ k : ℕ, (1 : ℂ) - (0 : ℂ) ^ (k + 1) = 1 := fun k => by simp
  simp only [this, tprod_one]

lemma differentiableOn_P : DifferentiableOn ℂ P (Metric.ball 0 1) := by
  have : P = fun q : ℂ => ∏' n : ℕ, (1 - q ^ (n + 1)) := funext P_eq_tprod
  rw [this]
  exact ModularForm.differentiableOn_tprod_one_sub_pow

lemma mem_ball_pow {x : ℂ} (hx : x ∈ Metric.ball (0 : ℂ) 1) {d : ℕ} (hd : d ≠ 0) :
    x ^ d ∈ Metric.ball (0 : ℂ) 1 := by
  rw [Metric.mem_ball, dist_zero_right] at hx ⊢
  exact norm_pow_lt_one hx hd

lemma differentiableOn_P_pow (d : ℕ) (hd : d ≠ 0) :
    DifferentiableOn ℂ (fun x : ℂ => P (x ^ d)) (Metric.ball 0 1) :=
  differentiableOn_P.comp (differentiableOn_pow d) fun x hx => mem_ball_pow hx hd

lemma P_pow_ne_zero_of_mem {x : ℂ} (hx : x ∈ Metric.ball (0 : ℂ) 1) (d : ℕ) (hd : d ≠ 0) :
    P (x ^ d) ≠ 0 :=
  P_ne_zero (by simpa using mem_ball_pow hx hd)

lemma continuousAt_P_pow_zero (d : ℕ) (hd : d ≠ 0) : ContinuousAt (fun x : ℂ => P (x ^ d)) 0 :=
  ((differentiableOn_P_pow d hd).continuousOn).continuousAt (Metric.isOpen_ball.mem_nhds (by simp))

/-- The functions `p` and `r` (as functions of `x`). -/
noncomputable def pf (x : ℂ) : ℂ := 2 * x * (P (x ^ 3) * P (x ^ 18) ^ 3 / (P (x ^ 6) * P (x ^ 9) ^ 3))
noncomputable def rf (x : ℂ) : ℂ := 2 * x ^ 2 * (P (x ^ 6) * P (x ^ 36) ^ 3 / (P (x ^ 12) * P (x ^ 18) ^ 3))
/-- `pf x / x` and `rf x / x^2`, continuous at `0`. -/
noncomputable def pt (x : ℂ) : ℂ := 2 * (P (x ^ 3) * P (x ^ 18) ^ 3 / (P (x ^ 6) * P (x ^ 9) ^ 3))
noncomputable def rt (x : ℂ) : ℂ := 2 * (P (x ^ 6) * P (x ^ 36) ^ 3 / (P (x ^ 12) * P (x ^ 18) ^ 3))

lemma pf_eq (x : ℂ) : pf x = x * pt x := by unfold pf pt; ring
lemma rf_eq (x : ℂ) : rf x = x ^ 2 * rt x := by unfold rf rt; ring

lemma continuousAt_pt_zero : ContinuousAt pt 0 := by
  unfold pt
  have h3 := continuousAt_P_pow_zero 3 (by norm_num)
  have h18 := continuousAt_P_pow_zero 18 (by norm_num)
  have h6 := continuousAt_P_pow_zero 6 (by norm_num)
  have h9 := continuousAt_P_pow_zero 9 (by norm_num)
  refine (continuousAt_const.mul ((h3.mul (h18.pow 3)).div (h6.mul (h9.pow 3)) ?_))
  simp [P_zero]

lemma continuousAt_rt_zero : ContinuousAt rt 0 := by
  unfold rt
  have h6 := continuousAt_P_pow_zero 6 (by norm_num)
  have h36 := continuousAt_P_pow_zero 36 (by norm_num)
  have h12 := continuousAt_P_pow_zero 12 (by norm_num)
  have h18 := continuousAt_P_pow_zero 18 (by norm_num)
  refine (continuousAt_const.mul ((h6.mul (h36.pow 3)).div (h12.mul (h18.pow 3)) ?_))
  simp [P_zero]

lemma pt_zero : pt 0 = 2 := by simp [pt, P_zero]
lemma rt_zero : rt 0 = 2 := by simp [rt, P_zero]

lemma differentiableOn_pf : DifferentiableOn ℂ pf (Metric.ball 0 1) := by
  unfold pf
  refine ((differentiableOn_const _).mul differentiableOn_id).mul
    (((differentiableOn_P_pow 3 (by norm_num)).mul ((differentiableOn_P_pow 18 (by norm_num)).pow 3)).div
      ((differentiableOn_P_pow 6 (by norm_num)).mul ((differentiableOn_P_pow 9 (by norm_num)).pow 3))
      fun x hx => ?_)
  exact mul_ne_zero (P_pow_ne_zero_of_mem hx 6 (by norm_num)) (pow_ne_zero 3 (P_pow_ne_zero_of_mem hx 9 (by norm_num)))

lemma differentiableOn_rf : DifferentiableOn ℂ rf (Metric.ball 0 1) := by
  unfold rf
  refine ((differentiableOn_const _).mul (differentiableOn_pow 2)).mul
    (((differentiableOn_P_pow 6 (by norm_num)).mul ((differentiableOn_P_pow 36 (by norm_num)).pow 3)).div
      ((differentiableOn_P_pow 12 (by norm_num)).mul ((differentiableOn_P_pow 18 (by norm_num)).pow 3))
      fun x hx => ?_)
  exact mul_ne_zero (P_pow_ne_zero_of_mem hx 12 (by norm_num)) (pow_ne_zero 3 (P_pow_ne_zero_of_mem hx 18 (by norm_num)))

/-- The quartic cofactor, rescaled by `x⁻⁴`. -/
noncomputable def qt (x : ℂ) : ℂ :=
  pt x ^ 4 - x ^ 3 * pt x ^ 3 * rt x ^ 2 + x ^ 6 * pt x ^ 2 * rt x ^ 4 + 2 * pt x ^ 2 * rt x +
    2 * x ^ 3 * pt x * rt x ^ 3 + 4 * rt x ^ 2

lemma qt_eq (x : ℂ) : pf x ^ 4 - pf x ^ 3 * rf x ^ 2 + pf x ^ 2 * rf x ^ 4 + 2 * pf x ^ 2 * rf x +
    2 * pf x * rf x ^ 3 + 4 * rf x ^ 2 = x ^ 4 * qt x := by
  rw [pf_eq, rf_eq]; unfold qt; ring

lemma continuousAt_qt_zero : ContinuousAt qt 0 := by
  unfold qt
  have hp := continuousAt_pt_zero
  have hr := continuousAt_rt_zero
  fun_prop

lemma qt_zero : qt 0 = 48 := by
  simp [qt, pt_zero, rt_zero]; norm_num

/-- Factorization of the relation `D(p³, r³) = 0`. -/
lemma D_factor (p r : ℂ) :
    p ^ 6 * (1 - r ^ 3) ^ 2 * (8 + r ^ 3) - r ^ 3 * (1 - p ^ 3) * (8 + p ^ 3) ^ 2 =
    (p * r + 2) * (p ^ 2 * r ^ 2 - 2 * p * r + 4) * (p ^ 2 + p * r ^ 2 - 2 * r) *
      (p ^ 4 - p ^ 3 * r ^ 2 + p ^ 2 * r ^ 4 + 2 * p ^ 2 * r + 2 * p * r ^ 3 + 4 * r ^ 2) := by
  ring

/-- The identity-theorem step: the relation `D = 0` on the punctured disc forces `Q1` on the disc. -/
theorem Q1_of_D
    (hD : ∀ x : ℂ, x ≠ 0 → ‖x‖ < 1 →
      pf x ^ 6 * (1 - rf x ^ 3) ^ 2 * (8 + rf x ^ 3) - rf x ^ 3 * (1 - pf x ^ 3) * (8 + pf x ^ 3) ^ 2 = 0)
    {x : ℂ} (hx : ‖x‖ < 1) : pf x ^ 2 + pf x * rf x ^ 2 - 2 * rf x = 0 := by
  -- the function `F`
  let F : ℂ → ℂ := fun x => pf x ^ 2 + pf x * rf x ^ 2 - 2 * rf x
  have hF : AnalyticOnNhd ℂ F (Metric.ball 0 1) := by
    apply DifferentiableOn.analyticOnNhd _ Metric.isOpen_ball
    exact ((differentiableOn_pf.pow 2).add (differentiableOn_pf.mul (differentiableOn_rf.pow 2))).sub
      ((differentiableOn_const _).mul differentiableOn_rf)
  -- the cofactor is nonzero near 0
  let G : ℂ → ℂ := fun x => (pf x * rf x + 2) * (pf x ^ 2 * rf x ^ 2 - 2 * pf x * rf x + 4) * qt x
  have hG : ContinuousAt G 0 := by
    have hp := continuousAt_pt_zero
    have hr := continuousAt_rt_zero
    have hq := continuousAt_qt_zero
    simp only [G, pf_eq, rf_eq]
    fun_prop
  have hG0 : G 0 ≠ 0 := by
    simp [G, pf_eq, rf_eq, qt_zero]
  have hGne : ∀ᶠ y in 𝓝 (0 : ℂ), G y ≠ 0 := hG.eventually_ne hG0
  have hball : ∀ᶠ y in 𝓝 (0 : ℂ), y ∈ Metric.ball (0 : ℂ) 1 := Metric.isOpen_ball.mem_nhds (by simp)
  have hfreq : ∃ᶠ y in 𝓝[≠] (0 : ℂ), F y = 0 := by
    apply Filter.Eventually.frequently
    rw [eventually_nhdsWithin_iff]
    filter_upwards [hGne, hball] with y hy1 hy2 hy3
    have hy2' : ‖y‖ < 1 := by simpa using hy2
    have hy3' : y ≠ 0 := hy3
    have h := hD y hy3' hy2'
    rw [D_factor, qt_eq] at h
    have hy4 : y ^ 4 ≠ 0 := pow_ne_zero 4 hy3'
    have : G y * (y ^ 4 * F y) = 0 := by
      simp only [G, F]; linear_combination h
    rcases mul_eq_zero.mp this with h1 | h1
    · exact absurd h1 hy1
    · exact (mul_eq_zero.mp h1).resolve_left hy4
  have := hF.eqOn_zero_of_preconnected_of_frequently_eq_zero (convex_ball (0 : ℂ) 1).isPreconnected
    (by simp) hfreq
  exact this (by simpa using hx)



/-! ### Pure algebra: from the relations in `p, r, ω` to the two target identities. -/

section algebra
variable {p r ω : ℂ}

/-- The polynomial certificate for identity (I). -/
lemma key_poly (hω : ω ^ 2 + ω + 1 = 0) (hQ : p ^ 2 + p * r ^ 2 - 2 * r = 0) :
    ((1 - r) * (1 - ω * p)) * (((1 - r) * (1 - ω * p)) ^ 2 + ((1 - r) * (1 - ω * p)) * ((1 - p) * (1 - ω ^ 2 * r))
      + ((1 - p) * (1 - ω ^ 2 * r)) ^ 2) * ((1 - p) * (1 - ω ^ 2 * r)) * ω * r * (8 + r ^ 3)
      + (1 - r ^ 3) * (((1 - r) * (1 - ω * p)) ^ 2 - ((1 - p) * (1 - ω ^ 2 * r)) ^ 2) ^ 2 = 0 := by
  linear_combination (3*p^2*r^6*ω + 3*p^2*r^6 - 9*p^2*r^5*ω - 27*p^2*r^4 + 21*p^2*r^3*ω + 21*p^2*r^3 - 18*p^2*r^2*ω + 3*p^2*ω + 3*p^2 - 3*p*r^6 + 18*p*r^5*ω + 18*p*r^5 - 27*p*r^4*ω - 12*p*r^3 + 9*p*r^2*ω + 9*p*r^2 - 12*p - 3*r^6*ω - 9*r^5 + 9*r^4*ω + 9*r^4 - 12*r^3*ω - 18*r^2 + 18*r*ω + 18*r - 12*ω) * hQ + (p^4*r^8*ω^6 - 2*p^4*r^7*ω^6 - 2*p^4*r^7*ω^4 + p^4*r^6*ω^5 + 5*p^4*r^6*ω^4 - 2*p^4*r^6*ω^3 + 3*p^4*r^6*ω^2 - 3*p^4*r^6 + 8*p^4*r^5*ω^6 + p^4*r^5*ω^4 - 3*p^4*r^5*ω^3 - 8*p^4*r^5*ω^2 + 9*p^4*r^5*ω - 7*p^4*r^4*ω^6 - 9*p^4*r^4*ω^5 - 34*p^4*r^4*ω^4 + 27*p^4*r^4*ω^3 + p^4*r^4*ω^2 - 27*p^4*r^4*ω + 27*p^4*r^4 + 8*p^4*r^3*ω^5 + 40*p^4*r^3*ω^4 - 16*p^4*r^3*ω^3 + 23*p^4*r^3*ω^2 + p^4*r^3*ω - 22*p^4*r^3 - 10*p^4*r^2*ω^4 - 6*p^4*r^2*ω^3 - 28*p^4*r^2*ω^2 + 18*p^4*r^2*ω + 8*p^4*r*ω^2 + p^4*ω^2 - p^4*ω - 2*p^4 - 3*p^3*r^8*ω^6 - 3*p^3*r^8*ω^3 + 3*p^3*r^8*ω^2 - 3*p^3*r^8 + 7*p^3*r^7*ω^6 - 2*p^3*r^7*ω^5 + 7*p^3*r^7*ω^4 + 7*p^3*r^7*ω^3 - 9*p^3*r^7*ω^2 + 9*p^3*r^7*ω - 2*p^3*r^6*ω^5 - 20*p^3*r^6*ω^4 + 10*p^3*r^6*ω^3 - 2*p^3*r^6*ω^2 - 30*p^3*r^6*ω + 30*p^3*r^6 - 24*p^3*r^5*ω^6 - 3*p^3*r^5*ω^4 - 18*p^3*r^5*ω^3 + 45*p^3*r^5*ω^2 - 3*p^3*r^5*ω - 39*p^3*r^5 + 20*p^3*r^4*ω^6 + 20*p^3*r^4*ω^5 + 92*p^3*r^4*ω^4 + 20*p^3*r^4*ω^3 - 65*p^3*r^4*ω^2 + 52*p^3*r^4*ω - 16*p^3*r^3*ω^5 - 88*p^3*r^3*ω^4 - 64*p^3*r^3*ω^3 - 16*p^3*r^3*ω^2 - 20*p^3*r^3*ω + 16*p^3*r^3 + 12*p^3*r^2*ω^4 + 48*p^3*r^2*ω^3 + 60*p^3*r^2*ω^2 + 12*p^3*r^2*ω - 12*p^3*r^2 - 16*p^3*r*ω^2 - 16*p^3*r*ω - 4*p^3*ω + 8*p^3 + 3*p^2*r^8*ω^6 + p^2*r^8*ω^5 + 3*p^2*r^8*ω^3 - 3*p^2*r^8*ω + 3*p^2*r^8 - 9*p^2*r^7*ω^6 + 4*p^2*r^7*ω^5 - 10*p^2*r^7*ω^4 - 8*p^2*r^7*ω^3 + 3*p^2*r^7*ω^2 - 12*p^2*r^7 + p^2*r^6*ω^5 + 32*p^2*r^6*ω^4 - 26*p^2*r^6*ω^3 + 20*p^2*r^6*ω^2 + 13*p^2*r^6*ω + 24*p^2*r^5*ω^6 + 8*p^2*r^5*ω^5 + 2*p^2*r^5*ω^4 + 25*p^2*r^5*ω^3 - 49*p^2*r^5*ω^2 + 34*p^2*r^5*ω - 31*p^2*r^5 - 18*p^2*r^4*ω^6 - 22*p^2*r^4*ω^5 - 98*p^2*r^4*ω^4 - 64*p^2*r^4*ω^3 + 20*p^2*r^4*ω^2 - 8*p^2*r^4*ω + 20*p^2*r^4 + 8*p^2*r^3*ω^5 + 76*p^2*r^3*ω^4 + 116*p^2*r^3*ω^3 + 88*p^2*r^3*ω^2 - 4*p^2*r^3*ω - 4*p^2*r^3 - 2*p^2*r^2*ω^4 - 46*p^2*r^2*ω^3 - 86*p^2*r^2*ω^2 - 76*p^2*r^2*ω + 28*p^2*r^2 + 4*p^2*r*ω^2 + 44*p^2*r*ω - 8*p^2*r + 4*p^2 - p*r^8*ω^6 - 2*p*r^8*ω^5 + p*r^8*ω^4 - p*r^8*ω^3 - 3*p*r^8*ω^2 + 3*p*r^8*ω + 5*p*r^7*ω^6 - 2*p*r^7*ω^5 + 4*p*r^7*ω^4 + 7*p*r^7*ω^3 - 2*p*r^7*ω^2 + 2*p*r^7*ω + 3*p*r^7 - 21*p*r^6*ω^4 + 18*p*r^6*ω^3 - 9*p*r^6*ω^2 - 21*p*r^6*ω + 27*p*r^6 - 8*p*r^5*ω^6 - 16*p*r^5*ω^5 + 8*p*r^5*ω^4 - 12*p*r^5*ω^3 + 10*p*r^5*ω^2 - 8*p*r^5*ω - 4*p*r^5 + 4*p*r^4*ω^6 + 20*p*r^4*ω^5 + 32*p*r^4*ω^4 + 56*p*r^4*ω^3 + 20*p*r^4*ω^2 - 12*p*r^4*ω + 2*p*r^4 - 24*p*r^3*ω^4 - 72*p*r^3*ω^3 - 72*p*r^3*ω^2 - 24*p*r^3*ω + 4*p*r^2*ω^3 + 56*p*r^2*ω^2 + 68*p*r^2*ω + 4*p*r^2 - 8*p*r*ω - 32*p*r + r^8*ω^5 - r^8*ω^4 + r^8*ω^3 - r^7*ω^6 + r^7*ω^4 - 6*r^7*ω^3 + 7*r^7*ω^2 - 6*r^7*ω - r^7 + 4*r^6*ω^4 - 8*r^6*ω^2 + 18*r^6*ω - 14*r^6 + 8*r^5*ω^5 - 8*r^5*ω^4 + 8*r^5*ω^3 - 4*r^5*ω^2 - 2*r^5*ω + 14*r^5 + r^4*ω^6 - 9*r^4*ω^5 + 8*r^4*ω^4 - 39*r^4*ω^3 + 29*r^4*ω^2 - 30*r^4*ω + r^4 - 4*r^3*ω^4 + 36*r^3*ω^3 - 28*r^3*ω^2 + 72*r^3*ω - 40*r^3 + 4*r^2*ω^2 - 52*r^2*ω + 40*r^2) * hω

/-- Identity (I) in abstract form. -/
lemma identity_I_alg (hω : ω ^ 2 + ω + 1 = 0) (hQ : p ^ 2 + p * r ^ 2 - 2 * r = 0)
    (hr : r ≠ 0) (h8 : 8 + r ^ 3 ≠ 0) (hp1 : 1 - p ≠ 0) (hr2 : 1 - ω ^ 2 * r ≠ 0)
    (hN : (1 - r) * (1 - ω * p) ≠ 0)
    {u : ℂ} (hu : u = (1 - r) * (1 - ω * p) / ((1 - p) * (1 - ω ^ 2 * r))) (hu2 : u ^ 2 ≠ 1) :
    (u + u⁻¹ + 1) / ((u + u⁻¹) ^ 2 - 4) = -(1 - r ^ 3) / (ω * r * (8 + r ^ 3)) := by
  have hω0 : ω ≠ 0 := by
    rintro rfl; norm_num at hω
  set N := (1 - r) * (1 - ω * p) with hNdef
  set Dn := (1 - p) * (1 - ω ^ 2 * r) with hDndef
  have hDn : Dn ≠ 0 := mul_ne_zero hp1 hr2
  have hu0 : u ≠ 0 := by rw [hu]; exact div_ne_zero hN hDn
  have hu1 : u ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hu2
  have huD : u * Dn = N := by rw [hu]; field_simp
  have key := key_poly hω hQ
  have hα : (u + u⁻¹) ^ 2 - 4 = (u ^ 2 - 1) ^ 2 / u ^ 2 := by
    field_simp; ring
  have hα1 : u + u⁻¹ + 1 = (u ^ 2 + u + 1) / u := by
    field_simp; ring
  have hG : (u ^ 2 + u + 1) / u / ((u ^ 2 - 1) ^ 2 / u ^ 2) = (u ^ 2 + u + 1) * u / (u ^ 2 - 1) ^ 2 := by
    field_simp
  rw [hα1, hα, hG, div_eq_div_iff (pow_ne_zero 2 hu1) (by positivity)]
  -- reduce to the polynomial identity multiplied by `Dn ^ 4`
  have hmain : Dn ^ 4 * ((u ^ 2 + u + 1) * u * (ω * r * (8 + r ^ 3)) + (1 - r ^ 3) * (u ^ 2 - 1) ^ 2) = 0 := by
    have hc : u * Dn - N = 0 := by rw [huD]; ring
    linear_combination key + (Dn ^ 3 * r ^ 4 * u ^ 2 * ω + Dn ^ 3 * r ^ 4 * u * ω + Dn ^ 3 * r ^ 4 * ω -
      Dn ^ 3 * r ^ 3 * u ^ 3 + 2 * Dn ^ 3 * r ^ 3 * u + 8 * Dn ^ 3 * r * u ^ 2 * ω + 8 * Dn ^ 3 * r * u * ω +
      8 * Dn ^ 3 * r * ω + Dn ^ 3 * u ^ 3 - 2 * Dn ^ 3 * u + Dn ^ 2 * N * r ^ 4 * u * ω +
      Dn ^ 2 * N * r ^ 4 * ω - Dn ^ 2 * N * r ^ 3 * u ^ 2 + 2 * Dn ^ 2 * N * r ^ 3 + 8 * Dn ^ 2 * N * r * u * ω +
      8 * Dn ^ 2 * N * r * ω + Dn ^ 2 * N * u ^ 2 - 2 * Dn ^ 2 * N + Dn * N ^ 2 * r ^ 4 * ω -
      Dn * N ^ 2 * r ^ 3 * u + 8 * Dn * N ^ 2 * r * ω + Dn * N ^ 2 * u - N ^ 3 * r ^ 3 + N ^ 3) * hc
  have hDn4 : Dn ^ 4 ≠ 0 := pow_ne_zero 4 hDn
  have := (mul_eq_zero.mp hmain).resolve_left hDn4
  linear_combination this

/-- Identity (II) in abstract form. -/
lemma identity_II_alg (hω : ω ^ 2 + ω + 1 = 0) (hr : r ≠ 0) (h8 : 8 + r ^ 3 ≠ 0) (hr1 : 1 - r ≠ 0)
    {R : ℂ} (hR : R ^ 2 = (1 - r ^ 3) / (1 - r) ^ 2) (hR1 : R ^ 2 ≠ 1) (hR3 : R ^ 2 ≠ -3) :
    -(1 - r ^ 3) / (ω * r * (8 + r ^ 3)) = (-1 - R ^ 2 + 1) / (ω * ((-1 - R ^ 2) ^ 2 - 4)) := by
  have hω0 : ω ≠ 0 := by
    rintro rfl; norm_num at hω
  have hd : (-1 - R ^ 2) ^ 2 - 4 ≠ 0 := by
    have : (-1 - R ^ 2) ^ 2 - 4 = (R ^ 2 - 1) * (R ^ 2 + 3) := by ring
    rw [this]
    exact mul_ne_zero (sub_ne_zero.mpr hR1) (by intro h; apply hR3; linear_combination h)
  rw [div_eq_div_iff (by positivity) (mul_ne_zero hω0 hd)]
  have hR' : R ^ 2 * (1 - r) ^ 2 = 1 - r ^ 3 := by
    rw [hR]; field_simp
  have hsq : (1 - r) ^ 2 ≠ 0 := pow_ne_zero 2 hr1
  have hmain : (1 - r) ^ 2 * (-(1 - r ^ 3) * (ω * ((-1 - R ^ 2) ^ 2 - 4)) - (-1 - R ^ 2 + 1) * (ω * r * (8 + r ^ 3))) = 0 := by
    linear_combination (ω * (r - 1) * (R ^ 2 * r ^ 2 + R ^ 2 * r + R ^ 2 - 3 * r + 3)) * hR'
  have := (mul_eq_zero.mp hmain).resolve_left hsq
  linear_combination this

end algebra


/-! ### Dissection and norm identities for `pf` -/

lemma cube_factor2 {ω : ℂ} (hω : ω ^ 2 + ω + 1 = 0) (p : ℂ) :
    (2 + p) * (2 + ω * p) * (2 + ω ^ 2 * p) = 8 + p ^ 3 := by
  have := cube_factor hω (-p / 2)
  linear_combination 8 * this

lemma zeta_mul_pow {ζ x : ℂ} (h : ζ ^ 3 = 1) {k : ℕ} (hk : 3 ∣ k) : (ζ * x) ^ k = x ^ k := by
  obtain ⟨m, rfl⟩ := hk
  rw [mul_pow, pow_mul, h, one_pow, one_mul]

lemma rf_eq_pf_sq (x : ℂ) : rf x = pf (x ^ 2) := by
  simp only [rf, pf, ← pow_mul]

lemma phiN_ne_zero {y : ℂ} (hy : ‖y‖ < 1) : phiN y ≠ 0 := by
  have h := (S1 hy).2
  intro h0
  rw [h0, zero_mul] at h
  exact pow_ne_zero 2 (P_ne_zero hy) h.symm

/-- Dissection of `φ(-ζx)` in terms of `pf x`, and the two norm identities. -/
theorem p_facts {ω x : ℂ} (hω : ω ^ 2 + ω + 1 = 0) (hx0 : x ≠ 0) (hx : ‖x‖ < 1) :
    phiN x = phiN (x ^ 9) * (1 - pf x) ∧ phiN (ω * x) = phiN (x ^ 9) * (1 - ω * pf x) ∧
    phiN (ω ^ 2 * x) = phiN (x ^ 9) * (1 - ω ^ 2 * pf x) ∧
    1 - pf x ^ 3 = P (x ^ 3) ^ 8 * P (x ^ 18) ^ 4 / (P (x ^ 6) ^ 4 * P (x ^ 9) ^ 8) ∧
    8 + pf x ^ 3 = 8 * P (x ^ 6) ^ 5 * P (x ^ 18) / (P (x ^ 3) * P (x ^ 9) ^ 5) := by
  have h3 := omega_pow_three hω
  have h6 := omega_sq_pow_three hω
  have hω0 : ω ≠ 0 := by rintro rfl; norm_num at hω
  have hωx : ‖ω * x‖ < 1 := norm_omega_mul_lt_one hω hx
  have hω2x : ‖ω ^ 2 * x‖ < 1 := norm_omega_sq_mul_lt_one hω hx
  have hωx0 : ω * x ≠ 0 := mul_ne_zero hω0 hx0
  have hω2x0 : ω ^ 2 * x ≠ 0 := mul_ne_zero (pow_ne_zero 2 hω0) hx0
  have hx2 : ‖x ^ 2‖ < 1 := norm_pow_lt_one hx two_ne_zero
  have hx9 : ‖x ^ 9‖ < 1 := norm_pow_lt_one hx (by norm_num)
  -- nonvanishing of the products
  have P3 := P_ne_zero (norm_pow_lt_one hx (three_ne_zero))
  have P6 := P_ne_zero (norm_pow_lt_one hx (by norm_num : (6 : ℕ) ≠ 0))
  have P9 := P_ne_zero hx9
  have P18 := P_ne_zero (norm_pow_lt_one hx (by norm_num : (18 : ℕ) ≠ 0))
  have Px := P_ne_zero hx
  have Pωx := P_ne_zero hωx
  have Pω2x := P_ne_zero hω2x
  have Px2 := P_ne_zero hx2
  have Pωx2 := P_ne_zero (norm_omega_mul_lt_one hω hx2)
  have Pω2x2 := P_ne_zero (norm_omega_sq_mul_lt_one hω hx2)
  -- power rewriting for `ζ x`
  have e3 : ∀ ζ : ℂ, ζ ^ 3 = 1 → (ζ * x) ^ 3 = x ^ 3 := fun ζ h => zeta_mul_pow h (dvd_refl 3)
  have e6 : ∀ ζ : ℂ, ζ ^ 3 = 1 → (ζ * x) ^ 6 = x ^ 6 := fun ζ h => zeta_mul_pow h (by norm_num)
  have e9 : ∀ ζ : ℂ, ζ ^ 3 = 1 → (ζ * x) ^ 9 = x ^ 9 := fun ζ h => zeta_mul_pow h (by norm_num)
  have e18 : ∀ ζ : ℂ, ζ ^ 3 = 1 → (ζ * x) ^ 18 = x ^ 18 := fun ζ h => zeta_mul_pow h (by norm_num)
  have sq1 : (ω * x) ^ 2 = ω ^ 2 * x ^ 2 := by rw [mul_pow]
  have sq2 : (ω ^ 2 * x) ^ 2 = ω * x ^ 2 := by rw [mul_pow, omega_sq_sq hω]
  -- A and D
  have hA : phiN (x ^ 9) * P (x ^ 18) = P (x ^ 9) ^ 2 := by
    have := (S1 hx9).2; rwa [← pow_mul] at this
  have hA' : phiN (x ^ 9) = P (x ^ 9) ^ 2 / P (x ^ 18) := by rw [eq_div_iff P18]; exact hA
  have hD : Dsum x = P (x ^ 3) * P (x ^ 18) ^ 2 / (P (x ^ 6) * P (x ^ 9)) := by
    rw [eq_div_iff (mul_ne_zero P6 P9)]; linear_combination S3 hx0 hx
  have hDζ : ∀ ζ : ℂ, ζ ^ 3 = 1 → ζ * x ≠ 0 → ‖ζ * x‖ < 1 → Dsum (ζ * x) = Dsum x := by
    intro ζ hζ hζ0 hζn
    have := S3 hζ0 hζn
    rw [e6 ζ hζ, e9 ζ hζ, e3 ζ hζ, e18 ζ hζ] at this
    rw [hD, eq_div_iff (mul_ne_zero P6 P9)]; linear_combination this
  have hT2 : ∀ ζ : ℂ, ζ ^ 3 = 1 → ζ * x ≠ 0 → ‖ζ * x‖ < 1 →
      phiN (ζ * x) = phiN (x ^ 9) * (1 - ζ * pf x) := by
    intro ζ hζ hζ0 hζn
    rw [phiN_dissect hζ0 (S1 hζn).1.summable, e9 ζ hζ, hDζ ζ hζ hζ0 hζn, hD, hA']
    unfold pf
    field_simp
  have d1 : phiN x = phiN (x ^ 9) * (1 - pf x) := by
    have := hT2 1 (by norm_num) (by simpa using hx0) (by simpa using hx)
    simpa using this
  have d2 := hT2 ω h3 hωx0 hωx
  have d3 := hT2 (ω ^ 2) h6 hω2x0 hω2x
  refine ⟨d1, d2, d3, ?_, ?_⟩
  -- norm identity for 1 - p^3
  · have s1 := (S1 hx).2
    have s2 := (S1 hωx).2
    have s3 := (S1 hω2x).2
    rw [sq1] at s2; rw [sq2] at s3
    rw [d1] at s1; rw [d2] at s2; rw [d3] at s3
    have hB1 := P_omega_mul hω hx
    have hB2 := P_omega_mul hω hx2
    rw [← pow_mul, ← pow_mul] at hB2
    norm_num at hB2
    have cube := cube_factor hω (pf x)
    set A := phiN (x ^ 9)
    set p := pf x
    have e1 : A ^ 3 * (1 - p ^ 3) * (P (x ^ 2) * P (ω ^ 2 * x ^ 2) * P (ω * x ^ 2)) =
        (P x * P (ω * x) * P (ω ^ 2 * x)) ^ 2 := by
      rw [← cube]
      linear_combination (A * (1 - ω * p) * P (ω ^ 2 * x ^ 2) * (A * (1 - ω ^ 2 * p) * P (ω * x ^ 2))) * s1
        + (P x ^ 2 * (A * (1 - ω ^ 2 * p) * P (ω * x ^ 2))) * s2 + (P x ^ 2 * P (ω * x) ^ 2) * s3
    rw [eq_div_iff (mul_ne_zero (pow_ne_zero 4 P6) (pow_ne_zero 8 P9))]
    calc (1 - p ^ 3) * (P (x ^ 6) ^ 4 * P (x ^ 9) ^ 8)
        = (1 - p ^ 3) * ((P (x ^ 2) * P (ω * x ^ 2) * P (ω ^ 2 * x ^ 2) * P (x ^ 18)) *
            (A * P (x ^ 18)) ^ 3 * P (x ^ 9) ^ 2) := by rw [hB2, hA]; ring
      _ = (A ^ 3 * (1 - p ^ 3) * (P (x ^ 2) * P (ω ^ 2 * x ^ 2) * P (ω * x ^ 2))) * P (x ^ 18) ^ 4 *
            P (x ^ 9) ^ 2 := by ring
      _ = (P x * P (ω * x) * P (ω ^ 2 * x) * P (x ^ 9)) ^ 2 * P (x ^ 18) ^ 4 := by rw [e1]; ring
      _ = P (x ^ 3) ^ 8 * P (x ^ 18) ^ 4 := by rw [hB1]; ring
  -- norm identity for 8 + p^3
  · have w1 := (S2 hω hx).2
    have w2 := (S2 hω hωx).2
    have w3 := (S2 hω hω2x).2
    rw [sq1, e6 ω h3, e3 ω h3] at w2
    rw [sq2, e6 (ω ^ 2) h6, e3 (ω ^ 2) h6] at w3
    have hT3 : ∀ ζ : ℂ, ζ ^ 3 = 1 → ζ * x ≠ 0 → ‖ζ * x‖ < 1 →
        2 * Wsum ω (ζ * x) = phiN (x ^ 9) * (2 + ζ * pf x) := by
      intro ζ hζ hζ0 hζn
      rw [Wsum_dissect hω hζ0 (S2 hω hζn).1.summable, e9 ζ hζ, hDζ ζ hζ hζ0 hζn, hD, hA']
      unfold pf
      field_simp
    have t1 : 2 * Wsum ω x = phiN (x ^ 9) * (2 + pf x) := by
      have := hT3 1 (by norm_num) (by simpa using hx0) (by simpa using hx)
      simpa using this
    have t2 := hT3 ω h3 hωx0 hωx
    have t3 := hT3 (ω ^ 2) h6 hω2x0 hω2x
    have hB1 := P_omega_mul hω hx
    have hB2 := P_omega_mul hω hx2
    rw [← pow_mul, ← pow_mul] at hB2
    norm_num at hB2
    have cube := cube_factor2 hω (pf x)
    set A := phiN (x ^ 9)
    set p := pf x
    have e2 : A ^ 3 * (8 + p ^ 3) * (P x * P (ω * x) * P (ω ^ 2 * x)) * P (x ^ 6) ^ 3 =
        8 * (P (x ^ 2) * P (ω ^ 2 * x ^ 2) * P (ω * x ^ 2)) ^ 2 * P (x ^ 3) ^ 3 := by
      have hw : (2 * Wsum ω x) * (2 * Wsum ω (ω * x)) * (2 * Wsum ω (ω ^ 2 * x)) = A ^ 3 * (8 + p ^ 3) := by
        rw [t1, t2, t3, ← cube]; ring
      rw [← hw]
      linear_combination (8 * (Wsum ω (ω * x) * P (ω * x) * P (x ^ 6)) * (Wsum ω (ω ^ 2 * x) * P (ω ^ 2 * x) * P (x ^ 6))) * w1
        + (8 * P (x ^ 2) ^ 2 * P (x ^ 3) * (Wsum ω (ω ^ 2 * x) * P (ω ^ 2 * x) * P (x ^ 6))) * w2
        + (8 * P (x ^ 2) ^ 2 * P (x ^ 3) * (P (ω ^ 2 * x ^ 2) ^ 2 * P (x ^ 3))) * w3
    rw [eq_div_iff (mul_ne_zero P3 (pow_ne_zero 5 P9))]
    have hc : P (x ^ 3) ^ 3 * P (x ^ 6) ^ 3 ≠ 0 := mul_ne_zero (pow_ne_zero 3 P3) (pow_ne_zero 3 P6)
    apply mul_right_cancel₀ hc
    have hB2' : P (x ^ 2) * P (ω ^ 2 * x ^ 2) * P (ω * x ^ 2) * P (x ^ 18) = P (x ^ 6) ^ 4 := by
      rw [← hB2]; ring
    calc (8 + p ^ 3) * (P (x ^ 3) * P (x ^ 9) ^ 5) * (P (x ^ 3) ^ 3 * P (x ^ 6) ^ 3)
        = (8 + p ^ 3) * (P x * P (ω * x) * P (ω ^ 2 * x) * P (x ^ 9)) * P (x ^ 6) ^ 3 * P (x ^ 9) ^ 5 := by
          rw [hB1]; ring
      _ = (8 + p ^ 3) * (P x * P (ω * x) * P (ω ^ 2 * x)) * P (x ^ 6) ^ 3 * (A * P (x ^ 18)) ^ 3 := by
          rw [hA]; ring
      _ = (A ^ 3 * (8 + p ^ 3) * (P x * P (ω * x) * P (ω ^ 2 * x)) * P (x ^ 6) ^ 3) * P (x ^ 18) ^ 3 := by
          ring
      _ = 8 * (P (x ^ 2) * P (ω ^ 2 * x ^ 2) * P (ω * x ^ 2) * P (x ^ 18)) ^ 2 * P (x ^ 3) ^ 3 * P (x ^ 18) := by
          rw [e2]; ring
      _ = 8 * P (x ^ 6) ^ 5 * P (x ^ 18) * (P (x ^ 3) ^ 3 * P (x ^ 6) ^ 3) := by rw [hB2']; ring

/-- The relation `D(p³, r³) = 0` on the punctured disc. -/
theorem D_rel {ω : ℂ} (hω : ω ^ 2 + ω + 1 = 0) {x : ℂ} (hx0 : x ≠ 0) (hx : ‖x‖ < 1) :
    pf x ^ 6 * (1 - rf x ^ 3) ^ 2 * (8 + rf x ^ 3) - rf x ^ 3 * (1 - pf x ^ 3) * (8 + pf x ^ 3) ^ 2 = 0 := by
  obtain ⟨-, -, -, hp1, hp8⟩ := p_facts hω hx0 hx
  have hx2 : ‖x ^ 2‖ < 1 := norm_pow_lt_one hx two_ne_zero
  obtain ⟨-, -, -, hr1, hr8⟩ := p_facts hω (pow_ne_zero 2 hx0) hx2
  rw [← rf_eq_pf_sq] at hr1 hr8
  simp only [← pow_mul] at hr1 hr8
  norm_num at hr1 hr8
  have P3 := P_ne_zero (norm_pow_lt_one hx (three_ne_zero))
  have P6 := P_ne_zero (norm_pow_lt_one hx (by norm_num : (6 : ℕ) ≠ 0))
  have P9 := P_ne_zero (norm_pow_lt_one hx (by norm_num : (9 : ℕ) ≠ 0))
  have P12 := P_ne_zero (norm_pow_lt_one hx (by norm_num : (12 : ℕ) ≠ 0))
  have P18 := P_ne_zero (norm_pow_lt_one hx (by norm_num : (18 : ℕ) ≠ 0))
  have P36 := P_ne_zero (norm_pow_lt_one hx (by norm_num : (36 : ℕ) ≠ 0))
  rw [hp1, hp8, hr1, hr8]
  unfold pf rf
  field_simp
  ring

/-! ### The core identity -/

theorem core {ω x : ℂ} (hω : ω ^ 2 + ω + 1 = 0) (hx0 : x ≠ 0) (hx : ‖x‖ < 1)
    (hu2 : (P (ω * x) * P (-x) / (P x * P (-(ω * x)))) ^ 2 ≠ 1)
    (hR1 : (P (x ^ 4) * P (x ^ 6) ^ 4 * P (x ^ 36) / (P (x ^ 2) ^ 2 * P (x ^ 12) ^ 2 * P (x ^ 18) ^ 2)) ^ 2 ≠ 1)
    (hR3 : (P (x ^ 4) * P (x ^ 6) ^ 4 * P (x ^ 36) / (P (x ^ 2) ^ 2 * P (x ^ 12) ^ 2 * P (x ^ 18) ^ 2)) ^ 2 ≠ -3) :
    -(1 / (16 * ω)) * ((x ^ 2)⁻¹ * (P (x ^ 6) / P (x ^ 12)) ^ 8) =
      ((P (ω * x) * P (-x) / (P x * P (-(ω * x)))) + (P (ω * x) * P (-x) / (P x * P (-(ω * x))))⁻¹ + 1) /
        (((P (ω * x) * P (-x) / (P x * P (-(ω * x)))) + (P (ω * x) * P (-x) / (P x * P (-(ω * x))))⁻¹) ^ 2 - 4) ∧
    ((P (ω * x) * P (-x) / (P x * P (-(ω * x)))) + (P (ω * x) * P (-x) / (P x * P (-(ω * x))))⁻¹ + 1) /
        (((P (ω * x) * P (-x) / (P x * P (-(ω * x)))) + (P (ω * x) * P (-x) / (P x * P (-(ω * x))))⁻¹) ^ 2 - 4) =
      (-1 - (P (x ^ 4) * P (x ^ 6) ^ 4 * P (x ^ 36) / (P (x ^ 2) ^ 2 * P (x ^ 12) ^ 2 * P (x ^ 18) ^ 2)) ^ 2 + 1) /
        (ω * ((-1 - (P (x ^ 4) * P (x ^ 6) ^ 4 * P (x ^ 36) / (P (x ^ 2) ^ 2 * P (x ^ 12) ^ 2 * P (x ^ 18) ^ 2)) ^ 2) ^ 2 - 4)) := by
  have h3 := omega_pow_three hω
  have hω0 : ω ≠ 0 := by rintro rfl; norm_num at hω
  have hx2 : ‖x ^ 2‖ < 1 := norm_pow_lt_one hx two_ne_zero
  have hωx : ‖ω * x‖ < 1 := norm_omega_mul_lt_one hω hx
  have hω2x2 : ‖ω ^ 2 * x ^ 2‖ < 1 := norm_omega_sq_mul_lt_one hω hx2
  have hωx4 : ‖ω * x ^ 4‖ < 1 := norm_omega_mul_lt_one hω (norm_pow_lt_one hx (by norm_num))
  -- nonvanishing
  have P2 := P_ne_zero hx2
  have P3 := P_ne_zero (norm_pow_lt_one hx (three_ne_zero))
  have P4 := P_ne_zero (norm_pow_lt_one hx (by norm_num : (4 : ℕ) ≠ 0))
  have P6 := P_ne_zero (norm_pow_lt_one hx (by norm_num : (6 : ℕ) ≠ 0))
  have P9 := P_ne_zero (norm_pow_lt_one hx (by norm_num : (9 : ℕ) ≠ 0))
  have P12 := P_ne_zero (norm_pow_lt_one hx (by norm_num : (12 : ℕ) ≠ 0))
  have P18 := P_ne_zero (norm_pow_lt_one hx (by norm_num : (18 : ℕ) ≠ 0))
  have P36 := P_ne_zero (norm_pow_lt_one hx (by norm_num : (36 : ℕ) ≠ 0))
  have Px := P_ne_zero hx
  have Pωx := P_ne_zero hωx
  have Pω2x2 := P_ne_zero hω2x2
  have Pωx4 := P_ne_zero hωx4
  -- Q1
  have hQ : pf x ^ 2 + pf x * rf x ^ 2 - 2 * rf x = 0 :=
    Q1_of_D (fun x' hx0' hx' => D_rel hω hx0' hx') hx
  -- facts for p and r
  obtain ⟨d1, d2, -, -, -⟩ := p_facts hω hx0 hx
  obtain ⟨d1', -, d3', hr1, hr8⟩ := p_facts hω (pow_ne_zero 2 hx0) hx2
  rw [← rf_eq_pf_sq] at d1' d3' hr1 hr8
  simp only [← pow_mul] at d1' d3' hr1 hr8
  norm_num at d1' d3' hr1 hr8
  -- phiN values as P-quotients
  have s1 := (S1 hx).2
  have s2 := (S1 hωx).2
  have s3 := (S1 hx2).2
  have s4 := (S1 hω2x2).2
  rw [mul_pow] at s2
  rw [← pow_mul] at s3
  rw [mul_pow, omega_sq_sq hω, ← pow_mul] at s4
  norm_num at s3 s4
  have hA := (S1 (norm_pow_lt_one hx (by norm_num : (9 : ℕ) ≠ 0))).2
  rw [← pow_mul] at hA; norm_num at hA
  have hB := (S1 (norm_pow_lt_one hx (by norm_num : (18 : ℕ) ≠ 0))).2
  rw [← pow_mul] at hB; norm_num at hB
  have hAne := phiN_ne_zero (norm_pow_lt_one hx (by norm_num : (9 : ℕ) ≠ 0))
  have hBne := phiN_ne_zero (norm_pow_lt_one hx (by norm_num : (18 : ℕ) ≠ 0))
  -- B1 at x and ω x
  have b1 := P_neg_mul hx
  have b2 := P_neg_mul hωx
  rw [mul_pow, mul_pow, show ω ^ 4 = ω by linear_combination ω * h3] at b2
  -- u in terms of p, r
  set p := pf x with hp_def
  set r := rf x with hr_def
  have hp1 : 1 - p ≠ 0 := by
    intro h; apply phiN_ne_zero hx; rw [d1, h, mul_zero]
  have hr2 : 1 - ω ^ 2 * r ≠ 0 := by
    intro h; apply phiN_ne_zero hω2x2; rw [d3', h, mul_zero]
  have hN : (1 - r) * (1 - ω * p) ≠ 0 := by
    apply mul_ne_zero
    · intro h; apply phiN_ne_zero hx2; rw [d1', h, mul_zero]
    · intro h; apply phiN_ne_zero hωx; rw [d2, h, mul_zero]
  have hu : P (ω * x) * P (-x) / (P x * P (-(ω * x))) = (1 - r) * (1 - ω * p) / ((1 - p) * (1 - ω ^ 2 * r)) := by
    have e1 : (1 - r) * (1 - ω * p) = phiN (x ^ 2) * phiN (ω * x) / (phiN (x ^ 18) * phiN (x ^ 9)) := by
      rw [d1', d2]; field_simp
    have e2 : (1 - p) * (1 - ω ^ 2 * r) = phiN x * phiN (ω ^ 2 * x ^ 2) / (phiN (x ^ 9) * phiN (x ^ 18)) := by
      rw [d1, d3']; field_simp
    rw [e1, e2]
    have hphx : phiN x = P x ^ 2 / P (x ^ 2) := by rw [eq_div_iff P2]; exact s1
    have hphωx : phiN (ω * x) = P (ω * x) ^ 2 / P (ω ^ 2 * x ^ 2) := by rw [eq_div_iff Pω2x2]; exact s2
    have hphx2 : phiN (x ^ 2) = P (x ^ 2) ^ 2 / P (x ^ 4) := by rw [eq_div_iff P4]; exact s3
    have hphω2x2 : phiN (ω ^ 2 * x ^ 2) = P (ω ^ 2 * x ^ 2) ^ 2 / P (ω * x ^ 4) := by
      rw [eq_div_iff Pωx4]; exact s4
    have hnx : P (-x) = P (x ^ 2) ^ 3 / (P x * P (x ^ 4)) := by
      rw [eq_div_iff (mul_ne_zero Px P4)]; linear_combination b1
    have hnωx : P (-(ω * x)) = P (ω ^ 2 * x ^ 2) ^ 3 / (P (ω * x) * P (ω * x ^ 4)) := by
      rw [eq_div_iff (mul_ne_zero Pωx Pωx4)]; linear_combination b2
    rw [hphx, hphωx, hphx2, hphω2x2, hnx, hnωx]
    field_simp
  -- r, 1 - r^3, 8 + r^3 explicitly
  have hr0 : r ≠ 0 := by
    rw [hr_def]; unfold rf
    exact mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hx0))
      (div_ne_zero (mul_ne_zero P6 (pow_ne_zero 3 P36)) (mul_ne_zero P12 (pow_ne_zero 3 P18)))
  have h8 : 8 + r ^ 3 ≠ 0 := by
    rw [hr8]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 5 P12)) P36)
      (mul_ne_zero P6 (pow_ne_zero 5 P18))
  -- the left-hand side L
  have hL : -(1 / (16 * ω)) * ((x ^ 2)⁻¹ * (P (x ^ 6) / P (x ^ 12)) ^ 8) = -(1 - r ^ 3) / (ω * r * (8 + r ^ 3)) := by
    rw [hr1, hr8, hr_def]; unfold rf
    field_simp
    norm_num
  -- R^2
  have hR : (P (x ^ 4) * P (x ^ 6) ^ 4 * P (x ^ 36) / (P (x ^ 2) ^ 2 * P (x ^ 12) ^ 2 * P (x ^ 18) ^ 2)) ^ 2 =
      (1 - r ^ 3) / (1 - r) ^ 2 := by
    have hr' : 1 - r = P (x ^ 2) ^ 2 * P (x ^ 36) / (P (x ^ 4) * P (x ^ 18) ^ 2) := by
      have : phiN (x ^ 2) = phiN (x ^ 18) * (1 - r) := d1'
      have hphx2 : phiN (x ^ 2) = P (x ^ 2) ^ 2 / P (x ^ 4) := by rw [eq_div_iff P4]; exact s3
      have hphB : phiN (x ^ 18) = P (x ^ 18) ^ 2 / P (x ^ 36) := by rw [eq_div_iff P36]; exact hB
      rw [hphx2, hphB] at this
      rw [eq_div_iff (mul_ne_zero P4 (pow_ne_zero 2 P18))]
      field_simp at this
      linear_combination (-1 : ℂ) * this
    rw [hr1, hr']
    field_simp
  have hr1' : 1 - r ≠ 0 := by
    intro h; apply phiN_ne_zero hx2; rw [d1', h, mul_zero]
  have hI := identity_I_alg hω hQ hr0 h8 hp1 hr2 hN hu hu2
  have hII := identity_II_alg hω hr0 h8 hr1' hR hR1 hR3
  constructor
  · exact hL.trans hI.symm
  · exact hI.trans hII

/-! ### Connecting with `ModularForm.eta` and the statement -/

lemma eta_eq (z : ℂ) : ModularForm.eta z = Function.Periodic.qParam 24 z * P (Function.Periodic.qParam 1 z) := by
  rw [ModularForm.eta, P_eq_tprod]

lemma qParam_one_eq (z : ℂ) : Function.Periodic.qParam 1 z = Complex.exp (2 * Real.pi * Complex.I * z) := by
  simp [Function.Periodic.qParam]

lemma zeta3_spec : OMA.S_mo_256685.zeta3 ^ 2 + OMA.S_mo_256685.zeta3 + 1 = 0 := by
  have h := Complex.isPrimitiveRoot_exp 3 (by norm_num)
  have e : OMA.S_mo_256685.zeta3 = Complex.exp (2 * Real.pi * Complex.I / ((3 : ℕ) : ℂ)) := by
    rw [OMA.S_mo_256685.zeta3]; norm_num
  have h3 : OMA.S_mo_256685.zeta3 ^ 3 = 1 := by rw [e]; exact h.pow_eq_one
  have h1 : OMA.S_mo_256685.zeta3 ≠ 1 := by rw [e]; exact h.ne_one (by norm_num)
  have : (OMA.S_mo_256685.zeta3 - 1) * (OMA.S_mo_256685.zeta3 ^ 2 + OMA.S_mo_256685.zeta3 + 1) = 0 := by
    linear_combination h3
  exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr h1)

theorem main_statement : ∀ τ : ℂ, 0 < τ.im → OMA.S_mo_256685.alpha τ ^ 2 ≠ 4 → OMA.S_mo_256685.beta τ ^ 2 ≠ 4 →
      -(1 / (16 * OMA.S_mo_256685.zeta3)) * (ModularForm.eta τ / ModularForm.eta (2 * τ)) ^ 8 =
          (OMA.S_mo_256685.alpha τ + 1) / (OMA.S_mo_256685.alpha τ ^ 2 - 4) ∧
        (OMA.S_mo_256685.alpha τ + 1) / (OMA.S_mo_256685.alpha τ ^ 2 - 4) =
          (OMA.S_mo_256685.beta τ + 1) / (OMA.S_mo_256685.zeta3 * (OMA.S_mo_256685.beta τ ^ 2 - 4)) := by
  intro τ hτ hα hβ
  have hω : OMA.S_mo_256685.zeta3 ^ 2 + OMA.S_mo_256685.zeta3 + 1 = 0 := zeta3_spec
  set ω := OMA.S_mo_256685.zeta3 with hωdef
  have h3 := omega_pow_three hω
  set x : ℂ := Complex.exp (2 * Real.pi * Complex.I * τ / 6) with hxdef
  have hx0 : x ≠ 0 := Complex.exp_ne_zero _
  have hx : ‖x‖ < 1 := by
    rw [hxdef, Complex.norm_exp]
    apply Real.exp_lt_one_iff.mpr
    have : (2 * Real.pi * Complex.I * τ / 6).re = -(2 * Real.pi * τ.im / 6) := by
      simp [Complex.mul_re, Complex.mul_im, Complex.div_re]; ring
    rw [this]
    have := Real.pi_pos
    nlinarith
  have hωx : ‖ω * x‖ < 1 := by rw [norm_mul, omega_norm hω, one_mul]; exact hx
  have hnx : ‖-x‖ < 1 := by rwa [norm_neg]
  have hnωx : ‖-(ω * x)‖ < 1 := by rwa [norm_neg]
  -- the exponentials
  have hq := qParam_one_eq
  have e1 : Complex.exp (2 * Real.pi * Complex.I * (τ / 6)) = x := by rw [hxdef]; congr 1; ring
  have e2 : Complex.exp (2 * Real.pi * Complex.I * ((τ + 2) / 6)) = ω * x := by
    rw [hxdef, hωdef, OMA.S_mo_256685.zeta3, ← Complex.exp_add]; congr 1; ring
  have e3 : Complex.exp (2 * Real.pi * Complex.I * ((τ - 3) / 6)) = -x := by
    rw [show 2 * Real.pi * Complex.I * ((τ - 3) / 6) = 2 * Real.pi * Complex.I * (τ / 6) + -(Real.pi * Complex.I) by ring,
      Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I, e1]
    ring
  have e4 : Complex.exp (2 * Real.pi * Complex.I * ((τ - 1) / 6)) = -(ω * x) := by
    rw [hxdef, hωdef, OMA.S_mo_256685.zeta3, ← neg_one_mul, ← Complex.exp_pi_mul_I, ← Complex.exp_add,
      ← Complex.exp_add]
    rw [show 2 * Real.pi * Complex.I * ((τ - 1) / 6) =
      (Real.pi * Complex.I + 2 * Real.pi * Complex.I / 3 + 2 * Real.pi * Complex.I * τ / 6) + (-(2 * Real.pi * Complex.I)) by ring,
      Complex.exp_add, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one, mul_one]
    congr 1; ring
  have epow : ∀ (c : ℂ) (n : ℕ), 2 * Real.pi * Complex.I * c = n * (2 * Real.pi * Complex.I * τ / 6) →
      Complex.exp (2 * Real.pi * Complex.I * c) = x ^ n := by
    intro c n hc
    rw [hc, Complex.exp_nat_mul, hxdef]
  have e6 : Complex.exp (2 * Real.pi * Complex.I * τ) = x ^ 6 := epow τ 6 (by push_cast; ring)
  have e12 : Complex.exp (2 * Real.pi * Complex.I * (2 * τ)) = x ^ 12 := epow _ 12 (by push_cast; ring)
  have e4' : Complex.exp (2 * Real.pi * Complex.I * (2 * τ / 3)) = x ^ 4 := epow _ 4 (by push_cast; ring)
  have e36 : Complex.exp (2 * Real.pi * Complex.I * (6 * τ)) = x ^ 36 := epow _ 36 (by push_cast; ring)
  have e2' : Complex.exp (2 * Real.pi * Complex.I * (τ / 3)) = x ^ 2 := epow _ 2 (by push_cast; ring)
  have e18 : Complex.exp (2 * Real.pi * Complex.I * (3 * τ)) = x ^ 18 := epow _ 18 (by push_cast; ring)
  -- prefactors
  have pre_u : Function.Periodic.qParam 24 ((τ + 2) / 6) * Function.Periodic.qParam 24 ((τ - 3) / 6) =
      Function.Periodic.qParam 24 (τ / 6) * Function.Periodic.qParam 24 ((τ - 1) / 6) := by
    simp only [Function.Periodic.qParam, ← Complex.exp_add]; congr 1; ring
  have pre_L : (Function.Periodic.qParam 24 τ / Function.Periodic.qParam 24 (2 * τ)) ^ 8 = (x ^ 2)⁻¹ := by
    simp only [Function.Periodic.qParam, ← Complex.exp_sub]
    rw [← Complex.exp_nat_mul, hxdef, ← Complex.exp_nat_mul, ← Complex.exp_neg]; congr 1; push_cast; ring
  have pre_R : Function.Periodic.qParam 24 (2 * τ / 3) * Function.Periodic.qParam 24 τ ^ 4 *
      Function.Periodic.qParam 24 (6 * τ) =
      Function.Periodic.qParam 24 (τ / 3) ^ 2 * Function.Periodic.qParam 24 (2 * τ) ^ 2 *
      Function.Periodic.qParam 24 (3 * τ) ^ 2 := by
    simp only [Function.Periodic.qParam, ← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; push_cast; ring
  have qne : ∀ z : ℂ, Function.Periodic.qParam 24 z ≠ 0 := fun z => Function.Periodic.qParam_ne_zero z
  -- P nonvanishing
  have P2 := P_ne_zero (norm_pow_lt_one hx (two_ne_zero))
  have P4 := P_ne_zero (norm_pow_lt_one hx (by norm_num : (4 : ℕ) ≠ 0))
  have P6 := P_ne_zero (norm_pow_lt_one hx (by norm_num : (6 : ℕ) ≠ 0))
  have P12 := P_ne_zero (norm_pow_lt_one hx (by norm_num : (12 : ℕ) ≠ 0))
  have P18 := P_ne_zero (norm_pow_lt_one hx (by norm_num : (18 : ℕ) ≠ 0))
  have P36 := P_ne_zero (norm_pow_lt_one hx (by norm_num : (36 : ℕ) ≠ 0))
  have Px := P_ne_zero hx
  have Pωx := P_ne_zero hωx
  have Pnx := P_ne_zero hnx
  have Pnωx := P_ne_zero hnωx
  -- identify u, L, R
  set U := P (ω * x) * P (-x) / (P x * P (-(ω * x))) with hUdef
  set R := P (x ^ 4) * P (x ^ 6) ^ 4 * P (x ^ 36) / (P (x ^ 2) ^ 2 * P (x ^ 12) ^ 2 * P (x ^ 18) ^ 2) with hRdef
  have hU : ModularForm.eta ((τ + 2) / 6) * ModularForm.eta ((τ - 3) / 6) /
      (ModularForm.eta (τ / 6) * ModularForm.eta ((τ - 1) / 6)) = U := by
    rw [eta_eq, eta_eq, eta_eq, eta_eq, hq, hq, hq, hq, e1, e2, e3, e4, hUdef,
      div_eq_div_iff (mul_ne_zero (mul_ne_zero (qne _) Px) (mul_ne_zero (qne _) Pnωx)) (mul_ne_zero Px Pnωx)]
    linear_combination (P (ω * x) * P (-x) * P x * P (-(ω * x))) * pre_u
  have hLe : (ModularForm.eta τ / ModularForm.eta (2 * τ)) ^ 8 = (x ^ 2)⁻¹ * (P (x ^ 6) / P (x ^ 12)) ^ 8 := by
    rw [eta_eq, eta_eq, hq, hq, e6, e12, mul_div_mul_comm, mul_pow, pre_L]
  have hRe : ModularForm.eta (2 * τ / 3) * ModularForm.eta τ ^ 4 * ModularForm.eta (6 * τ) /
      (ModularForm.eta (τ / 3) ^ 2 * ModularForm.eta (2 * τ) ^ 2 * ModularForm.eta (3 * τ) ^ 2) = R := by
    rw [eta_eq, eta_eq, eta_eq, eta_eq, eta_eq, eta_eq, hq, hq, hq, hq, hq, hq, e6, e12, e4', e36, e2', e18, hRdef]
    have hd1 : (Function.Periodic.qParam 24 (τ / 3) * P (x ^ 2)) ^ 2 * (Function.Periodic.qParam 24 (2 * τ) * P (x ^ 12)) ^ 2 *
        (Function.Periodic.qParam 24 (3 * τ) * P (x ^ 18)) ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (mul_ne_zero (qne _) P2)) (pow_ne_zero 2 (mul_ne_zero (qne _) P12)))
        (pow_ne_zero 2 (mul_ne_zero (qne _) P18))
    have hd2 : P (x ^ 2) ^ 2 * P (x ^ 12) ^ 2 * P (x ^ 18) ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero 2 P2) (pow_ne_zero 2 P12)) (pow_ne_zero 2 P18)
    rw [div_eq_div_iff hd1 hd2]
    linear_combination (P (x ^ 4) * P (x ^ 6) ^ 4 * P (x ^ 36) * P (x ^ 2) ^ 2 * P (x ^ 12) ^ 2 * P (x ^ 18) ^ 2) * pre_R
  have hαU : OMA.S_mo_256685.alpha τ = U + U⁻¹ := by
    simp only [OMA.S_mo_256685.alpha]; rw [hU]
  have hβR : OMA.S_mo_256685.beta τ = -1 - R ^ 2 := by
    simp only [OMA.S_mo_256685.beta]; rw [hRe]
  have hU0 : U ≠ 0 := div_ne_zero (mul_ne_zero Pωx Pnx) (mul_ne_zero Px Pnωx)
  have hu2 : U ^ 2 ≠ 1 := by
    intro h; apply hα
    have hinv : U⁻¹ = U := by
      rw [inv_eq_of_mul_eq_one_right]; linear_combination h
    rw [hαU, hinv]; linear_combination 4 * h
  have hR1 : R ^ 2 ≠ 1 := by
    intro h; apply hβ; rw [hβR, h]; norm_num
  have hR3 : R ^ 2 ≠ -3 := by
    intro h; apply hβ; rw [hβR, h]; norm_num
  obtain ⟨c1, c2⟩ := core hω hx0 hx hu2 hR1 hR3
  rw [hαU, hβR, hLe]
  exact ⟨c1, c2⟩


end MO256685

theorem OMA.solution : type_of% @OMA.S_mo_256685.main := MO256685.main_statement
