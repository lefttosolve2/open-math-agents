import OMAStatements.S_mo_111747

open Complex
open scoped BigOperators
namespace EhrhartInterpolation




noncomputable def char (z : ℂ) : ℂ := exp (z * (2 * Real.pi * I))

private theorem char_add (z w : ℂ) : char (z + w) = char z * char w := by
  rw [char, add_mul, exp_add, ← char, ← char]

private theorem char_nsmul (z : ℂ) (n : ℕ) : char (n * z) = char z ^ n := by
  unfold char
  rw [mul_assoc, exp_nat_mul]

private theorem char_eq_one_iff (z : ℂ) : char z = 1 ↔ ∃ n : ℤ, z = n := by
  rw [char, exp_eq_one_iff]
  have h : (2 * (Real.pi : ℂ) * I) ≠ 0 := by exact mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  exact exists_congr fun n => mul_left_inj' h

-- Normalized geometric kernel for interpolation on one residue class.
noncomputable def kernel (T : ℕ) (w : ℂ) : ℂ :=
  (∑ i ∈ Finset.range T, char ((i : ℂ) * (w / T))) / T

private theorem kernel_mul (T : ℕ) (w : ℂ) (hT : T ≠ 0) :
    kernel T w * (char (w / T) - 1) = (char w - 1) / T := by
  simp only [kernel, char_nsmul]
  rw [div_mul_eq_mul_div, geom_sum_mul, ← char_nsmul]
  rw [mul_div_cancel₀ _ (by exact_mod_cast hT)]

private theorem char_div_int_eq_one_iff {T : ℕ} (hT : T ≠ 0) (n : ℤ) :
    char ((n : ℂ) / T) = 1 ↔ (T : ℤ) ∣ n := by
  rw [char_eq_one_iff]
  have hT' : (T : ℂ) ≠ 0 := by exact_mod_cast hT
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have q := (div_eq_iff hT').mp hk
    rw [mul_comm] at q
    exact_mod_cast q
  · rintro ⟨k, rfl⟩
    refine ⟨k, (div_eq_iff hT').mpr ?_⟩
    push_cast
    ring

private theorem kernel_int {T : ℕ} (hT : T ≠ 0) (n : ℤ) :
    kernel T n = if (T : ℤ) ∣ n then 1 else 0 := by
  classical
  split_ifs with hd
  · rw [kernel]
    simp only [char_nsmul, (char_div_int_eq_one_iff hT n).mpr hd, one_pow, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_one]
    exact div_self (by exact_mod_cast hT)
  · have h := kernel_mul T n hT
    rw [(char_eq_one_iff n).mpr ⟨n, rfl⟩, sub_self, zero_div] at h
    exact (mul_eq_zero.mp h).resolve_right
      (sub_ne_zero.mpr (mt (char_div_int_eq_one_iff hT n).mp hd))

private lemma norm_char_ofReal (x : ℝ) : ‖char (x : ℂ)‖ = 1 := by
  rw [char, norm_exp]
  simp [mul_re, mul_im]

private lemma norm_char_le (z : ℂ) {R : ℝ} (hR : |z.im| ≤ R) :
    ‖char z‖ ≤ Real.exp (2 * Real.pi * R) := by
  rw [char, norm_exp]
  simp only [mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, re_ofNat, im_ofNat, mul_zero, zero_mul, sub_zero, add_zero, mul_one, zero_sub]
  have h : -z.im ≤ R := (neg_le_abs _).trans hR
  apply Real.exp_le_exp.mpr
  have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ 2 * Real.pi by positivity)
  linarith only [hh]

private lemma kernel_real_le {T : ℕ} (hT : T ≠ 0) (x : ℝ) :
    ‖kernel T (x : ℂ)‖ ≤ 1 := by
  have hT' : 0 < (T : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hT
  rw [kernel, norm_div, norm_natCast, div_le_iff₀ hT', one_mul]
  calc
    _ ≤ ∑ i ∈ Finset.range T, ‖char ((i : ℂ) * ((x : ℂ) / T))‖ := norm_sum_le _ _
    _ = _ := by
      simp only [← ofReal_natCast, ← ofReal_div, ← ofReal_mul, norm_char_ofReal,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]

private lemma norm_exp_sub_one_half {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    ‖z‖ / 2 ≤ ‖Complex.exp z - 1‖ := by
  have h₁ := Complex.norm_exp_sub_one_sub_id_le (show ‖z‖ ≤ 1 by linarith)
  have h₃ := norm_sub_le (Complex.exp z - 1) (Complex.exp z - 1 - z)
  rw [show Complex.exp z - 1 - (Complex.exp z - 1 - z) = z by ring] at h₃
  have h₄ := mul_le_mul_of_nonneg_left hz (norm_nonneg z)
  nlinarith only [h₁, h₃, h₄]

private lemma kernel_decay {T : ℕ} (hT : T ≠ 0) {z : ℂ} (hz : z ≠ 0)
    {R : ℝ} (hR : |z.im| ≤ R) (hsmall : 2 * Real.pi * ‖z‖ / T ≤ 1 / 2) :
    ‖kernel T z‖ ≤ (Real.exp (2 * Real.pi * R) + 1) / (Real.pi * ‖z‖) := by
  have hT' : 0 < (T : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hT
  have hpos : 0 < Real.pi * ‖z‖ := mul_pos Real.pi_pos (norm_pos_iff.mpr hz)
  have hnorm : ‖z / T * (2 * Real.pi * I)‖ = 2 * Real.pi * ‖z‖ / T := by
    simp only [norm_mul, norm_div, norm_natCast, norm_I, mul_one, norm_ofNat,
      norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    ring
  have hlow := norm_exp_sub_one_half (by rwa [hnorm] : ‖z / T * (2 * Real.pi * I)‖ ≤ 1 / 2)
  rw [hnorm] at hlow
  have hone := norm_sub_le (char z) (1 : ℂ)
  rw [norm_one] at hone
  have hchar := norm_char_le z hR
  have hkernel := congrArg norm (kernel_mul T z hT)
  simp only [norm_mul, norm_div, norm_natCast] at hkernel
  apply (le_div_iff₀ hpos).mpr
  have hlo : Real.pi * ‖z‖ / T ≤ ‖char (z / T) - 1‖ := by
    unfold char
    convert hlow using 1; ring
  apply (div_le_div_iff_of_pos_right hT').mp
  calc
    ‖kernel T z‖ * (Real.pi * ‖z‖) / T = ‖kernel T z‖ * (Real.pi * ‖z‖ / T) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hlo (norm_nonneg _)
    _ = ‖char z - 1‖ / T := hkernel
    _ ≤ _ := by gcongr; linarith only [hone, hchar]




open scoped BigOperators

private def period (i : ℕ) : ℕ := 16 * ((i + 1) * 2 ^ i)
private def center (i : ℕ) : ℤ := Equiv.intEquivNat.symm i

private lemma center_upper (i : ℕ) : (center i).natAbs ≤ i := by
  have hi : Equiv.intEquivNat (center i) = i := Equiv.apply_symm_apply _ _
  conv_rhs => rw [← hi]
  clear hi
  generalize center i = z
  cases z with
  | ofNat n => change n ≤ 2 * n; omega
  | negSucc n => change n + 1 ≤ 2 * n + 1; omega

private lemma center_lower (i : ℕ) : i ≤ 2 * (center i).natAbs := by
  have hi : Equiv.intEquivNat (center i) = i := Equiv.apply_symm_apply _ _
  conv_lhs => rw [← hi]
  clear hi
  generalize center i = z
  cases z with
  | ofNat n => change 2 * n ≤ 2 * n; omega
  | negSucc n => change 2 * n + 1 ≤ 2 * (n + 1); omega

private lemma alias_bound {i k : ℕ} (hne : i ≠ k)
    (hdvd : (period i : ℤ) ∣ center k - center i) :
    8 * ((i + 1) * 2 ^ i) ≤ k + 1 := by
  have hdz : center k - center i ≠ 0 :=
    sub_ne_zero.mpr (fun he => hne (Equiv.intEquivNat.symm.injective he.symm))
  have hdiv : period i ∣ (center k - center i).natAbs := by
    simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hdvd
  have hsmall := Nat.le_of_dvd (Int.natAbs_pos.mpr hdz) hdiv
  have hbig := Int.natAbs_sub_le (center k) (center i)
  have h₁ := center_upper i
  have h₂ := center_upper k
  have hw := Nat.le_mul_of_pos_right (i + 1) (show 0 < (2 : ℕ) ^ i by positivity)
  unfold period at hsmall
  omega

private lemma alias_earlier {i k : ℕ} (hne : i ≠ k)
    (hdvd : (period i : ℤ) ∣ center k - center i) : i < k := by
  have h := alias_bound hne hdvd
  have hw := Nat.le_mul_of_pos_right (i + 1) (show 0 < (2 : ℕ) ^ i by positivity)
  omega

-- Triangular correction for residues already used by earlier terms.
private noncomputable def coeff (a : ℕ → ℝ) (k : ℕ) : ℝ :=
  a k - ∑ i : Fin k, if (period i : ℤ) ∣ center k - center i then coeff a i else 0
termination_by k

private lemma coeff_sample (a : ℕ → ℝ) (k : ℕ) :
    (∑ i ∈ Finset.range (k + 1),
      if (period i : ℤ) ∣ center k - center i then coeff a i else 0) = a k := by
  rw [Finset.sum_range_succ, sub_self, if_pos (dvd_zero _)]
  have h := coeff.eq_1 a k
  rw [h]
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => 
    if (period i : ℤ) ∣ center k - center i then coeff a i else 0)]
  ring

private lemma alias_weight {i k d : ℕ} (hi : i < k)
    (hdvd : (period i : ℤ) ∣ center k - center i) :
    ((i : ℝ) + 1) ^ (d + 1) ≤ (1 / 2 : ℝ) ^ i * ((k : ℝ) + 1) ^ (d + 1) / 8 := by
  have h := alias_bound (ne_of_lt hi) hdvd
  have hab : (8 * 2 ^ i : ℝ) * ((i : ℝ) + 1) ≤ (k : ℝ) + 1 := by
    have hr : (8 : ℝ) * (((i : ℝ) + 1) * 2 ^ i) ≤ (k : ℝ) + 1 := by exact_mod_cast h
    linarith only [hr]
  have hab' : (i : ℝ) + 1 ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hi.le
  have hp := pow_le_pow_left₀ (by positivity : 0 ≤ (i : ℝ) + 1) hab' d
  have hm := mul_le_mul hp hab (by positivity) (by positivity)
  rw [pow_succ, pow_succ, div_pow, one_pow, div_mul_eq_mul_div, div_div]
  apply (le_div_iff₀ (by positivity)).mpr
  linarith only [hm]

private lemma geom_le_two (k : ℕ) : (∑ i ∈ Finset.range k, (1 / 2 : ℝ) ^ i) ≤ 2 := by
  rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
  have h : 0 ≤ (1 / 2 : ℝ) ^ k := by positivity
  have he : ((1 / 2 : ℝ) ^ k - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2) ^ k := by ring
  rw [he]
  linarith

private lemma coeff_bound (a : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C) (d : ℕ)
    (ha : ∀ i, |a i| ≤ C * ((i : ℝ) + 1) ^ (d + 1)) (k : ℕ) :
    |coeff a k| ≤ 2 * C * ((k : ℝ) + 1) ^ (d + 1) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rw [coeff.eq_1, Fin.sum_univ_eq_sum_range (fun i : ℕ =>
      if (period i : ℤ) ∣ center k - center i then coeff a i else 0)]
    let M := 2 * C * ((k : ℝ) + 1) ^ (d + 1) / 8
    have hM : 0 ≤ M := by unfold M; positivity
    have hsum : (∑ i ∈ Finset.range k,
        |if (period i : ℤ) ∣ center k - center i then coeff a i else 0|) ≤ 2 * M := by
      calc
        _ ≤ ∑ i ∈ Finset.range k, (1 / 2 : ℝ) ^ i * M := by
          apply Finset.sum_le_sum
          intro i hi
          have hil := Finset.mem_range.mp hi
          split_ifs with hd
          · apply (ih i hil).trans
            have hw := mul_le_mul_of_nonneg_left (alias_weight (d := d) hil hd)
              (by positivity : 0 ≤ 2 * C)
            unfold M
            linarith only [hw]
          · rw [abs_zero]
            positivity
        _ = (∑ i ∈ Finset.range k, (1 / 2 : ℝ) ^ i) * M := by rw [Finset.sum_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right (geom_le_two k) hM
    have hz : 0 ≤ C * ((k : ℝ) + 1) ^ (d + 1) := by positivity
    calc
      _ ≤ |a k| + |∑ i ∈ Finset.range k,
          if (period i : ℤ) ∣ center k - center i then coeff a i else 0| := abs_sub _ _
      _ ≤ |a k| + 2 * M := add_le_add_right ((Finset.abs_sum_le_sum_abs _ _).trans hsum) _
      _ ≤ _ := by
        have hk := ha k
        unfold M
        linarith only [hk, hz]



private lemma period_pos (i : ℕ) : 0 < period i := by unfold period; positivity

-- Move each kernel to frequencies that tend to infinity with its index.
noncomputable def atom (i : ℕ) (z : ℂ) : ℂ :=
  (char (3 * (z - center i)) * kernel (period i) (z - center i)) ^ (i + 1)

private lemma atom_sample (i k : ℕ) :
    atom i (center k) = if (period i : ℤ) ∣ center k - center i then 1 else 0 := by
  have h₁ : (center k : ℂ) - center i = ((center k - center i : ℤ) : ℂ) := by push_cast; rfl
  have h₂ : char (3 * ((center k - center i : ℤ) : ℂ)) = 1 := by
    rw [char_eq_one_iff]
    exact ⟨3 * (center k - center i), by push_cast; rfl⟩
  rw [atom, h₁, h₂, one_mul, kernel_int (period_pos i).ne']
  split_ifs <;> simp

private lemma atom_real_le (i : ℕ) (x : ℝ) : ‖atom i (x : ℂ)‖ ≤ 1 := by
  have hx : (x : ℂ) - center i = ((x - (center i : ℝ) : ℝ) : ℂ) := by push_cast; rfl
  rw [atom, hx, ← ofReal_ofNat, ← ofReal_mul, norm_pow, norm_mul, norm_char_ofReal, one_mul]
  exact pow_le_one₀ (norm_nonneg _) (kernel_real_le (period_pos i).ne' _)

private lemma differentiable_atom (i : ℕ) : Differentiable ℂ (atom i) := by
  unfold atom kernel char
  fun_prop (disch := positivity)

private noncomputable def stripConstant (R : ℝ) : ℝ :=
  4 * (Real.exp (2 * Real.pi * R) + 1) * Real.exp (2 * Real.pi * (3 * R)) / Real.pi

private lemma atom_tail {i : ℕ} (hi : 1 ≤ i) {R : ℝ} {z : ℂ}
    (hz : ‖z‖ ≤ i / 4) (hR : |z.im| ≤ R) :
    ‖atom i z‖ ≤ (stripConstant R / i) ^ (i + 1) := by
  have hpi := Real.pi_lt_four
  have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have h0 : 0 < (i : ℝ) := by linarith
  have hnat : ‖(center i : ℂ)‖ = ((center i).natAbs : ℝ) := by
    rw [norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  let w := z - (center i : ℂ)
  have hw₀ : |w.im| ≤ R := by simpa [w, sub_im] using hR
  have hw₁ : (i : ℝ) / 4 ≤ ‖w‖ := by
    have h := norm_sub_le z w
    have he : z - w = (center i : ℂ) := by simp [w]
    rw [he, hnat] at h
    have hh : (i : ℝ) ≤ 2 * ((center i).natAbs : ℝ) := by exact_mod_cast center_lower i
    linarith only [h, hh, hz]
  have hw₂ : ‖w‖ ≤ 5 * (i : ℝ) / 4 := by
    have h := norm_sub_le z (center i : ℂ)
    rw [hnat] at h
    have hh : ((center i).natAbs : ℝ) ≤ i := by exact_mod_cast center_upper i
    unfold w
    linarith only [h, hh, hz]
  have hw : w ≠ 0 := by
    intro he
    rw [he, norm_zero] at hw₁
    linarith
  have ht : (32 : ℝ) * ((i : ℝ) + 1) ≤ period i := by
    have hp : 2 ≤ (2 : ℕ) ^ i := by
      simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hi
    have hh : 32 * (i + 1) ≤ period i := by
      unfold period
      nlinarith only [Nat.mul_le_mul_left (i + 1) hp]
    exact_mod_cast hh
  have hsmall : 2 * Real.pi * ‖w‖ / period i ≤ 1 / 2 := by
    have ht' : 0 < (period i : ℝ) := by exact_mod_cast period_pos i
    apply (div_le_iff₀ ht').mpr
    have h₁ := mul_le_mul_of_nonneg_right hpi.le (norm_nonneg w)
    linarith only [ht, h₁, hw₂, hi']
  have hphase : |(3 * w).im| ≤ 3 * R := by
    have he : (3 * w).im = 3 * w.im := by simp [mul_im]
    rw [he, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
    gcongr
  have hk := kernel_decay (period_pos i).ne' hw hw₀ hsmall
  have hp := norm_char_le _ hphase
  have hbase : ‖char (3 * w) * kernel (period i) w‖ ≤ stripConstant R / i := by
    rw [norm_mul]
    refine (mul_le_mul hp hk (norm_nonneg _) (by positivity)).trans ?_
    have hd : Real.pi * ((i : ℝ) / 4) ≤ Real.pi * ‖w‖ := by gcongr
    have hdiv := div_le_div_of_nonneg_left
      (show 0 ≤ Real.exp (2 * Real.pi * R) + 1 by positivity)
      (show 0 < Real.pi * ((i : ℝ) / 4) by positivity) hd
    refine (mul_le_mul_of_nonneg_left hdiv (by positivity : 0 ≤ Real.exp _)).trans_eq ?_
    unfold stripConstant
    ring
  rw [atom, norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hbase _

private noncomputable def term (a : ℕ → ℝ) (i : ℕ) (z : ℂ) : ℂ :=
  coeff a i * atom i z

private noncomputable def interp (a : ℕ → ℝ) (z : ℂ) : ℂ := ∑' i, term a i z

private lemma summable_majorant (C : ℝ) (d : ℕ) :
    Summable (fun i : ℕ => 2 * C * ((i : ℝ) + 1) ^ (d + 1) * (1 / 2 : ℝ) ^ (i + 1)) := by
  have hs := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) (d + 1)
    (r := 1 / 2) (by norm_num)
  have h := (summable_nat_add_iff 1).mpr (hs.mul_left (2 * C))
  simpa only [Nat.cast_add, Nat.cast_one, mul_assoc] using h

private lemma term_tail {a : ℕ → ℝ} {C : ℝ} {d : ℕ} (hC : 0 ≤ C)
    (ha : ∀ i, |a i| ≤ C * ((i : ℝ) + 1) ^ (d + 1)) {i : ℕ} (hi : 1 ≤ i)
    {z : ℂ} {R : ℝ} (hz : ‖z‖ ≤ i / 4) (hR : |z.im| ≤ R) (hlarge : 2 * stripConstant R ≤ i) :
    ‖term a i z‖ ≤ 2 * C * ((i : ℝ) + 1) ^ (d + 1) * (1 / 2 : ℝ) ^ (i + 1) := by
  have hi' : 0 < (i : ℝ) := by exact_mod_cast hi
  have hhalf : stripConstant R / i ≤ 1 / 2 := by
    apply (div_le_iff₀ hi').mpr
    linarith only [hlarge]
  have hh := (atom_tail hi hz hR).trans
    (pow_le_pow_left₀ (by unfold stripConstant; positivity) hhalf _)
  rw [term, norm_mul, norm_real, Real.norm_eq_abs]
  exact mul_le_mul (coeff_bound a C hC d ha i) hh (norm_nonneg _) (by positivity)

-- Complex normal convergence gives smoothness on the real line.
private lemma uniform_majorant {a : ℕ → ℝ} {C : ℝ} {d : ℕ} (hC : 0 ≤ C)
    (ha : ∀ i, |a i| ≤ C * ((i : ℝ) + 1) ^ (d + 1)) (R : ℝ) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ i, ∀ z ∈ Metric.closedBall (0 : ℂ) R, ‖term a i z‖ ≤ u i := by
  classical
  let g := fun i : ℕ => 2 * C * ((i : ℝ) + 1) ^ (d + 1) * (1 / 2 : ℝ) ^ (i + 1)
  obtain ⟨N, hN⟩ := exists_nat_ge (max (4 * R) (2 * stripConstant R))
  have hsmall : ∀ i, ∃ c : ℝ, ∀ z ∈ Metric.closedBall (0 : ℂ) R, ‖term a i z‖ ≤ c := by
    intro i
    have hc := (differentiable_atom i).continuous
    exact (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
      ((continuous_const.mul hc).continuousOn (f := term a i))
  choose B hB using hsmall
  refine ⟨fun i => if i ≤ N then B i else g i, (summable_majorant C d).congr_cofinite ?_, ?_⟩
  · rw [Nat.cofinite_eq_atTop]
    filter_upwards [Filter.eventually_ge_atTop (N + 1)] with i hi
    simp [g, if_neg (show ¬ i ≤ N by omega)]
  · intro i z hz
    dsimp only
    split_ifs with hi
    · exact hB i z hz
    · have hiN : (N : ℝ) ≤ i := by exact_mod_cast (show N ≤ i by omega)
      have hR₁ := (le_max_left (4 * R) (2 * stripConstant R)).trans (hN.trans hiN)
      have hR₂ := (le_max_right (4 * R) (2 * stripConstant R)).trans (hN.trans hiN)
      rw [Metric.mem_closedBall, dist_zero_right] at hz
      exact term_tail hC ha (by omega) (by linarith only [hR₁, hz])
        ((Complex.abs_im_le_norm z).trans hz) hR₂

private lemma summable_term_norm {a : ℕ → ℝ} {C : ℝ} {d : ℕ} (hC : 0 ≤ C)
    (ha : ∀ i, |a i| ≤ C * ((i : ℝ) + 1) ^ (d + 1)) (z : ℂ) :
    Summable (fun i => ‖term a i z‖) := by
  obtain ⟨u, hu, h⟩ := uniform_majorant hC ha ‖z‖
  apply hu.of_norm_bounded
  intro i
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact h i z (by simp [Metric.mem_closedBall])

private lemma differentiable_interp {a : ℕ → ℝ} {C : ℝ} {d : ℕ} (hC : 0 ≤ C)
    (ha : ∀ i, |a i| ≤ C * ((i : ℝ) + 1) ^ (d + 1)) : Differentiable ℂ (interp a) := by
  intro z
  let R := ‖z‖ + 1
  obtain ⟨u, hu, h⟩ := uniform_majorant hC ha R
  have hd : DifferentiableOn ℂ (interp a) (Metric.ball (0 : ℂ) R) :=
    Complex.differentiableOn_tsum_of_summable_norm hu
      (fun i => ((differentiable_const _).mul (differentiable_atom i)).differentiableOn)
      Metric.isOpen_ball (fun i w hw => h i w (Metric.ball_subset_closedBall hw))
  exact hd.differentiableAt (Metric.isOpen_ball.mem_nhds (by simp [R, Metric.mem_ball]))

private lemma interp_sample (a : ℕ → ℝ) (k : ℕ) : interp a (center k) = a k := by
  unfold interp
  rw [tsum_eq_sum (s := Finset.range (k + 1))]
  · calc
      _ = ((∑ i ∈ Finset.range (k + 1),
          if (period i : ℤ) ∣ center k - center i then coeff a i else 0 : ℝ) : ℂ) := by
        rw [ofReal_sum]
        apply Finset.sum_congr rfl
        intro i hi
        simp only [term, atom_sample]
        split_ifs <;> simp
      _ = a k := by rw [coeff_sample]
  · intro i hi
    have hki : k < i := by simpa [Finset.mem_range, Nat.not_lt, Nat.succ_le_iff] using hi
    have hd : ¬ (period i : ℤ) ∣ center k - center i := fun h =>
      (not_lt_of_ge hki.le) (alias_earlier (ne_of_gt hki) h)
    simp [term, atom_sample, hd]
-- On the real line the large-index tails admit a summable polynomial bound.
private noncomputable def weight (C : ℝ) (d : ℕ) (i : ℕ) : ℝ :=
  (2 * C * (1 + max 4 (2 * stripConstant 0)) ^ (d + 3)) * (((i : ℝ) + 1) ^ 2)⁻¹ +
    2 * C * ((i : ℝ) + 1) ^ (d + 1) * (1 / 2 : ℝ) ^ (i + 1)

private lemma summable_weight (C : ℝ) (d : ℕ) : Summable (weight C d) := by
  have h := (Real.summable_nat_pow_inv (p := 2)).mpr (by decide)
  have h' : Summable (fun i : ℕ => (((i : ℝ) + 1) ^ 2)⁻¹) := by
    simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr h
  exact (h'.mul_left _).add (summable_majorant C d)

private lemma term_global_bound {a : ℕ → ℝ} {C : ℝ} {d : ℕ} (hC : 0 ≤ C)
    (ha : ∀ i, |a i| ≤ C * ((i : ℝ) + 1) ^ (d + 1)) (i : ℕ) (x : ℝ) :
    ‖term a i (x : ℂ)‖ ≤ weight C d i * (1 + |x|) ^ (d + 3) := by
  let B := max 4 (2 * stripConstant 0)
  let G := 2 * C * ((i : ℝ) + 1) ^ (d + 1) * (1 / 2 : ℝ) ^ (i + 1)
  have hG : 0 ≤ G := by unfold G; positivity
  have hB : (4 : ℝ) ≤ B := le_max_left _ _
  have hp : 1 ≤ (1 + |x|) ^ (d + 3) := one_le_pow₀ (by linarith [abs_nonneg x])
  by_cases hi : (i : ℝ) ≤ B * (1 + |x|)
  · have hI : (i : ℝ) + 1 ≤ (1 + B) * (1 + |x|) := by
      nlinarith only [hi, abs_nonneg x]
    have hn : ‖term a i (x : ℂ)‖ ≤ 2 * C * ((i : ℝ) + 1) ^ (d + 1) := by
      rw [term, norm_mul, norm_real, Real.norm_eq_abs, ← mul_one (2 * C * _)]
      exact mul_le_mul (coeff_bound a C hC d ha _) (atom_real_le _ _) (norm_nonneg _) (by positivity)
    have hmul := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (show 0 ≤ (i : ℝ) + 1 by positivity) hI (d + 3))
      (show 0 ≤ 2 * C by positivity)
    have hdiv : 2 * C * ((i : ℝ) + 1) ^ (d + 1) ≤
        (2 * C * (1 + B) ^ (d + 3) * (((i : ℝ) + 1) ^ 2)⁻¹) *
          (1 + |x|) ^ (d + 3) := by
      have hpos : (0 : ℝ) < ((i : ℝ) + 1) ^ 2 := by positivity
      simp only [← div_eq_mul_inv]
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ hpos).mpr
      have he : ((i : ℝ) + 1) ^ (d + 3) = ((i : ℝ) + 1) ^ (d + 1) * ((i : ℝ) + 1) ^ 2 := by
        rw [← pow_add]
      rw [he] at hmul
      rw [mul_pow] at hmul
      calc
        _ = 2 * C * (((i : ℝ) + 1) ^ (d + 1) * ((i : ℝ) + 1) ^ 2) := by ring
        _ ≤ 2 * C * ((1 + B) ^ (d + 3) * (1 + |x|) ^ (d + 3)) := hmul
        _ = _ := by ring
    refine hn.trans (hdiv.trans ?_)
    unfold weight
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact le_add_of_nonneg_right hG
  · have hi' : B * (1 + |x|) < (i : ℝ) := lt_of_not_ge hi
    have hx : 4 * |x| ≤ (i : ℝ) := by
      nlinarith only [hi', hB, abs_nonneg x,
        mul_nonneg (sub_nonneg.mpr hB) (abs_nonneg x)]
    have hlarge : 2 * stripConstant 0 ≤ (i : ℝ) := by
      have h := le_max_right 4 (2 * stripConstant 0)
      change 2 * stripConstant 0 ≤ B at h
      nlinarith only [h, hB, abs_nonneg x, hi', mul_nonneg (show 0 ≤ B by linarith) (abs_nonneg x)]
    have hip : 1 ≤ i := by
      have h : 0 < (i : ℝ) := by
        nlinarith only [hi', hB, mul_nonneg (show 0 ≤ B by linarith) (abs_nonneg x)]
      exact Nat.succ_le_of_lt (by exact_mod_cast h)
    have h := term_tail hC ha hip (z := (x : ℂ)) (R := 0)
      (by rw [norm_real, Real.norm_eq_abs]; linarith only [hx]) (by simp) hlarge
    refine h.trans ?_
    have hG' : G ≤ weight C d i := by
      unfold weight
      apply le_add_of_nonneg_left
      have hB' : 0 ≤ 1 + B := by linarith
      change 0 ≤ 2 * C * (1 + B) ^ (d + 3) * _
      positivity
    exact (le_mul_of_one_le_right hG hp).trans (mul_le_mul_of_nonneg_right hG' (by positivity))


open scoped FourierTransform SchwartzMap ContDiff
open MeasureTheory Filter Set

-- Each atom is a finite linear combination of characters.
private abbrev AtomIndex (i : ℕ) := Fin (i + 1) → Fin (period i)

private noncomputable def freq (i : ℕ) (j : AtomIndex i) : ℝ :=
  ∑ k, (3 + ((j k : ℕ) : ℝ) / period i)

private lemma freq_lower (i : ℕ) (j : AtomIndex i) : 3 * ((i : ℝ) + 1) ≤ freq i j := by
  unfold freq
  calc
    _ = ∑ _k : Fin (i + 1), (3 : ℝ) := by simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro k hk
      exact le_add_of_nonneg_right (by positivity)

private lemma char_sum {α : Type} (s : Finset α) (f : α → ℂ) :
    char (∑ i ∈ s, f i) = ∏ i ∈ s, char (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [char]
  | insert j s hj ih => simp [hj, char_add, ih]

private lemma atomic_expansion (i : ℕ) (z : ℂ) : atom i z =
    ∑ j : AtomIndex i, ((period i : ℂ)⁻¹) ^ (i + 1) * char ((freq i j : ℂ) * (z - center i)) := by
  classical
  let w := z - (center i : ℂ)
  have hf : char (3 * w) * kernel (period i) w =
      ∑ j : Fin (period i), ((period i : ℂ)⁻¹) * char ((3 + ((j : ℕ) : ℂ) / period i) * w) := by
    unfold kernel
    rw [← Fin.sum_univ_eq_sum_range (fun j : ℕ => char ((j : ℂ) * (w / period i)))]
    simp only [div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    have he : (3 + ((j : ℕ) : ℂ) * (period i : ℂ)⁻¹) * w =
        3 * w + (j : ℕ) * (w * (period i : ℂ)⁻¹) := by ring
    rw [he, char_add]
    ring
  change (char (3 * w) * kernel (period i) w) ^ (i + 1) = _
  rw [hf, Fintype.sum_pow]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  unfold freq
  simp only [ofReal_sum, ofReal_add, ofReal_ofNat, ofReal_div, ofReal_natCast,
    Finset.sum_mul, char_sum, w]

private noncomputable def freqSet (i : ℕ) : Set ℝ :=
  Set.range (freq i) ∪ Set.range (fun j : AtomIndex i => -freq i j)

private lemma freqSet_finite (i : ℕ) : (freqSet i).Finite :=
  (Set.finite_range _).union (Set.finite_range _)

private lemma freqSet_lower {i : ℕ} {x : ℝ} (hx : x ∈ freqSet i) :
    3 * ((i : ℝ) + 1) ≤ |x| := by
  rcases hx with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · exact (freq_lower i j).trans (le_abs_self _)
  · rw [abs_neg]
    exact (freq_lower i j).trans (le_abs_self _)

-- Each bounded interval meets the spectra of only finitely many atoms.
private lemma freqSet_closed : IsClosed (⋃ i, freqSet i) := by
  apply LocallyFinite.isClosed_iUnion _ (fun i => (freqSet_finite i).isClosed)
  intro x
  refine ⟨Metric.ball x 1, Metric.ball_mem_nhds x one_pos, ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_ge (|x| + 1)
  apply (Set.finite_le_nat N).subset
  rintro i ⟨y, hy, hyi⟩
  have h := freqSet_lower hy
  rw [Metric.mem_ball, Real.dist_eq] at hyi
  have hab := abs_sub_abs_le_abs_sub y x
  have hix : (i : ℝ) ≤ (N : ℝ) := by linarith only [h, hyi, hab, hN]
  exact_mod_cast hix

private lemma integral_char_fourier (g : 𝓢(ℝ, ℂ)) (y : ℝ) :
    (∫ x : ℝ, char ((y : ℂ) * x) * (𝓕 g) x) = g y := by
  have h := congrArg (fun f : 𝓢(ℝ, ℂ) => f y) (FourierTransform.fourierInv_fourier_eq (E := 𝓢(ℝ, ℂ)) (F := 𝓢(ℝ, ℂ)) g)
  rw [SchwartzMap.fourierInv_apply_eq] at h
  change (𝓕 (𝓕 g)) (-y) = g y at h
  rw [SchwartzMap.fourier_coe, Real.fourier_eq] at h
  rw [← h]
  apply integral_congr_ae
  filter_upwards with x
  unfold char
  simp only [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, Real.inner_apply, mul_neg, neg_neg, ofReal_mul]
  congr 1
  push_cast
  ring_nf
private noncomputable def amplit (a : ℕ → ℝ) (i : ℕ) (j : AtomIndex i) : ℂ :=
  (coeff a i : ℂ) * ((period i : ℂ)⁻¹) ^ (i + 1) * char ((freq i j : ℂ) * (-(center i : ℂ)))

private lemma term_expansion (a : ℕ → ℝ) (i : ℕ) (x : ℝ) : term a i (x : ℂ) =
    ∑ j : AtomIndex i, amplit a i j * char ((freq i j : ℂ) * x) := by
  rw [term, atomic_expansion, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [show (freq i j : ℂ) * ((x : ℂ) - center i) =
    (freq i j : ℂ) * (-(center i : ℂ)) + (freq i j : ℂ) * x by ring, char_add, amplit]
  ring

private lemma star_char (x : ℝ) : (starRingEnd ℂ) (char (x : ℂ)) = char ((-x : ℝ) : ℂ) := by
  unfold char
  simp only [← Complex.exp_conj, map_mul, map_ofNat, conj_ofReal, conj_I, ofReal_neg]
  congr 1
  ring

private lemma one_freq_integrable (g : 𝓢(ℝ, ℂ)) (y : ℝ) (c : ℂ) :
    Integrable (fun x : ℝ => c * char ((y : ℂ) * x) * (𝓕 g) x) := by
  apply (SchwartzMap.integrable (𝓕 g)).bdd_mul (c := ‖c‖)
  · apply Continuous.aestronglyMeasurable
    unfold char
    fun_prop
  · filter_upwards with x
    rw [norm_mul, ← ofReal_mul, norm_char_ofReal, mul_one]

private lemma sum_freq_integral {ι : Type} [Fintype ι] (g : 𝓢(ℝ, ℂ)) (u : ι → ℝ) (c : ι → ℂ)
    (h : ∀ j, g (u j) = 0) :
    (∫ x : ℝ, (∑ j, c j * char ((u j : ℂ) * x)) * (𝓕 g) x) = 0 := by
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum _ (fun j _ => one_freq_integrable g (u j) (c j))]
  apply Finset.sum_eq_zero
  intro j hj
  simp_rw [mul_assoc, integral_const_mul, integral_char_fourier, h, mul_zero]

private noncomputable def realTerm (a : ℕ → ℝ) (i : ℕ) (x : ℝ) : ℂ := (term a i (x : ℂ)).re

private lemma realTerm_integral_zero (a : ℕ → ℝ) (g : 𝓢(ℝ, ℂ))
    (h : ∀ y ∈ ⋃ i, freqSet i, g y = 0) (i : ℕ) :
    (∫ x : ℝ, realTerm a i x * (𝓕 g) x) = 0 := by
  let f₁ : ℝ → ℂ := fun x => ∑ j : AtomIndex i, amplit a i j * char ((freq i j : ℂ) * x)
  let f₂ : ℝ → ℂ := fun x => ∑ j : AtomIndex i,
    (starRingEnd ℂ) (amplit a i j) * char (((-freq i j : ℝ) : ℂ) * x)
  have h₁ : (∫ x, f₁ x * (𝓕 g) x) = 0 :=
    sum_freq_integral g (freq i) (amplit a i)
      (fun j => h _ (Set.mem_iUnion.mpr ⟨i, Or.inl ⟨j, rfl⟩⟩))
  have h₂ : (∫ x, f₂ x * (𝓕 g) x) = 0 :=
    sum_freq_integral g (fun j => -freq i j) (fun j => (starRingEnd ℂ) (amplit a i j))
      (fun j => h _ (Set.mem_iUnion.mpr ⟨i, Or.inr ⟨j, rfl⟩⟩))
  have hI (u : AtomIndex i → ℝ) (c : AtomIndex i → ℂ) :
      Integrable (fun x : ℝ => (∑ j, c j * char ((u j : ℂ) * x)) * (𝓕 g) x) := by
    simp_rw [Finset.sum_mul]
    exact integrable_finsetSum _ (fun j _ => one_freq_integrable g (u j) (c j))
  have hterm (x : ℝ) : realTerm a i x = (2 : ℂ)⁻¹ * (f₁ x + f₂ x) := by
    have he₁ : term a i (x : ℂ) = f₁ x := term_expansion _ _ _
    have he₂ : (starRingEnd ℂ) (term a i (x : ℂ)) = f₂ x := by
      rw [he₁]
      simp only [f₁, f₂, map_sum, map_mul, ← ofReal_mul, star_char, neg_mul]
    rw [← he₁, ← he₂, add_conj, ofReal_mul]
    norm_num [realTerm]
    ring
  simp only [hterm, mul_assoc, integral_const_mul, add_mul]
  rw [integral_add (hI _ _) (hI _ _), h₁, h₂, add_zero, mul_zero]
private noncomputable def realInterp (a : ℕ → ℝ) (x : ℝ) : ℝ := (interp a (x : ℂ)).re

private lemma realInterp_smooth {a : ℕ → ℝ} {C : ℝ} {d : ℕ} (hC : 0 ≤ C)
    (ha : ∀ i, |a i| ≤ C * ((i : ℝ) + 1) ^ (d + 1)) : ContDiff ℝ ∞ (realInterp a) := by
  have h := ((differentiable_interp hC ha).contDiff (n := ∞)).restrict_scalars ℝ
  exact reCLM.contDiff.comp (h.comp ofRealCLM.contDiff)

private lemma realInterp_sum {a : ℕ → ℝ} {C : ℝ} {d : ℕ} (hC : 0 ≤ C)
    (ha : ∀ i, |a i| ≤ C * ((i : ℝ) + 1) ^ (d + 1)) (x : ℝ) :
    (realInterp a x : ℂ) = ∑' i, realTerm a i x :=
  (ofRealCLM.comp reCLM).map_tsum ((summable_term_norm hC ha (x : ℂ)).of_norm)

private lemma realInterp_grows {a : ℕ → ℝ} {C : ℝ} {d : ℕ} (hC : 0 ≤ C)
    (ha : ∀ i, |a i| ≤ C * ((i : ℝ) + 1) ^ (d + 1)) (x : ℝ) :
    |realInterp a x| ≤ (∑' i, weight C d i) * (1 + |x|) ^ (d + 3) := by
  have hs := summable_term_norm hC ha (x : ℂ)
  exact (abs_re_le_norm _).trans ((norm_tsum_le_tsum_norm hs).trans (by
    rw [← tsum_mul_right]
    exact hs.tsum_le_tsum (fun i => term_global_bound hC ha i x)
      ((summable_weight C d).mul_right _)))

private noncomputable def poly (n : ℕ) (x : ℝ) : ℂ := ((1 + x ^ 2 : ℝ) : ℂ) ^ n

private lemma poly_temperate (n : ℕ) : (poly n).HasTemperateGrowth := by
  unfold poly
  fun_prop

private lemma one_add_abs_pow_le (n : ℕ) (x : ℝ) :
    (1 + |x|) ^ n ≤ (2 : ℝ) ^ n * ‖poly n x‖ := by
  have hx : 1 + |x| ≤ 2 * (1 + x ^ 2) := by
    nlinarith [sq_nonneg (|x| - 1), sq_abs x]
  have h := pow_le_pow_left₀ (show 0 ≤ 1 + |x| by positivity) hx n
  rw [poly, norm_pow, norm_real, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ 1 + x ^ 2 by positivity)]
  simpa only [mul_pow] using h

private lemma weighted_integrable (g : 𝓢(ℝ, ℂ)) (n : ℕ) :
    Integrable (fun x : ℝ => (1 + |x|) ^ n * ‖g x‖) := by
  have h := (((SchwartzMap.smulLeftCLM ℂ (poly n)) g).integrable (μ := volume)).norm.const_mul ((2 : ℝ) ^ n)
  apply h.mono'
  · fun_prop
  · filter_upwards with x
    rw [Real.norm_of_nonneg (by positivity),
      SchwartzMap.smulLeftCLM_apply_apply (poly_temperate n), norm_smul]
    have h := mul_le_mul_of_nonneg_right (one_add_abs_pow_le n x) (norm_nonneg (g x))
    exact h.trans_eq (by ring)

-- The summable majorant allows Fourier pairing term by term.
private lemma realInterp_annihilate {a : ℕ → ℝ} {C : ℝ} {d : ℕ} (hC : 0 ≤ C)
    (ha : ∀ i, |a i| ≤ C * ((i : ℝ) + 1) ^ (d + 1)) (g : 𝓢(ℝ, ℂ))
    (hg : ∀ y ∈ ⋃ i, freqSet i, g y = 0) :
    (∫ x : ℝ, (realInterp a x : ℂ) * (𝓕 g) x) = 0 := by
  let G := fun x : ℝ => (1 + |x|) ^ (d + 3) * ‖(𝓕 g) x‖
  have hG := weighted_integrable (𝓕 g) (d + 3)
  let F := fun i x => realTerm a i x * (𝓕 g) x
  have hbound (i : ℕ) (x : ℝ) : ‖F i x‖ ≤ weight C d i * G x := by
    unfold F G
    rw [norm_mul, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact ((by simpa [realTerm, norm_real, Real.norm_eq_abs] using
      abs_re_le_norm (term a i (x : ℂ))) : ‖realTerm a i x‖ ≤ ‖term a i (x : ℂ)‖).trans
      (term_global_bound hC ha i x)
  have hFi (i : ℕ) : Integrable (F i) := by
    apply (hG.const_mul (weight C d i)).mono'
    · have ht : Continuous (fun x : ℝ => term a i (x : ℂ)) :=
        (continuous_const.mul (differentiable_atom i).continuous).comp continuous_ofReal
      have hb : Continuous (fun x : ℝ => realTerm a i x) :=
        continuous_ofReal.comp (continuous_re.comp ht)
      exact (hb.mul (SchwartzMap.continuous (𝓕 g))).aestronglyMeasurable
    · filter_upwards with x
      exact hbound i x
  have hs : Summable (fun i => ∫ x, ‖F i x‖) := by
    refine ((summable_weight C d).mul_right (∫ x, G x)).of_norm_bounded ?_
    intro i
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _)), ← integral_const_mul]
    exact integral_mono (hFi i).norm (hG.const_mul _) (hbound i)
  simp_rw [realInterp_sum hC ha, ← tsum_mul_right]
  change (∫ x : ℝ, ∑' i, F i x) = 0
  rw [← integral_tsum_of_summable_integral_norm hFi hs]
  simp [F, realTerm_integral_zero a g hg]
-- Divide by a polynomial to obtain a bounded function defining a distribution.
private lemma regular_distribution {f : ℝ → ℝ} (hf : Continuous f) {C : ℝ} (hC : 0 ≤ C)
    (n : ℕ) (hb : ∀ x, |f x| ≤ C * (1 + |x|) ^ n) :
    ∃ F : 𝓢'(ℝ, ℂ), ∀ g : 𝓢(ℝ, ℂ), F g = ∫ x : ℝ, (f x : ℂ) * g x := by
  have hn (x : ℝ) : poly n x ≠ 0 := by
    unfold poly
    exact pow_ne_zero _ (ofReal_ne_zero.mpr (by positivity))
  let b := fun x : ℝ => (f x : ℂ) / poly n x
  have hbm : MemLp b ⊤ volume := by
    apply memLp_top_of_bound (C := C * (2 : ℝ) ^ n)
    · exact ((continuous_ofReal.comp hf).div (poly_temperate n).1.continuous hn).aestronglyMeasurable
    · filter_upwards with x
      unfold b
      rw [norm_div, norm_real, Real.norm_eq_abs]
      apply (div_le_iff₀ (norm_pos_iff.mpr (hn x))).mpr
      exact (hb x).trans (by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (one_add_abs_pow_le n x) hC)
  refine ⟨TemperedDistribution.smulLeftCLM ℂ (poly n) (Lp.toTemperedDistribution (hbm.toLp b)), ?_⟩
  intro g
  rw [TemperedDistribution.smulLeftCLM_apply_apply, Lp.toTemperedDistribution_apply]
  apply integral_congr_ae
  filter_upwards [hbm.coeFn_toLp] with x hx
  rw [hx, SchwartzMap.smulLeftCLM_apply_apply (poly_temperate n), smul_eq_mul, smul_eq_mul]
  dsimp [b]
  field_simp [hn x]

private lemma realInterp_exists {a : ℕ → ℝ} {C : ℝ} {d : ℕ} (hC : 0 ≤ C)
    (ha : ∀ i, |a i| ≤ C * ((i : ℝ) + 1) ^ (d + 1)) :
    ∃ L : ℝ → ℝ, (∀ i, L (center i) = a i) ∧ ContDiff ℝ ∞ L ∧
      ∃ F : 𝓢'(ℝ, ℂ), (∀ g : 𝓢(ℝ, ℂ), F g = ∫ x : ℝ, (L x : ℂ) * g x) ∧
        ∃ S : Set ℝ, IsClosed S ∧ S.Countable ∧
          ∀ g : 𝓢(ℝ, ℂ), Disjoint (tsupport g) S → (𝓕 F) g = 0 := by
  let L := realInterp a
  have hL : ContDiff ℝ ∞ L := realInterp_smooth hC ha
  have hC' : 0 ≤ ∑' i, weight C d i := by
    apply tsum_nonneg
    intro i
    unfold weight
    have h : 0 ≤ max 4 (2 * stripConstant 0) := le_max_of_le_left (by norm_num)
    positivity
  obtain ⟨F, hF⟩ := regular_distribution hL.continuous hC' (d + 3) (realInterp_grows hC ha)
  refine ⟨L, ?_, hL, F, hF, ⋃ i, freqSet i, freqSet_closed,
    Set.countable_iUnion (fun i => (freqSet_finite i).countable), ?_⟩
  · intro i
    unfold L realInterp
    rw [ofReal_intCast, interp_sample, ofReal_re]
  · intro g hg
    rw [TemperedDistribution.fourier_apply, hF]
    apply realInterp_annihilate hC ha
    intro y hy
    by_contra hn
    exact Set.disjoint_left.mp hg (subset_tsupport _ hn) hy


open scoped Pointwise

-- Bound the polytope samples by the cardinality of an integer box.
private theorem count_le_box {d : ℕ} (P : Set (Fin d → ℝ)) (m : ℕ)
    (h : ∀ x ∈ P, ‖x‖ ≤ m) : OMA.S_mo_111747.latticeCount P ≤ (2 * m + 1) ^ d := by
  classical
  let B := Finset.Icc (-(m : ℤ)) (m : ℤ)
  let boxMap : (Fin d → B) → (Fin d → ℤ) := fun z i => (z i : ℤ)
  have hf : Function.Injective boxMap := by
    intro x y hxy
    funext i
    exact Subtype.ext (congrFun hxy i)
  have hs : {z : Fin d → ℤ | (fun i => (z i : ℝ)) ∈ P} ⊆ range boxMap := by
    intro z hz
    have hzB (i : Fin d) : z i ∈ B := by
      have hu := (norm_le_pi_norm (fun k => (z k : ℝ)) i).trans (h _ hz)
      rw [Real.norm_eq_abs] at hu
      obtain ⟨hl, hr⟩ := abs_le.mp hu
      exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hl, by exact_mod_cast hr⟩
    exact ⟨fun i => ⟨z i, hzB i⟩, rfl⟩
  have hcard : B.card = 2 * m + 1 := by
    rw [Int.card_Icc]
    have he : (m : ℤ) + 1 - (-(m : ℤ)) = ((2 * m + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [he, Int.toNat_natCast]
  calc
    _ ≤ (range boxMap).ncard := Set.ncard_le_ncard hs (Set.finite_range _)
    _ = _ := by
      rw [Set.ncard_range_of_injective hf, Nat.card_fun, Nat.card_eq_fintype_card,
        Fintype.card_coe, hcard, Nat.card_fin]

private lemma vertices_bounded {d : ℕ} (vertices : Finset (Fin d → ℝ)) :
    ∃ B : ℕ, ∀ x ∈ convexHull ℝ (vertices : Set (Fin d → ℝ)), ‖x‖ ≤ B := by
  obtain ⟨r, hr⟩ := (vertices.finite_toSet.isBounded).subset_closedBall 0
  obtain ⟨B, hB⟩ := exists_nat_ge r
  refine ⟨B, ?_⟩
  intro x hx
  have h := convexHull_min hr (convex_closedBall (0 : Fin d → ℝ) r) hx
  rw [Metric.mem_closedBall, dist_zero_right] at h
  exact h.trans hB

private lemma dilate_bounded {d : ℕ} {P : Set (Fin d → ℝ)} {B : ℕ}
    (hb : ∀ x ∈ P, ‖x‖ ≤ B) (n : ℕ) :
    ∀ x ∈ (n : ℝ) • P, ‖x‖ ≤ (n * B : ℕ) := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Set.mem_smul_set.mp hx
  rw [norm_smul, Real.norm_of_nonneg (by positivity), Nat.cast_mul]
  gcongr
  exact hb y hy

private noncomputable def samples {d : ℕ} (P : Set (Fin d → ℝ)) (z : ℤ) : ℝ :=
  if 0 ≤ z then OMA.S_mo_111747.latticeCount ((z.natAbs : ℝ) • P)
  else OMA.S_mo_111747.latticeCount (interior ((z.natAbs : ℝ) • P))

private lemma samples_bound {d : ℕ} {P : Set (Fin d → ℝ)} {B : ℕ}
    (hB : ∀ x ∈ P, ‖x‖ ≤ B) (i : ℕ) :
    |samples P (center i)| ≤ (2 * (B : ℝ) + 1) ^ d * ((i : ℝ) + 1) ^ (d + 1) := by
  let n := (center i).natAbs
  have h₁ := count_le_box ((n : ℝ) • P) (n * B) (dilate_bounded hB n)
  have h₂ := count_le_box (interior ((n : ℝ) • P)) (n * B)
    (fun x hx => dilate_bounded hB n x (interior_subset hx))
  have h : |samples P (center i)| ≤ ((2 * (n * B) + 1 : ℕ) : ℝ) ^ d := by
    unfold samples
    split_ifs
    · rw [abs_of_nonneg (by positivity)]; exact_mod_cast h₁
    · rw [abs_of_nonneg (by positivity)]; exact_mod_cast h₂
  refine h.trans ?_
  have hni : (n : ℝ) ≤ i := by exact_mod_cast center_upper i
  push_cast
  have hh : 2 * ((n : ℝ) * (B : ℝ)) + 1 ≤ (2 * (B : ℝ) + 1) * ((i : ℝ) + 1) := by
    nlinarith only [mul_le_mul_of_nonneg_right hni (Nat.cast_nonneg B),
      Nat.cast_nonneg (α := ℝ) i, Nat.cast_nonneg (α := ℝ) B]
  refine (pow_le_pow_left₀ (by positivity) hh d).trans ?_
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) i]) (Nat.le_succ d)

private theorem solve (d : ℕ) (vertices : Finset (Fin d → ℝ)) :
    let P := convexHull ℝ (vertices : Set (Fin d → ℝ))
    ∃ L : ℝ → ℝ, OMA.S_mo_111747.PiecewiseSmooth L ∧ OMA.S_mo_111747.HasCountableFourierSupport L ∧
      ∀ n : ℕ, 0 < n → L n = OMA.S_mo_111747.latticeCount ((n : ℝ) • P) ∧
        L (-(n : ℝ)) = OMA.S_mo_111747.latticeCount (interior ((n : ℝ) • P)) := by
  dsimp only
  obtain ⟨B, hB⟩ := vertices_bounded vertices
  let P := convexHull ℝ (vertices : Set (Fin d → ℝ))
  obtain ⟨L, hL, hS, F, hF, S, hClosed, hCount, hSupport⟩ :=
    realInterp_exists (a := fun i => samples P (center i)) (C := (2 * (B : ℝ) + 1) ^ d)
      (by positivity) (samples_bound hB)
  have hZ (z : ℤ) : L (z : ℝ) = samples P z := by
    obtain ⟨i, rfl⟩ := Equiv.intEquivNat.symm.surjective z
    exact hL i
  refine ⟨L, ⟨∅, isClosed_empty, by simp, hS.contDiffOn⟩,
    ⟨F, fun g _ => hF g, S, hClosed, hCount, hSupport⟩, ?_⟩
  intro n hn
  have hp := hZ (n : ℤ)
  have hm := hZ (-(n : ℤ))
  constructor
  · simpa [samples, P] using hp
  · simpa [samples, P, Nat.ne_of_gt hn] using hm


end EhrhartInterpolation

theorem OMA.solution : type_of% @OMA.S_mo_111747.main := by
  intro d vertices _
  exact EhrhartInterpolation.solve d vertices
