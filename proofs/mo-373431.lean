import OMAStatements.S_mo_373431

namespace OMA.P_mo_373431

open OMA.S_mo_373431

/-! ## Basic properties of `critZero`, `sumC`/`sumR`, and Archimedean bound -/

private lemma critZero_normSq (γ : ℝ) :
    Complex.normSq (critZero γ) = 1 / 4 + γ ^ 2 := by
  simp [critZero, Complex.normSq_apply]
  ring

private lemma critZero_normSq_ge (γ : ℝ) :
    (1 : ℝ) / 4 ≤ Complex.normSq (critZero γ) := by
  rw [critZero_normSq]
  nlinarith [sq_nonneg γ]

private lemma critZero_normSq_pos (γ : ℝ) :
    0 < Complex.normSq (critZero γ) := by
  linarith [critZero_normSq_ge γ]

private lemma critZero_ne_zero (γ : ℝ) : critZero γ ≠ 0 := by
  intro h
  have h1 := congrArg Complex.re h
  simp [critZero] at h1

private lemma one_sub_critZero (γ : ℝ) :
    1 - critZero γ = starRingEnd ℂ (critZero γ) := by
  apply Complex.ext
  · simp [critZero]
    norm_num
  · simp [critZero]

private lemma sumC_re (n : ℕ) (f : ℕ → ℂ) :
    (sumC n f).re = sumR n (fun k => (f k).re) := by
  induction n with
  | zero => simp [sumC, sumR]
  | succ k ih => simp [sumC, sumR, ih]

private lemma sumR_le_sumR {n : ℕ} {f g : ℕ → ℝ} (h : ∀ k, k < n → f k ≤ g k) :
    sumR n f ≤ sumR n g := by
  induction n with
  | zero => simp [sumR]
  | succ m ih =>
    simp only [sumR]
    have h1 : sumR m f ≤ sumR m g := ih (fun k hk => h k (Nat.lt_succ_of_lt hk))
    have h2 : f m ≤ g m := h m (Nat.lt_succ_self m)
    linarith

private lemma abs_sumR_le (n : ℕ) (f : ℕ → ℝ) :
    |sumR n f| ≤ sumR n (fun k => |f k|) := by
  induction n with
  | zero => simp [sumR]
  | succ m ih =>
    simp only [sumR]
    calc |sumR m f + f m| ≤ |sumR m f| + |f m| := abs_add_le _ _
      _ ≤ sumR m (fun k => |f k|) + |f m| := by linarith

private lemma sumR_const_mul (n : ℕ) (c : ℝ) (f : ℕ → ℝ) :
    sumR n (fun k => c * f k) = c * sumR n f := by
  induction n with
  | zero => simp [sumR]
  | succ m ih =>
    simp only [sumR, ih]
    ring

private lemma exists_nat_gt_real (x : ℝ) : ∃ n : ℕ, x < (n : ℝ) := by
  refine Real.ind_mk x (fun f => ?_)
  obtain ⟨q, hq⟩ := f.bounded
  have hq_pos : (0 : ℚ) < q := lt_of_le_of_lt (abs_nonneg _) (hq 0)
  have hqn : q < ((q.num.natAbs + 1 : ℕ) : ℚ) := by
    have hd : (1 : ℚ) ≤ (q.den : ℚ) := by exact_mod_cast q.pos
    have hmul : q * (q.den : ℚ) = (q.num : ℚ) := Rat.mul_den_eq_num q
    have h1 : q ≤ (q.num : ℚ) := by nlinarith
    have h2 : (q.num : ℚ) ≤ ((q.num.natAbs : ℤ) : ℚ) := Int.cast_le.mpr Int.le_natAbs
    have h3 : ((q.num.natAbs : ℤ) : ℚ) = (q.num.natAbs : ℚ) := Int.cast_natCast _
    push_cast
    linarith
  refine ⟨q.num.natAbs + 1, ?_⟩
  have hcast : ((q.num.natAbs + 1 : ℕ) : ℝ) =
      Real.mk (CauSeq.const abs ((q.num.natAbs + 1 : ℕ) : ℚ)) := by
    simp [Real.mk_const]
  rw [← sub_pos, hcast, sub_eq_add_neg, ← Real.mk_neg, ← Real.mk_add, Real.mk_pos]
  refine ⟨((q.num.natAbs + 1 : ℕ) : ℚ) - q, sub_pos.mpr hqn, 0, fun i _ => ?_⟩
  have hfi : f i < q := (abs_lt.mp (hq i)).2
  change ((q.num.natAbs + 1 : ℕ) : ℚ) - q ≤ ((q.num.natAbs + 1 : ℕ) : ℚ) + -(f i)
  linarith

private lemma bernoulli_pow_ge (d : ℝ) (hd : 0 ≤ d) :
    ∀ n : ℕ, 1 + (n : ℝ) * d ≤ (1 + d) ^ n := by
  intro n
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ]
    have h1 : 0 ≤ (k : ℝ) * d ^ 2 :=
      mul_nonneg (Nat.cast_nonneg k) (sq_nonneg d)
    nlinarith

private lemma exists_pow_gt {b B : ℝ} (hb : 1 < b) :
    ∃ n : ℕ, B < b ^ n := by
  have hd : 0 < b - 1 := by linarith
  obtain ⟨n, hn⟩ := exists_nat_gt_real (B / (b - 1))
  refine ⟨n, ?_⟩
  have h1 : 1 + (n : ℝ) * (b - 1) ≤ (1 + (b - 1)) ^ n := bernoulli_pow_ge (b - 1) (le_of_lt hd) n
  have h2 : B < (n : ℝ) * (b - 1) := (div_lt_iff₀ hd).mp hn
  have h3 : (1 + (b - 1)) ^ n = b ^ n := by ring
  linarith

/-! ## Part 1: Critical-line reality, upper bound, and consecutive-power non-cancellation -/

private lemma lehmerTerm_critZero_eq (γ : ℝ) (r : ℕ) :
    lehmerTerm r (critZero γ) =
      (critZero γ)⁻¹ ^ r + starRingEnd ℂ ((critZero γ)⁻¹ ^ r) := by
  unfold lehmerTerm
  rw [one_sub_critZero, ← map_inv₀, ← map_pow]

private lemma lehmerTerm_critZero_im (γ : ℝ) (r : ℕ) :
    (lehmerTerm r (critZero γ)).im = 0 := by
  rw [lehmerTerm_critZero_eq, Complex.add_im, Complex.conj_im]
  ring

private lemma lehmerTerm_critZero_re (γ : ℝ) (r : ℕ) :
    (lehmerTerm r (critZero γ)).re = 2 * ((critZero γ)⁻¹ ^ r).re := by
  rw [lehmerTerm_critZero_eq, Complex.add_re, Complex.conj_re]
  ring

private lemma re_sq_le_normSq (z : ℂ) : z.re ^ 2 ≤ Complex.normSq z := by
  rw [Complex.normSq_apply]
  nlinarith [sq_nonneg z.im]

private lemma lehmerTerm_critZero_sq_le (γ : ℝ) (r : ℕ) :
    ((lehmerTerm r (critZero γ)).re) ^ 2 ≤ 4 / (Complex.normSq (critZero γ)) ^ r := by
  rw [lehmerTerm_critZero_re]
  have h1 : (((critZero γ)⁻¹ ^ r).re) ^ 2 ≤ Complex.normSq ((critZero γ)⁻¹ ^ r) :=
    re_sq_le_normSq _
  have h2 : Complex.normSq ((critZero γ)⁻¹ ^ r) = 1 / (Complex.normSq (critZero γ)) ^ r := by
    rw [map_pow, map_inv₀, inv_pow, one_div]
  rw [h2] at h1
  calc (2 * ((critZero γ)⁻¹ ^ r).re) ^ 2 = 4 * (((critZero γ)⁻¹ ^ r).re) ^ 2 := by ring
    _ ≤ 4 * (1 / Complex.normSq (critZero γ) ^ r) := by linarith
    _ = 4 / Complex.normSq (critZero γ) ^ r := by ring

private lemma inv_critZero_re (γ : ℝ) :
    ((critZero γ)⁻¹).re = (1 / 2) / Complex.normSq (critZero γ) := by
  rw [Complex.inv_re]
  simp [critZero]

private lemma inv_critZero_im (γ : ℝ) :
    ((critZero γ)⁻¹).im = -γ / Complex.normSq (critZero γ) := by
  rw [Complex.inv_im]
  simp [critZero]

private lemma lehmerTerm_critZero_consec_lower (γ : ℝ) (r : ℕ) :
    ((lehmerTerm r (critZero γ)).re) ^ 2 * (Complex.normSq (critZero γ)) ^ r +
    ((lehmerTerm (r + 1) (critZero γ)).re) ^ 2 * (Complex.normSq (critZero γ)) ^ (r + 1) ≥
      2 * γ ^ 2 / Complex.normSq (critZero γ) := by
  set z : ℂ := (critZero γ)⁻¹
  set R : ℝ := Complex.normSq (critZero γ)
  have hRpos : 0 < R := critZero_normSq_pos γ
  have hRne : R ≠ 0 := ne_of_gt hRpos
  have hReq : R = 1 / 4 + γ ^ 2 := critZero_normSq γ
  set u : ℂ := z ^ r
  have huz : z ^ (r + 1) = u * z := pow_succ z r
  have hre : (u * z).re = u.re * ((1 / 2) / R) - u.im * (-γ / R) := by
    rw [Complex.mul_re, inv_critZero_re, inv_critZero_im]
  have hRw : R * (u * z).re = (1 / 2) * u.re + γ * u.im := by
    rw [hre]
    field_simp [hRne]
    ring
  have hgu : γ * u.im = R * (u * z).re - (1 / 2) * u.re := by linarith
  have hnorm_u : u.re ^ 2 + u.im ^ 2 = 1 / R ^ r := by
    have h1 : Complex.normSq u = u.re ^ 2 + u.im ^ 2 := by
      simp [Complex.normSq_apply, sq]
    rw [← h1]
    simp [u, z, R, map_pow, map_inv₀, inv_pow, one_div]
  have hkey : γ ^ 2 * (1 / R ^ r) ≤ 2 * R * u.re ^ 2 + 2 * (R * (u * z).re) ^ 2 := by
    have hsq : γ ^ 2 * (u.re ^ 2 + u.im ^ 2) =
        γ ^ 2 * u.re ^ 2 + (R * (u * z).re - (1 / 2) * u.re) ^ 2 := by
      have : γ ^ 2 * u.im ^ 2 = (γ * u.im) ^ 2 := by ring
      rw [mul_add, this, hgu]
    rw [← hnorm_u, hsq]
    have hnonneg : 0 ≤ ((1 / 2) * u.re + R * (u * z).re) ^ 2 + γ ^ 2 * u.re ^ 2 := by
      nlinarith [sq_nonneg ((1 / 2) * u.re + R * (u * z).re), sq_nonneg (γ * u.re)]
    nlinarith [hReq, hnonneg]
  rw [lehmerTerm_critZero_re, lehmerTerm_critZero_re]
  change 2 * γ ^ 2 / R ≤ (2 * u.re) ^ 2 * R ^ r + (2 * (z ^ (r + 1)).re) ^ 2 * R ^ (r + 1)
  rw [huz]
  have hRpow_pos : 0 < R ^ r := pow_pos hRpos r
  have hRpow_ne : R ^ r ≠ 0 := ne_of_gt hRpow_pos
  have hcoeff : 0 ≤ 2 * R ^ r / R :=
    div_nonneg (mul_nonneg (by norm_num) (le_of_lt hRpow_pos)) (le_of_lt hRpos)
  have hmul : 2 * R ^ r / R * (γ ^ 2 * (1 / R ^ r)) ≤
      2 * R ^ r / R * (2 * R * u.re ^ 2 + 2 * (R * (u * z).re) ^ 2) :=
    mul_le_mul_of_nonneg_left hkey hcoeff
  have hlhs : 2 * R ^ r / R * (γ ^ 2 * (1 / R ^ r)) = 2 * γ ^ 2 / R := by
    field_simp [hRne, hRpow_ne]
  have hrhs : 2 * R ^ r / R * (2 * R * u.re ^ 2 + 2 * (R * (u * z).re) ^ 2) =
      (2 * u.re) ^ 2 * R ^ r + (2 * (u * z).re) ^ 2 * R ^ (r + 1) := by
    rw [pow_succ]
    field_simp [hRne]
    ring
  linarith

private lemma part1 :
    ∀ (γ : ℝ) (r : ℕ),
      (lehmerTerm r (critZero γ)).im = 0 ∧
      ((lehmerTerm r (critZero γ)).re) ^ 2 ≤ 4 / (Complex.normSq (critZero γ)) ^ r ∧
      ((lehmerTerm r (critZero γ)).re) ^ 2 * (Complex.normSq (critZero γ)) ^ r +
      ((lehmerTerm (r + 1) (critZero γ)).re) ^ 2 * (Complex.normSq (critZero γ)) ^ (r + 1) ≥
        2 * γ ^ 2 / Complex.normSq (critZero γ) :=
  fun γ r => ⟨lehmerTerm_critZero_im γ r, lehmerTerm_critZero_sq_le γ r,
    lehmerTerm_critZero_consec_lower γ r⟩

/-! ## Part 2a: Geometric tail bound under Hadamard summability -/

private lemma abs_lehmerTerm_critZero_le (γ : ℝ) (r : ℕ) :
    |(lehmerTerm r (critZero γ)).re| ≤ 4 / (Complex.normSq (critZero γ)) ^ (r / 2) := by
  set R : ℝ := Complex.normSq (critZero γ)
  have hRge : (1 : ℝ) / 4 ≤ R := critZero_normSq_ge γ
  have hRpos : 0 < R := critZero_normSq_pos γ
  have hRhalf_pos : 0 < R ^ (r / 2) := pow_pos hRpos (r / 2)
  have hsq : ((lehmerTerm r (critZero γ)).re) ^ 2 ≤ (4 / R ^ (r / 2)) ^ 2 := by
    have h1 := lehmerTerm_critZero_sq_le γ r
    have hdiv : 4 / R ^ r ≤ 16 / (R ^ (r / 2)) ^ 2 := by
      set k : ℕ := r / 2
      have hmod : r % 2 = 0 ∨ r % 2 = 1 := Nat.mod_two_eq_zero_or_one r
      rcases hmod with hm | hm
      · have hr : r = 2 * k := by omega
        rw [hr, mul_comm 2 k, pow_mul]
        have hpos2 : 0 < (R ^ k) ^ 2 := sq_pos_of_pos hRhalf_pos
        rw [div_le_div_iff₀ hpos2 hpos2]
        nlinarith
      · have hr : r = 2 * k + 1 := by omega
        rw [hr, pow_succ, mul_comm 2 k, pow_mul]
        have hpos2 : 0 < (R ^ k) ^ 2 := sq_pos_of_pos hRhalf_pos
        have hpos3 : 0 < (R ^ k) ^ 2 * R := mul_pos hpos2 hRpos
        rw [div_le_div_iff₀ hpos3 hpos2]
        nlinarith
    have h2 : (4 / R ^ (r / 2)) ^ 2 = 16 / (R ^ (r / 2)) ^ 2 := by
      rw [div_pow]
      norm_num
    linarith
  have hnonneg : 0 ≤ 4 / R ^ (r / 2) := div_nonneg (by norm_num) (le_of_lt hRhalf_pos)
  exact abs_le_of_sq_le_sq hsq hnonneg

private lemma part2a :
    ∀ (M : ℕ) (γtail : ℕ → ℝ) (Rtail C : ℝ),
      0 < Rtail →
      (∀ j, j < M → Rtail ≤ Complex.normSq (critZero (γtail j))) →
      sumR M (fun j => (Complex.normSq (critZero (γtail j)))⁻¹) ≤ C →
      ∀ r : ℕ, 2 ≤ r →
        |(sumC M (fun j => lehmerTerm r (critZero (γtail j)))).re| ≤
          4 * C / Rtail ^ (r / 2 - 1) := by
  intro M γtail Rtail C hRtail hge hsum r hr
  rw [sumC_re]
  have h1 : |sumR M (fun j => (lehmerTerm r (critZero (γtail j))).re)| ≤
      sumR M (fun j => |(lehmerTerm r (critZero (γtail j))).re|) := abs_sumR_le M _
  have h2 : sumR M (fun j => |(lehmerTerm r (critZero (γtail j))).re|) ≤
      sumR M (fun j => (4 / Rtail ^ (r / 2 - 1)) * (Complex.normSq (critZero (γtail j)))⁻¹) := by
    apply sumR_le_sumR
    intro j hj
    set Rj : ℝ := Complex.normSq (critZero (γtail j))
    have hRj_ge : Rtail ≤ Rj := hge j hj
    have hRj_pos : 0 < Rj := lt_of_lt_of_le hRtail hRj_ge
    have hterm : |(lehmerTerm r (critZero (γtail j))).re| ≤ 4 / Rj ^ (r / 2) :=
      abs_lehmerTerm_critZero_le (γtail j) r
    have hpow : Rj ^ (r / 2) = Rj ^ (r / 2 - 1) * Rj := by
      rw [← pow_succ]
      congr 1
      omega
    have hpow_le : Rtail ^ (r / 2 - 1) ≤ Rj ^ (r / 2 - 1) :=
      pow_le_pow_left₀ (le_of_lt hRtail) hRj_ge (r / 2 - 1)
    have hpow_pos : 0 < Rtail ^ (r / 2 - 1) := pow_pos hRtail _
    have hRj_pow_pos : 0 < Rj ^ (r / 2 - 1) := pow_pos hRj_pos _
    have hstep : 4 / Rj ^ (r / 2) ≤ (4 / Rtail ^ (r / 2 - 1)) * Rj⁻¹ := by
      rw [hpow]
      have hden1 : 0 < Rj ^ (r / 2 - 1) * Rj := mul_pos hRj_pow_pos hRj_pos
      have hden2 : 0 < Rtail ^ (r / 2 - 1) * Rj := mul_pos hpow_pos hRj_pos
      have heq : (4 / Rtail ^ (r / 2 - 1)) * Rj⁻¹ = 4 / (Rtail ^ (r / 2 - 1) * Rj) := by
        field_simp [ne_of_gt hpow_pos, ne_of_gt hRj_pos]
      rw [heq, div_le_div_iff₀ hden1 hden2]
      nlinarith
    exact le_trans hterm hstep
  rw [sumR_const_mul] at h2
  have hcoeff_nonneg : 0 ≤ 4 / Rtail ^ (r / 2 - 1) :=
    div_nonneg (by norm_num) (le_of_lt (pow_pos hRtail _))
  have h3 : (4 / Rtail ^ (r / 2 - 1)) * sumR M (fun j => (Complex.normSq (critZero (γtail j)))⁻¹) ≤
      (4 / Rtail ^ (r / 2 - 1)) * C :=
    mul_le_mul_of_nonneg_left hsum hcoeff_nonneg
  have h4 : (4 / Rtail ^ (r / 2 - 1)) * C = 4 * C / Rtail ^ (r / 2 - 1) := by ring
  linarith

/-! ## Part 2b: Rigorous ε-accuracy recovery from consecutive residuals -/

private lemma tail_sq_mul_pow_small {RN Rtail C B : ℝ}
    (hRN : 0 < RN) (hlt : RN < Rtail) (_hC : 0 ≤ C) (hB : 0 < B) :
    ∃ r0 : ℕ, ∀ r : ℕ, r0 ≤ r →
      (4 * C / Rtail ^ (r / 2 - 1)) ^ 2 * RN ^ r ≤ B := by
  have hRtail : 0 < Rtail := lt_trans hRN hlt
  have hratio : 1 < Rtail / RN := (one_lt_div hRN).mpr hlt
  set M0 : ℝ := 16 * C ^ 2 * Rtail ^ 2 * (RN + 1)
  obtain ⟨k0, hk0⟩ := exists_pow_gt (B := M0 / B) hratio
  refine ⟨2 * k0 + 2, ?_⟩
  intro r hr
  have hk_le : k0 ≤ r / 2 := by omega
  have hpow_ge : (Rtail / RN) ^ k0 ≤ (Rtail / RN) ^ (r / 2) :=
    pow_le_pow_right₀ (le_of_lt hratio) hk_le
  have hpow_gt : M0 / B < (Rtail / RN) ^ (r / 2) := lt_of_lt_of_le hk0 hpow_ge
  have hpow_sq : (Rtail / RN) ^ (r / 2) ≤ ((Rtail / RN) ^ (r / 2)) ^ 2 := by
    have hge1 : 1 ≤ (Rtail / RN) ^ (r / 2) := one_le_pow₀ (le_of_lt hratio)
    nlinarith
  have hM0_lt : M0 / B < (Rtail / RN) ^ (2 * (r / 2)) := by
    rw [mul_comm, pow_mul]
    exact lt_of_lt_of_le hpow_gt hpow_sq
  have hRN_pow_le : RN ^ r ≤ (RN + 1) * RN ^ (2 * (r / 2)) := by
    set k : ℕ := r / 2
    have hmod : r % 2 = 0 ∨ r % 2 = 1 := Nat.mod_two_eq_zero_or_one r
    rcases hmod with hm | hm
    · have hreq : r = 2 * k := by omega
      rw [hreq]
      have hp : 0 < RN ^ (2 * k) := pow_pos hRN _
      nlinarith
    · have hreq : r = 2 * k + 1 := by omega
      rw [hreq, pow_succ]
      have hp : 0 < RN ^ (2 * k) := pow_pos hRN _
      nlinarith
  have hsplit : Rtail ^ (r / 2) = Rtail ^ (r / 2 - 1) * Rtail := by
    rw [← pow_succ]
    congr 1
    omega
  have hRtail_pow_pos : 0 < Rtail ^ (r / 2 - 1) := pow_pos hRtail _
  have hRtail_2pow_pos : 0 < Rtail ^ (2 * (r / 2)) := pow_pos hRtail _
  have hRN_2pow_pos : 0 < RN ^ (2 * (r / 2)) := pow_pos hRN _
  have heq : (4 * C / Rtail ^ (r / 2 - 1)) ^ 2 =
      16 * C ^ 2 * Rtail ^ 2 / Rtail ^ (2 * (r / 2)) := by
    have h2 : Rtail ^ (2 * (r / 2)) = (Rtail ^ (r / 2 - 1)) ^ 2 * Rtail ^ 2 := by
      rw [mul_comm, pow_mul, hsplit, mul_pow]
    rw [h2, div_pow]
    field_simp [ne_of_gt hRtail_pow_pos, ne_of_gt hRtail]
    ring
  rw [heq]
  have hstep1 : 16 * C ^ 2 * Rtail ^ 2 / Rtail ^ (2 * (r / 2)) * RN ^ r ≤
      16 * C ^ 2 * Rtail ^ 2 / Rtail ^ (2 * (r / 2)) * ((RN + 1) * RN ^ (2 * (r / 2))) := by
    apply mul_le_mul_of_nonneg_left hRN_pow_le
    exact div_nonneg (by nlinarith [sq_nonneg C, sq_nonneg Rtail]) (le_of_lt hRtail_2pow_pos)
  have hstep2 : 16 * C ^ 2 * Rtail ^ 2 / Rtail ^ (2 * (r / 2)) * ((RN + 1) * RN ^ (2 * (r / 2))) =
      M0 / (Rtail / RN) ^ (2 * (r / 2)) := by
    rw [div_pow]
    simp only [M0]
    field_simp [ne_of_gt hRtail_2pow_pos, ne_of_gt hRN_2pow_pos]
  have hratio_2pow_pos : 0 < (Rtail / RN) ^ (2 * (r / 2)) := pow_pos (by linarith) _
  have hstep3 : M0 / (Rtail / RN) ^ (2 * (r / 2)) ≤ B := by
    rw [div_le_iff₀ hratio_2pow_pos]
    have hmul := (div_lt_iff₀ hB).mp hM0_lt
    linarith
  linarith

private lemma recovery_eq_sum_err {r N : ℕ} {σ ρ : ℕ → ℂ} {γN y : ℝ}
    (hρN : ρ N = critZero γN)
    (hres : recoveryResidual r N σ ρ (critZero y) = 0) :
    (lehmerTerm r (critZero y)).re =
      (lehmerTerm r (critZero γN)).re + (σ r - lehmerPartial r (N + 1) ρ).re := by
  have h0 : σ r = lehmerPartial r N ρ + lehmerTerm r (critZero y) :=
    sub_eq_zero.mp hres
  have h1 : lehmerTerm r (critZero y) = σ r - lehmerPartial r N ρ := by
    rw [h0]
    ring
  have h2 : lehmerPartial r (N + 1) ρ = lehmerPartial r N ρ + lehmerTerm r (critZero γN) := by
    simp [lehmerPartial, sumC, hρN]
  have h3 : lehmerTerm r (critZero y) =
      lehmerTerm r (critZero γN) + (σ r - lehmerPartial r (N + 1) ρ) := by
    rw [h1, h2]
    ring
  have h4 := congrArg Complex.re h3
  simpa using h4

private lemma ratio_pow_sum_le {A B η c : ℝ} {r : ℕ}
    (hA : 0 < A) (hB : 0 < B) (hη : 0 < η) (hc : 0 ≤ c) (hge : (1 + η) * A ≤ B) :
    c * (A / B) ^ r + c * (A / B) ^ (r + 1) ≤ (2 * c) / (1 + η) ^ r := by
  have h1η : 0 < 1 + η := by linarith
  have hrat : A / B ≤ 1 / (1 + η) := by
    rw [div_le_div_iff₀ hB h1η]
    linarith
  have hrat_nonneg : 0 ≤ A / B := div_nonneg (le_of_lt hA) (le_of_lt hB)
  have hinv_nonneg : 0 ≤ 1 / (1 + η) := div_nonneg (by norm_num) (le_of_lt h1η)
  have hp0 : (A / B) ^ r ≤ 1 / (1 + η) ^ r := by
    calc (A / B) ^ r ≤ (1 / (1 + η)) ^ r := pow_le_pow_left₀ hrat_nonneg hrat r
      _ = 1 / (1 + η) ^ r := by rw [div_pow, one_pow]
  have hp1 : (A / B) ^ (r + 1) ≤ 1 / (1 + η) ^ r := by
    calc (A / B) ^ (r + 1) ≤ (1 / (1 + η)) ^ (r + 1) := pow_le_pow_left₀ hrat_nonneg hrat (r + 1)
      _ = (1 / (1 + η)) ^ r * (1 / (1 + η)) := pow_succ _ r
      _ ≤ (1 / (1 + η)) ^ r * 1 := by
          apply mul_le_mul_of_nonneg_left _ (pow_nonneg hinv_nonneg r)
          rw [div_le_iff₀ h1η]
          linarith
      _ = (1 / (1 + η)) ^ r := mul_one _
      _ = 1 / (1 + η) ^ r := by rw [div_pow, one_pow]
  have hmul0 : c * (A / B) ^ r ≤ c * (1 / (1 + η) ^ r) := mul_le_mul_of_nonneg_left hp0 hc
  have hmul1 : c * (A / B) ^ (r + 1) ≤ c * (1 / (1 + η) ^ r) := mul_le_mul_of_nonneg_left hp1 hc
  calc c * (A / B) ^ r + c * (A / B) ^ (r + 1)
      ≤ c * (1 / (1 + η) ^ r) + c * (1 / (1 + η) ^ r) := by linarith
    _ = (2 * c) / (1 + η) ^ r := by ring

private lemma part2b_upper {γN y η e0 e1 : ℝ} {r : ℕ}
    (hγN : 0 < γN) (hη : 0 < η)
    (ht0 : (lehmerTerm r (critZero y)).re = (lehmerTerm r (critZero γN)).re + e0)
    (ht1 : (lehmerTerm (r + 1) (critZero y)).re = (lehmerTerm (r + 1) (critZero γN)).re + e1)
    (he0 : e0 ^ 2 * (Complex.normSq (critZero γN)) ^ r ≤ γN ^ 2 / (4 * Complex.normSq (critZero γN)))
    (he1 : e1 ^ 2 * (Complex.normSq (critZero γN)) ^ (r + 1) ≤ γN ^ 2 / (4 * Complex.normSq (critZero γN)))
    (hpow : 16 * Complex.normSq (critZero γN) / γN ^ 2 < (1 + η) ^ r) :
    Complex.normSq (critZero y) < (1 + η) * Complex.normSq (critZero γN) := by
  set RN : ℝ := Complex.normSq (critZero γN)
  set Ry : ℝ := Complex.normSq (critZero y)
  have hRN_pos : 0 < RN := critZero_normSq_pos γN
  have hRy_pos : 0 < Ry := critZero_normSq_pos y
  set g0 : ℝ := (lehmerTerm r (critZero γN)).re
  set g1 : ℝ := (lehmerTerm (r + 1) (critZero γN)).re
  set t0 : ℝ := (lehmerTerm r (critZero y)).re
  set t1 : ℝ := (lehmerTerm (r + 1) (critZero y)).re
  by_contra hge
  push Not at hge
  have hlower : γN ^ 2 / (2 * RN) ≤ t0 ^ 2 * RN ^ r + t1 ^ 2 * RN ^ (r + 1) := by
    have hc := lehmerTerm_critZero_consec_lower γN r
    have hsq0 : (1 / 2 : ℝ) * g0 ^ 2 - e0 ^ 2 ≤ t0 ^ 2 := by
      rw [ht0]
      nlinarith only [sq_nonneg (g0 + 2 * e0)]
    have hsq1 : (1 / 2 : ℝ) * g1 ^ 2 - e1 ^ 2 ≤ t1 ^ 2 := by
      rw [ht1]
      nlinarith only [sq_nonneg (g1 + 2 * e1)]
    have hmul0 : ((1 / 2 : ℝ) * g0 ^ 2 - e0 ^ 2) * RN ^ r ≤ t0 ^ 2 * RN ^ r :=
      mul_le_mul_of_nonneg_right hsq0 (le_of_lt (pow_pos hRN_pos r))
    have hmul1 : ((1 / 2 : ℝ) * g1 ^ 2 - e1 ^ 2) * RN ^ (r + 1) ≤ t1 ^ 2 * RN ^ (r + 1) :=
      mul_le_mul_of_nonneg_right hsq1 (le_of_lt (pow_pos hRN_pos (r + 1)))
    have hdiv_eq : (1 / 2 : ℝ) * (2 * γN ^ 2 / RN) - (γN ^ 2 / (4 * RN) + γN ^ 2 / (4 * RN)) =
        γN ^ 2 / (2 * RN) := by ring
    linarith only [hc, hmul0, hmul1, he0, he1, hdiv_eq]
  have hupper : t0 ^ 2 * RN ^ r + t1 ^ 2 * RN ^ (r + 1) ≤ 8 / (1 + η) ^ r := by
    have hu0 : t0 ^ 2 ≤ 4 / Ry ^ r := lehmerTerm_critZero_sq_le y r
    have hu1 : t1 ^ 2 ≤ 4 / Ry ^ (r + 1) := lehmerTerm_critZero_sq_le y (r + 1)
    have hterm0 : t0 ^ 2 * RN ^ r ≤ 4 * (RN / Ry) ^ r := by
      have h1 : t0 ^ 2 * RN ^ r ≤ (4 / Ry ^ r) * RN ^ r :=
        mul_le_mul_of_nonneg_right hu0 (le_of_lt (pow_pos hRN_pos r))
      have h2 : (4 / Ry ^ r) * RN ^ r = 4 * (RN / Ry) ^ r := by
        rw [div_pow]
        field_simp [ne_of_gt (pow_pos hRy_pos r)]
      linarith only [h1, h2]
    have hterm1 : t1 ^ 2 * RN ^ (r + 1) ≤ 4 * (RN / Ry) ^ (r + 1) := by
      have h1 : t1 ^ 2 * RN ^ (r + 1) ≤ (4 / Ry ^ (r + 1)) * RN ^ (r + 1) :=
        mul_le_mul_of_nonneg_right hu1 (le_of_lt (pow_pos hRN_pos (r + 1)))
      have h2 : (4 / Ry ^ (r + 1)) * RN ^ (r + 1) = 4 * (RN / Ry) ^ (r + 1) := by
        rw [div_pow]
        field_simp [ne_of_gt (pow_pos hRy_pos (r + 1))]
      linarith only [h1, h2]
    have hsum := ratio_pow_sum_le (r := r) hRN_pos hRy_pos hη (c := 4) (by norm_num) hge
    have h8 : (2 * 4 : ℝ) / (1 + η) ^ r = 8 / (1 + η) ^ r := by ring
    linarith only [hterm0, hterm1, hsum, h8]
  have hcontra : 8 / (1 + η) ^ r < γN ^ 2 / (2 * RN) := by
    have hpos1 : 0 < (1 + η) ^ r := pow_pos (by linarith only [hη]) r
    rw [div_lt_div_iff₀ hpos1 (by linarith only [hRN_pos])]
    have hmul := (div_lt_iff₀ (sq_pos_of_pos hγN)).mp hpow
    linarith only [hmul]
  linarith only [hlower, hupper, hcontra]

private lemma part2b_lower {γN y y0 η e0 e1 : ℝ} {r : ℕ}
    (hy0 : 0 < y0) (hy : y0 ≤ y) (hη : 0 < η) (hη1 : η ≤ 1)
    (ht0 : (lehmerTerm r (critZero y)).re = (lehmerTerm r (critZero γN)).re + e0)
    (ht1 : (lehmerTerm (r + 1) (critZero y)).re = (lehmerTerm (r + 1) (critZero γN)).re + e1)
    (he0 : e0 ^ 2 * (Complex.normSq (critZero γN)) ^ r ≤ 1)
    (he1 : e1 ^ 2 * (Complex.normSq (critZero γN)) ^ (r + 1) ≤ 1)
    (hRy_lt : Complex.normSq (critZero y) < (1 + η) * Complex.normSq (critZero γN))
    (hpow : 20 * Complex.normSq (critZero γN) / y0 ^ 2 < (1 + η) ^ r) :
    Complex.normSq (critZero γN) < (1 + η) * Complex.normSq (critZero y) := by
  set RN : ℝ := Complex.normSq (critZero γN)
  set Ry : ℝ := Complex.normSq (critZero y)
  have hRN_pos : 0 < RN := critZero_normSq_pos γN
  have hRy_pos : 0 < Ry := critZero_normSq_pos y
  set g0 : ℝ := (lehmerTerm r (critZero γN)).re
  set g1 : ℝ := (lehmerTerm (r + 1) (critZero γN)).re
  set t0 : ℝ := (lehmerTerm r (critZero y)).re
  set t1 : ℝ := (lehmerTerm (r + 1) (critZero y)).re
  by_contra hge
  push Not at hge
  have hlower : y0 ^ 2 / RN ≤ t0 ^ 2 * Ry ^ r + t1 ^ 2 * Ry ^ (r + 1) := by
    have hc := lehmerTerm_critZero_consec_lower y r
    have hy_sq : y0 ^ 2 ≤ y ^ 2 := by nlinarith only [hy0, hy]
    have hRy_lt2 : Ry < 2 * RN := by nlinarith only [hη1, hRy_lt, hRN_pos]
    have hstep : y0 ^ 2 / RN ≤ 2 * y ^ 2 / Ry := by
      rw [div_le_div_iff₀ hRN_pos hRy_pos]
      nlinarith only [hy_sq, hRy_lt2, hRN_pos, hRy_pos, sq_nonneg y0]
    linarith only [hc, hstep]
  have hupper : t0 ^ 2 * Ry ^ r + t1 ^ 2 * Ry ^ (r + 1) ≤ 20 / (1 + η) ^ r := by
    have ht0_le : t0 ^ 2 ≤ 10 / RN ^ r := by
      have h1 : t0 ^ 2 ≤ 2 * g0 ^ 2 + 2 * e0 ^ 2 := by
        rw [ht0]
        nlinarith only [sq_nonneg (g0 - e0)]
      have h2 : g0 ^ 2 ≤ 4 / RN ^ r := lehmerTerm_critZero_sq_le γN r
      have h3 : e0 ^ 2 ≤ 1 / RN ^ r := (le_div_iff₀ (pow_pos hRN_pos r)).mpr he0
      have h10 : 2 * (4 / RN ^ r) + 2 * (1 / RN ^ r) = 10 / RN ^ r := by ring
      linarith only [h1, h2, h3, h10]
    have ht1_le : t1 ^ 2 ≤ 10 / RN ^ (r + 1) := by
      have h1 : t1 ^ 2 ≤ 2 * g1 ^ 2 + 2 * e1 ^ 2 := by
        rw [ht1]
        nlinarith only [sq_nonneg (g1 - e1)]
      have h2 : g1 ^ 2 ≤ 4 / RN ^ (r + 1) := lehmerTerm_critZero_sq_le γN (r + 1)
      have h3 : e1 ^ 2 ≤ 1 / RN ^ (r + 1) := (le_div_iff₀ (pow_pos hRN_pos (r + 1))).mpr he1
      have h10 : 2 * (4 / RN ^ (r + 1)) + 2 * (1 / RN ^ (r + 1)) = 10 / RN ^ (r + 1) := by ring
      linarith only [h1, h2, h3, h10]
    have hterm0 : t0 ^ 2 * Ry ^ r ≤ 10 * (Ry / RN) ^ r := by
      have h1 : t0 ^ 2 * Ry ^ r ≤ (10 / RN ^ r) * Ry ^ r :=
        mul_le_mul_of_nonneg_right ht0_le (le_of_lt (pow_pos hRy_pos r))
      have h2 : (10 / RN ^ r) * Ry ^ r = 10 * (Ry / RN) ^ r := by
        rw [div_pow]
        field_simp [ne_of_gt (pow_pos hRN_pos r)]
      linarith only [h1, h2]
    have hterm1 : t1 ^ 2 * Ry ^ (r + 1) ≤ 10 * (Ry / RN) ^ (r + 1) := by
      have h1 : t1 ^ 2 * Ry ^ (r + 1) ≤ (10 / RN ^ (r + 1)) * Ry ^ (r + 1) :=
        mul_le_mul_of_nonneg_right ht1_le (le_of_lt (pow_pos hRy_pos (r + 1)))
      have h2 : (10 / RN ^ (r + 1)) * Ry ^ (r + 1) = 10 * (Ry / RN) ^ (r + 1) := by
        rw [div_pow]
        field_simp [ne_of_gt (pow_pos hRN_pos (r + 1))]
      linarith only [h1, h2]
    have hsum := ratio_pow_sum_le (r := r) hRy_pos hRN_pos hη (c := 10) (by norm_num) hge
    have h20 : (2 * 10 : ℝ) / (1 + η) ^ r = 20 / (1 + η) ^ r := by ring
    linarith only [hterm0, hterm1, hsum, h20]
  have hcontra : 20 / (1 + η) ^ r < y0 ^ 2 / RN := by
    have hpos1 : 0 < (1 + η) ^ r := pow_pos (by linarith only [hη]) r
    rw [div_lt_div_iff₀ hpos1 hRN_pos]
    have hmul := (div_lt_iff₀ (sq_pos_of_pos hy0)).mp hpow
    linarith only [hmul]
  linarith only [hlower, hupper, hcontra]

private lemma part2b :
    ∀ (N : ℕ) (ρ : ℕ → ℂ) (γN Rtail C y0 ε : ℝ),
      0 < γN →
      ρ N = critZero γN →
      Complex.normSq (critZero γN) < Rtail →
      0 ≤ C →
      0 < y0 →
      0 < ε →
      ∃ rStar : ℕ, ∀ (r : ℕ) (σ : ℕ → ℂ),
        rStar ≤ r →
        |(σ r - lehmerPartial r (N + 1) ρ).re| ≤ 4 * C / Rtail ^ (r / 2 - 1) →
        |(σ (r + 1) - lehmerPartial (r + 1) (N + 1) ρ).re| ≤ 4 * C / Rtail ^ ((r + 1) / 2 - 1) →
        ∀ y : ℝ, y0 ≤ y →
          recoveryResidual r N σ ρ (critZero y) = 0 →
          recoveryResidual (r + 1) N σ ρ (critZero y) = 0 →
          |y - γN| < ε := by
  intro N ρ γN Rtail C y0 ε hγN hρN hgap hC hy0 hε
  set RN : ℝ := Complex.normSq (critZero γN)
  have hRN_pos : 0 < RN := critZero_normSq_pos γN
  set B : ℝ := min 1 (γN ^ 2 / (4 * RN))
  have hB_pos : 0 < B := lt_min (by norm_num) (div_pos (sq_pos_of_pos hγN) (by linarith))
  obtain ⟨r0, hr0⟩ := tail_sq_mul_pow_small hRN_pos hgap hC hB_pos
  set η : ℝ := min 1 (ε * γN / (2 * RN))
  have hη_pos : 0 < η := lt_min (by norm_num) (div_pos (mul_pos hε hγN) (by linarith))
  have hη_le1 : η ≤ 1 := min_le_left _ _
  have hη_le2 : η ≤ ε * γN / (2 * RN) := min_le_right _ _
  have h1η : 1 < 1 + η := by linarith
  obtain ⟨r1, hr1⟩ := exists_pow_gt (B := 16 * RN / γN ^ 2) h1η
  obtain ⟨r2, hr2⟩ := exists_pow_gt (B := 20 * RN / y0 ^ 2) h1η
  refine ⟨max r0 (max r1 r2), ?_⟩
  intro r σ hr hE0 hE1 y hy hres0 hres1
  have hr_r0 : r0 ≤ r := le_trans (le_max_left _ _) hr
  have hr1_r0 : r0 ≤ r + 1 := Nat.le_succ_of_le hr_r0
  have hr_r1 : r1 ≤ r := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hr
  have hr_r2 : r2 ≤ r := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hr
  set e0 : ℝ := (σ r - lehmerPartial r (N + 1) ρ).re
  set e1 : ℝ := (σ (r + 1) - lehmerPartial (r + 1) (N + 1) ρ).re
  have ht0 := recovery_eq_sum_err hρN hres0
  have ht1 := recovery_eq_sum_err hρN hres1
  have he0_sq : e0 ^ 2 * RN ^ r ≤ B := by
    have h1 : e0 ^ 2 ≤ (4 * C / Rtail ^ (r / 2 - 1)) ^ 2 := by
      have ha : |e0| ^ 2 ≤ (4 * C / Rtail ^ (r / 2 - 1)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg e0) hE0 2
      rwa [sq_abs] at ha
    exact le_trans (mul_le_mul_of_nonneg_right h1 (le_of_lt (pow_pos hRN_pos r))) (hr0 r hr_r0)
  have he1_sq : e1 ^ 2 * RN ^ (r + 1) ≤ B := by
    have h1 : e1 ^ 2 ≤ (4 * C / Rtail ^ ((r + 1) / 2 - 1)) ^ 2 := by
      have ha : |e1| ^ 2 ≤ (4 * C / Rtail ^ ((r + 1) / 2 - 1)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg e1) hE1 2
      rwa [sq_abs] at ha
    exact le_trans (mul_le_mul_of_nonneg_right h1 (le_of_lt (pow_pos hRN_pos (r + 1)))) (hr0 (r + 1) hr1_r0)
  have hB_le1 : B ≤ 1 := min_le_left _ _
  have hB_le2 : B ≤ γN ^ 2 / (4 * RN) := min_le_right _ _
  have hpow1 : 16 * RN / γN ^ 2 < (1 + η) ^ r :=
    lt_of_lt_of_le hr1 (pow_le_pow_right₀ (le_of_lt h1η) hr_r1)
  have hpow2 : 20 * RN / y0 ^ 2 < (1 + η) ^ r :=
    lt_of_lt_of_le hr2 (pow_le_pow_right₀ (le_of_lt h1η) hr_r2)
  have hRy_lt : Complex.normSq (critZero y) < (1 + η) * RN :=
    part2b_upper hγN hη_pos ht0 ht1 (le_trans he0_sq hB_le2) (le_trans he1_sq hB_le2) hpow1
  have hRN_lt : RN < (1 + η) * Complex.normSq (critZero y) :=
    part2b_lower hy0 hy hη_pos hη_le1 ht0 ht1 (le_trans he0_sq hB_le1) (le_trans he1_sq hB_le1) hRy_lt hpow2
  set Ry : ℝ := Complex.normSq (critZero y)
  have hdiff_eq : Ry - RN = y ^ 2 - γN ^ 2 := by
    simp only [Ry, RN, critZero_normSq]
    ring
  have hηRN : η * (2 * RN) ≤ ε * γN := (le_div_iff₀ (by linarith only [hRN_pos])).mp hη_le2
  have hdiff_upper : y ^ 2 - γN ^ 2 < ε * γN := by
    nlinarith only [hRy_lt, hdiff_eq, hηRN, hη_pos, hRN_pos]
  have hdiff_lower : -(ε * γN) < y ^ 2 - γN ^ 2 := by
    have hRy_lt2 : Ry < 2 * RN := by nlinarith only [hη_le1, hRy_lt, hRN_pos]
    nlinarith only [hRN_lt, hdiff_eq, hηRN, hη_pos, hRy_lt2]
  have hy_pos : 0 < y := lt_of_lt_of_le hy0 hy
  rw [abs_lt]
  constructor
  · nlinarith only [hdiff_lower, hγN, hy_pos, hε]
  · nlinarith only [hdiff_upper, hγN, hy_pos, hε]

/-! ## Part 3: Lehmer-pair obstruction to uniform unconditional r -/

private lemma one_add_pow_mul_sub_le (x : ℝ) (hx : 0 ≤ x) :
    ∀ n : ℕ, (1 + x) ^ n * (1 - (n : ℝ) * x) ≤ 1 := by
  intro n
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ]
    have h1 : (1 + x) * (1 - ((k : ℝ) + 1) * x) =
        (1 - (k : ℝ) * x) - ((k : ℝ) + 1) * x ^ 2 := by ring
    have h2 : 0 ≤ (1 + x) ^ k := pow_nonneg (by linarith) k
    have h3 : 0 ≤ ((k : ℝ) + 1) * x ^ 2 :=
      mul_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k]) (sq_nonneg x)
    nlinarith

private lemma part3 :
    ∀ (r : ℕ) (γ : ℝ), 1 ≤ r → 0 < γ →
      ∃ γ' : ℝ, γ < γ' ∧
        (2 : ℝ) / 3 < (Complex.normSq (critZero γ) / Complex.normSq (critZero γ')) ^ r := by
  intro r γ hr hγ
  set R : ℝ := Complex.normSq (critZero γ)
  have hR_pos : 0 < R := critZero_normSq_pos γ
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hr)
  have h12_pos : 0 < 12 * (r : ℝ) * γ := mul_pos (mul_pos (by norm_num) hr_pos) hγ
  have h4_pos : 0 < 4 * (r : ℝ) := mul_pos (by norm_num) hr_pos
  set d : ℝ := min γ (R / (12 * (r : ℝ) * γ))
  have hd_pos : 0 < d := lt_min hγ (div_pos hR_pos h12_pos)
  have hd_le1 : d ≤ γ := min_le_left _ _
  have hd_le2 : d ≤ R / (12 * (r : ℝ) * γ) := min_le_right _ _
  refine ⟨γ + d, by linarith, ?_⟩
  set R' : ℝ := Complex.normSq (critZero (γ + d))
  have hR'_pos : 0 < R' := critZero_normSq_pos (γ + d)
  have hR'_le : R' ≤ (1 + 1 / (4 * (r : ℝ))) * R := by
    have hdiff : R' - R = d * (2 * γ + d) := by
      simp only [R', R, critZero_normSq]
      ring
    have h1 : d * (12 * (r : ℝ) * γ) ≤ R := (le_div_iff₀ h12_pos).mp hd_le2
    have h2 : d * (2 * γ + d) ≤ d * (3 * γ) := by nlinarith
    have h3 : d * (3 * γ) ≤ R / (4 * (r : ℝ)) := by
      rw [le_div_iff₀ h4_pos]
      linarith
    have h4 : (1 + 1 / (4 * (r : ℝ))) * R = R + R / (4 * (r : ℝ)) := by ring
    linarith
  have hratio_le : R' / R ≤ 1 + 1 / (4 * (r : ℝ)) := (div_le_iff₀ hR_pos).mpr hR'_le
  have hpow_le : (R' / R) ^ r ≤ (1 + 1 / (4 * (r : ℝ))) ^ r :=
    pow_le_pow_left₀ (div_nonneg (le_of_lt hR'_pos) (le_of_lt hR_pos)) hratio_le r
  have hbern : (1 + 1 / (4 * (r : ℝ))) ^ r * (1 - (r : ℝ) * (1 / (4 * (r : ℝ)))) ≤ 1 :=
    one_add_pow_mul_sub_le (1 / (4 * (r : ℝ))) (div_nonneg (by norm_num) (le_of_lt h4_pos)) r
  have hsimp : 1 - (r : ℝ) * (1 / (4 * (r : ℝ))) = 3 / 4 := by
    field_simp [ne_of_gt hr_pos]
    ring
  rw [hsimp] at hbern
  have hpow_le43 : (R' / R) ^ r ≤ 4 / 3 := by linarith
  have hinv : (R / R') ^ r = ((R' / R) ^ r)⁻¹ := by
    rw [← inv_pow, inv_div]
  rw [hinv]
  have hpos_pow : 0 < (R' / R) ^ r := pow_pos (div_pos hR'_pos hR_pos) r
  rw [lt_inv_comm₀ (by norm_num) hpos_pow]
  linarith

/-! ## Part 4: Exact Newton–Girard recurrence for finite symmetric zero products -/

private lemma sumC_add (n : ℕ) (f g : ℕ → ℂ) :
    sumC n (fun j => f j + g j) = sumC n f + sumC n g := by
  induction n with
  | zero => simp [sumC]
  | succ k ih =>
    simp only [sumC, ih]
    ring

private lemma sumC_sub (n : ℕ) (f g : ℕ → ℂ) :
    sumC n (fun j => f j - g j) = sumC n f - sumC n g := by
  induction n with
  | zero => simp [sumC]
  | succ k ih =>
    simp only [sumC, ih]
    ring

private lemma sumC_mul_left (n : ℕ) (a : ℂ) (f : ℕ → ℂ) :
    sumC n (fun j => a * f j) = a * sumC n f := by
  induction n with
  | zero => simp [sumC]
  | succ k ih =>
    simp only [sumC, ih]
    ring

private lemma sumC_congr {n : ℕ} {f g : ℕ → ℂ} (h : ∀ j, j < n → f j = g j) :
    sumC n f = sumC n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumC]
    rw [ih (fun j hj => h j (Nat.lt_succ_of_lt hj)), h k (Nat.lt_succ_self k)]

private lemma sumC_succ_left (q : ℕ) (f : ℕ → ℂ) :
    sumC (q + 1) f = f 0 + sumC q (fun j => f (j + 1)) := by
  induction q with
  | zero => simp [sumC]
  | succ r ihr =>
    change sumC (r + 1) f + f (r + 1) = f 0 + (sumC r (fun j => f (j + 1)) + f (r + 1))
    rw [ihr]
    ring

private lemma sumC_telescope (a : ℂ) (c : ℕ → ℂ) (n : ℕ) :
    sumC (n + 1) (fun j => a ^ (j + 1) * mulLinearFactor a c (n - j)) = a * c n := by
  induction n with
  | zero =>
    simp [sumC, mulLinearFactor]
  | succ k ih =>
    have hsplit : sumC (k + 2) (fun j => a ^ (j + 1) * mulLinearFactor a c (k + 1 - j)) =
        sumC (k + 1) (fun j => a ^ (j + 1) * mulLinearFactor a c (k + 1 - j)) +
        a ^ (k + 2) * mulLinearFactor a c 0 := by
      simp [sumC]
    rw [hsplit]
    have hrewrite :
        sumC (k + 1) (fun j => a ^ (j + 1) * mulLinearFactor a c (k + 1 - j)) =
        sumC (k + 1) (fun j => a ^ (j + 1) * c (k + 1 - j) - a ^ (j + 2) * c (k - j)) := by
      apply sumC_congr
      intro j hj
      have hpos : k + 1 - j = (k - j) + 1 := by omega
      rw [hpos, mulLinearFactor, mul_sub]
      ring
    rw [hrewrite, sumC_sub]
    have hA : sumC (k + 1) (fun j => a ^ (j + 1) * c (k + 1 - j)) =
        a * c (k + 1) + sumC k (fun j => a ^ (j + 2) * c (k - j)) := by
      rw [sumC_succ_left]
      congr 1
      · simp
      · apply sumC_congr
        intro j _
        have : k + 1 - (j + 1) = k - j := by omega
        rw [this]
    have hB : sumC (k + 1) (fun j => a ^ (j + 2) * c (k - j)) =
        sumC k (fun j => a ^ (j + 2) * c (k - j)) + a ^ (k + 2) * c 0 := by
      simp [sumC]
    rw [hA, hB]
    simp only [mulLinearFactor]
    ring

private lemma newton_girard_step (a : ℂ) (c s : ℕ → ℂ)
    (hc0 : c 0 = 1)
    (hng : ∀ n : ℕ, 1 ≤ n →
      (n : ℂ) * c n + sumC n (fun j => s (j + 1) * c (n - 1 - j)) = 0) :
    (mulLinearFactor a c 0 = 1) ∧
    (∀ n : ℕ, 1 ≤ n →
      (n : ℂ) * mulLinearFactor a c n +
      sumC n (fun j => (s (j + 1) + a ^ (j + 1)) * mulLinearFactor a c (n - 1 - j)) = 0) := by
  refine ⟨by simp [mulLinearFactor, hc0], ?_⟩
  intro n hn
  cases n with
  | zero => omega
  | succ m =>
    have hsplit_sum :
        sumC (m + 1) (fun j => (s (j + 1) + a ^ (j + 1)) * mulLinearFactor a c (m - j)) =
        sumC (m + 1) (fun j => s (j + 1) * mulLinearFactor a c (m - j)) +
        sumC (m + 1) (fun j => a ^ (j + 1) * mulLinearFactor a c (m - j)) := by
      rw [← sumC_add]
      apply sumC_congr
      intro j _
      ring
    have hsub_eq : ∀ j, m + 1 - 1 - j = m - j := fun j => by omega
    have hcongr0 :
        sumC (m + 1) (fun j => (s (j + 1) + a ^ (j + 1)) * mulLinearFactor a c (m + 1 - 1 - j)) =
        sumC (m + 1) (fun j => (s (j + 1) + a ^ (j + 1)) * mulLinearFactor a c (m - j)) :=
      sumC_congr (fun j _ => by rw [hsub_eq])
    rw [hcongr0, hsplit_sum, sumC_telescope]
    have hs_part :
        sumC (m + 1) (fun j => s (j + 1) * mulLinearFactor a c (m - j)) =
        sumC (m + 1) (fun j => s (j + 1) * c (m - j)) -
        a * sumC m (fun j => s (j + 1) * c (m - 1 - j)) := by
      cases m with
      | zero =>
        simp [sumC, mulLinearFactor]
      | succ k =>
        have hlast :
            sumC (k + 2) (fun j => s (j + 1) * mulLinearFactor a c (k + 1 - j)) =
            sumC (k + 1) (fun j => s (j + 1) * mulLinearFactor a c (k + 1 - j)) +
            s (k + 2) * c 0 := by
          simp [sumC, mulLinearFactor]
        have hlast2 :
            sumC (k + 2) (fun j => s (j + 1) * c (k + 1 - j)) =
            sumC (k + 1) (fun j => s (j + 1) * c (k + 1 - j)) +
            s (k + 2) * c 0 := by
          simp [sumC]
        rw [hlast, hlast2]
        have hinner :
            sumC (k + 1) (fun j => s (j + 1) * mulLinearFactor a c (k + 1 - j)) =
            sumC (k + 1) (fun j => s (j + 1) * c (k + 1 - j)) -
            a * sumC (k + 1) (fun j => s (j + 1) * c (k - j)) := by
          rw [← sumC_mul_left, ← sumC_sub]
          apply sumC_congr
          intro j hj
          have hpos : k + 1 - j = (k - j) + 1 := by omega
          rw [hpos, mulLinearFactor]
          ring
        rw [hinner]
        have hcongr_k :
            sumC (k + 1) (fun j => s (j + 1) * c (k + 1 - 1 - j)) =
            sumC (k + 1) (fun j => s (j + 1) * c (k - j)) :=
          sumC_congr (fun j _ => by congr 1)
        rw [hcongr_k]
        ring
    rw [hs_part]
    have hng_m1 : ((m : ℂ) + 1) * c (m + 1) +
        sumC (m + 1) (fun j => s (j + 1) * c (m - j)) = 0 := by
      have h := hng (m + 1) (Nat.succ_pos m)
      have hcg : sumC (m + 1) (fun j => s (j + 1) * c (m + 1 - 1 - j)) =
          sumC (m + 1) (fun j => s (j + 1) * c (m - j)) :=
        sumC_congr (fun j _ => by rw [hsub_eq])
      rw [hcg, Nat.cast_succ] at h
      exact h
    have hng_m : (m : ℂ) * c m + sumC m (fun j => s (j + 1) * c (m - 1 - j)) = 0 := by
      cases m with
      | zero => simp [sumC]
      | succ k => exact hng (k + 1) (Nat.succ_pos k)
    simp only [mulLinearFactor, Nat.cast_succ]
    calc ((m : ℂ) + 1) * (c (m + 1) - a * c m) +
          ((sumC (m + 1) (fun j => s (j + 1) * c (m - j)) -
            a * sumC m (fun j => s (j + 1) * c (m - 1 - j))) + a * c m)
        = (((m : ℂ) + 1) * c (m + 1) + sumC (m + 1) (fun j => s (j + 1) * c (m - j))) -
          a * ((m : ℂ) * c m + sumC m (fun j => s (j + 1) * c (m - 1 - j))) := by ring
      _ = 0 - a * 0 := by rw [hng_m1, hng_m]
      _ = 0 := by ring

private lemma pairProdCoeff_newton_girard (m : ℕ) (ρ : ℕ → ℂ) :
    pairProdCoeff m ρ 0 = 1 ∧
    ∀ n : ℕ, 1 ≤ n →
      (n : ℂ) * pairProdCoeff m ρ n +
      sumC n (fun j => lehmerPartial (j + 1) m ρ * pairProdCoeff m ρ (n - 1 - j)) = 0 := by
  induction m with
  | zero =>
    refine ⟨rfl, ?_⟩
    intro n hn
    cases n with
    | zero => omega
    | succ k =>
      have hsum0 : sumC (k + 1) (fun j => lehmerPartial (j + 1) 0 ρ * pairProdCoeff 0 ρ (k + 1 - 1 - j)) = 0 := by
        have hcg : sumC (k + 1) (fun j => lehmerPartial (j + 1) 0 ρ * pairProdCoeff 0 ρ (k + 1 - 1 - j)) =
            sumC (k + 1) (fun _ => (0 : ℂ)) :=
          sumC_congr (fun j _ => by simp [lehmerPartial, sumC])
        rw [hcg]
        clear hcg
        induction (k + 1) with
        | zero => rfl
        | succ p ihp => simp [sumC, ihp]
      rw [hsum0]
      simp [pairProdCoeff]
  | succ k ih =>
    have h1 := newton_girard_step (ρ k)⁻¹ (pairProdCoeff k ρ) (fun r => lehmerPartial r k ρ)
      ih.1 ih.2
    have h2 := newton_girard_step (1 - ρ k)⁻¹
      (mulLinearFactor (ρ k)⁻¹ (pairProdCoeff k ρ))
      (fun r => lehmerPartial r k ρ + (ρ k)⁻¹ ^ r)
      h1.1 h1.2
    refine ⟨h2.1, ?_⟩
    intro n hn
    have h3 := h2.2 n hn
    have hcg :
        sumC n (fun j => (lehmerPartial (j + 1) k ρ + (ρ k)⁻¹ ^ (j + 1) + (1 - ρ k)⁻¹ ^ (j + 1)) *
          pairProdCoeff (k + 1) ρ (n - 1 - j)) =
        sumC n (fun j => lehmerPartial (j + 1) (k + 1) ρ * pairProdCoeff (k + 1) ρ (n - 1 - j)) := by
      apply sumC_congr
      intro j _
      have hlp : lehmerPartial (j + 1) (k + 1) ρ =
          lehmerPartial (j + 1) k ρ + ((ρ k)⁻¹ ^ (j + 1) + (1 - ρ k)⁻¹ ^ (j + 1)) := rfl
      rw [hlp]
      ring
    change (n : ℂ) * pairProdCoeff (k + 1) ρ n +
      sumC n (fun j => (lehmerPartial (j + 1) k ρ + (ρ k)⁻¹ ^ (j + 1) + (1 - ρ k)⁻¹ ^ (j + 1)) *
        pairProdCoeff (k + 1) ρ (n - 1 - j)) = 0 at h3
    rwa [hcg] at h3

private lemma part4 :
    ∀ (m : ℕ) (ρ : ℕ → ℂ) (n : ℕ), 1 ≤ n →
      (n : ℂ) * pairProdCoeff m ρ n +
      sumC n (fun j => lehmerPartial (j + 1) m ρ * pairProdCoeff m ρ (n - 1 - j)) = 0 :=
  fun m ρ n hn => (pairProdCoeff_newton_girard m ρ).2 n hn

/-! ## Part 5: Keiper–Li failure mechanism on the critical line -/

private lemma keiperLi_unit_circle (ρ : ℂ) (hρ : ρ ≠ 0) :
    Complex.normSq (1 - ρ⁻¹) = 1 ↔ ρ.re = 1 / 2 := by
  have h1 : 1 - ρ⁻¹ = (ρ - 1) / ρ := by
    field_simp [hρ]
  rw [h1, map_div₀]
  have hpos : 0 < Complex.normSq ρ := Complex.normSq_pos.mpr hρ
  rw [div_eq_one_iff_eq (ne_of_gt hpos)]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im]
  constructor <;> intro h <;> linarith

private lemma keiperLiTerm_critZero_eq (γ : ℝ) (n : ℕ) :
    keiperLiTerm n (critZero γ) =
      2 - ((1 - (critZero γ)⁻¹) ^ n + starRingEnd ℂ ((1 - (critZero γ)⁻¹) ^ n)) := by
  unfold keiperLiTerm
  have hconj : (1 : ℂ) - (1 - critZero γ)⁻¹ = starRingEnd ℂ (1 - (critZero γ)⁻¹) := by
    rw [one_sub_critZero, map_sub, map_one, map_inv₀]
  rw [hconj, ← map_pow]
  ring

private lemma keiperLiTerm_critZero_im (γ : ℝ) (n : ℕ) :
    (keiperLiTerm n (critZero γ)).im = 0 := by
  rw [keiperLiTerm_critZero_eq, Complex.sub_im, Complex.add_im, Complex.conj_im]
  simp

private lemma keiperLiTerm_critZero_re (γ : ℝ) (n : ℕ) :
    (keiperLiTerm n (critZero γ)).re = 2 - 2 * ((1 - (critZero γ)⁻¹) ^ n).re := by
  rw [keiperLiTerm_critZero_eq, Complex.sub_re, Complex.add_re, Complex.conj_re]
  have h2 : (2 : ℂ).re = 2 := by norm_num
  rw [h2]
  ring

private lemma keiperLiTerm_critZero_bounds (γ : ℝ) (n : ℕ) :
    0 ≤ (keiperLiTerm n (critZero γ)).re ∧ (keiperLiTerm n (critZero γ)).re ≤ 4 := by
  rw [keiperLiTerm_critZero_re]
  have hunit : Complex.normSq (1 - (critZero γ)⁻¹) = 1 :=
    (keiperLi_unit_circle (critZero γ) (critZero_ne_zero γ)).mpr (by simp [critZero])
  have hpow : Complex.normSq ((1 - (critZero γ)⁻¹) ^ n) = 1 := by
    rw [map_pow, hunit, one_pow]
  have hsq : (((1 - (critZero γ)⁻¹) ^ n).re) ^ 2 ≤ 1 := by
    have := re_sq_le_normSq ((1 - (critZero γ)⁻¹) ^ n)
    linarith
  have habs : |((1 - (critZero γ)⁻¹) ^ n).re| ≤ 1 := abs_le_of_sq_le_sq (by linarith) (by norm_num)
  have ⟨hlo, hhi⟩ := abs_le.mp habs
  constructor <;> linarith

private lemma unit_circle_hits_nonpos_re (w : ℂ)
    (hw : Complex.normSq w = 1) (him : 0 < w.im) :
    ∃ n : ℕ, 1 ≤ n ∧ (w ^ n).re ≤ 0 := by
  by_contra hall
  push Not at hall
  have hre1 : 0 < w.re := by simpa using hall 1 (le_refl 1)
  have hw_sq : w.re ^ 2 + w.im ^ 2 = 1 := by
    simpa [Complex.normSq_apply, sq] using hw
  have hre_le1 : w.re ≤ 1 := by nlinarith [sq_nonneg w.im]
  have hstep : ∀ k : ℕ,
      w.im ≤ (w ^ (k + 1)).im ∧ (w ^ (k + 1)).re ≤ w.re - (k : ℝ) * w.im ^ 2 := by
    intro k
    induction k with
    | zero =>
      simp
    | succ m ihm =>
      have hre_pos : 0 < (w ^ (m + 2)).re := hall (m + 2) (by omega)
      have hre_m_pos : 0 < (w ^ (m + 1)).re := hall (m + 1) (by omega)
      have hmul_re : (w ^ (m + 2)).re = (w ^ (m + 1)).re * w.re - (w ^ (m + 1)).im * w.im := by
        rw [pow_succ, Complex.mul_re]
      have hmul_im : (w ^ (m + 2)).im = (w ^ (m + 1)).re * w.im + (w ^ (m + 1)).im * w.re := by
        rw [pow_succ, Complex.mul_im]
      have hdec : (w ^ (m + 2)).re ≤ (w ^ (m + 1)).re - w.im ^ 2 := by
        rw [hmul_re]
        nlinarith [ihm.1]
      have hre_bound : (w ^ (m + 2)).re ≤ w.re - ((m + 1 : ℕ) : ℝ) * w.im ^ 2 := by
        rw [Nat.cast_succ]
        linarith [ihm.2]
      have him_pos : 0 < (w ^ (m + 2)).im := by
        rw [hmul_im]
        nlinarith [ihm.1]
      have hnorm_m2 : (w ^ (m + 2)).re ^ 2 + (w ^ (m + 2)).im ^ 2 = 1 := by
        have h1 : Complex.normSq (w ^ (m + 2)) = 1 := by rw [map_pow, hw, one_pow]
        simpa [Complex.normSq_apply, sq] using h1
      have hre_le_w : (w ^ (m + 2)).re ≤ w.re := by
        have hnonneg : 0 ≤ ((m + 1 : ℕ) : ℝ) * w.im ^ 2 :=
          mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
        linarith
      have him_ge : w.im ≤ (w ^ (m + 2)).im := by
        nlinarith [hw_sq, hnorm_m2]
      exact ⟨him_ge, hre_bound⟩
  obtain ⟨k, hk⟩ := exists_nat_gt_real (w.re / w.im ^ 2)
  have h1 := (hstep k).2
  have h2 : w.re < (k : ℝ) * w.im ^ 2 := (div_lt_iff₀ (sq_pos_of_pos him)).mp hk
  have h3 : 0 < (w ^ (k + 1)).re := hall (k + 1) (Nat.succ_pos k)
  linarith

private lemma keiperLiTerm_critZero_reaches_two (γ : ℝ) (hγ : 0 < γ) :
    ∃ n : ℕ, 1 ≤ n ∧ 2 ≤ (keiperLiTerm n (critZero γ)).re := by
  set w : ℂ := 1 - (critZero γ)⁻¹
  have hw : Complex.normSq w = 1 :=
    (keiperLi_unit_circle (critZero γ) (critZero_ne_zero γ)).mpr (by simp [critZero])
  have hw_im : 0 < w.im := by
    have h1 : w.im = γ / Complex.normSq (critZero γ) := by
      simp only [w, Complex.sub_im, Complex.one_im, inv_critZero_im]
      ring
    rw [h1]
    exact div_pos hγ (critZero_normSq_pos γ)
  obtain ⟨n, hn, hre⟩ := unit_circle_hits_nonpos_re w hw hw_im
  refine ⟨n, hn, ?_⟩
  rw [keiperLiTerm_critZero_re]
  linarith

private lemma part5 :
    (∀ ρ : ℂ, ρ ≠ 0 → (Complex.normSq (1 - ρ⁻¹) = 1 ↔ ρ.re = 1 / 2)) ∧
    (∀ (γ : ℝ) (n : ℕ),
      (keiperLiTerm n (critZero γ)).im = 0 ∧
      0 ≤ (keiperLiTerm n (critZero γ)).re ∧
      (keiperLiTerm n (critZero γ)).re ≤ 4) ∧
    (∀ γ : ℝ, 0 < γ →
      ∃ n : ℕ, 1 ≤ n ∧ 2 ≤ (keiperLiTerm n (critZero γ)).re) :=
  ⟨keiperLi_unit_circle,
   fun γ n => ⟨keiperLiTerm_critZero_im γ n,
     (keiperLiTerm_critZero_bounds γ n).1,
     (keiperLiTerm_critZero_bounds γ n).2⟩,
   keiperLiTerm_critZero_reaches_two⟩

end OMA.P_mo_373431

theorem OMA.solution : type_of% @OMA.S_mo_373431.main :=
  ⟨OMA.P_mo_373431.part1,
   OMA.P_mo_373431.part2a,
   OMA.P_mo_373431.part2b,
   OMA.P_mo_373431.part3,
   OMA.P_mo_373431.part4,
   OMA.P_mo_373431.part5⟩
