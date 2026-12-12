import OMAStatements.S_oeis_a288236
open PowerSeries

noncomputable abbrev r0 : ℝ := -4 / 5 + Real.sqrt 6

lemma q0 : (16494 / 10000 : ℝ) < r0 := by
  have hsq : (24494 / 10000 : ℝ) ^ 2 < 6 := by norm_num
  have hsqrt : (24494 / 10000 : ℝ) < Real.sqrt 6 := Real.lt_sqrt_of_sq_lt hsq
  dsimp [r0]
  linarith

lemma q1 : r0 < (16495 / 10000 : ℝ) := by
  have hsq : (6 : ℝ) < (24495 / 10000 : ℝ) ^ 2 := by norm_num
  have hsqrt : Real.sqrt 6 < (24495 / 10000 : ℝ) := Real.sqrt_lt' (by norm_num) |>.mpr hsq
  dsimp [r0]
  linarith

lemma q2 (k : ℕ) (z : ℤ)
    (h1 : (z : ℝ) ≤ ((k : ℝ) + 1) * (16494 / 10000))
    (h2 : ((k : ℝ) + 1) * (16495 / 10000) ≤ (z : ℝ) + 1) :
    OMA.S_oeis_a288236.weight r0 k = (z : ℚ) := by
  unfold OMA.S_oeis_a288236.weight
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hlow : (z : ℝ) ≤ ((k : ℝ) + 1) * r0 :=
    h1.trans (mul_le_mul_of_nonneg_left q0.le hk.le)
  have hhigh : ((k : ℝ) + 1) * r0 < (z : ℝ) + 1 :=
    (mul_lt_mul_of_pos_left q1 hk).trans_le h2
  rw [Int.floor_eq_iff.mpr ⟨hlow, hhigh⟩]

lemma q3 : OMA.S_oeis_a288236.weight r0 0 = 1 := by
  apply q2 0 1 <;> norm_num

lemma q4 : OMA.S_oeis_a288236.weight r0 1 = 3 := by
  apply q2 1 3 <;> norm_num

lemma q5 : OMA.S_oeis_a288236.weight r0 2 = 4 := by
  apply q2 2 4 <;> norm_num

lemma q6 : OMA.S_oeis_a288236.weight r0 3 = 6 := by
  apply q2 3 6 <;> norm_num

lemma q7 : OMA.S_oeis_a288236.weight r0 4 = 8 := by
  apply q2 4 8 <;> norm_num

lemma q8 : OMA.S_oeis_a288236.weight r0 5 = 9 := by
  apply q2 5 9 <;> norm_num

lemma q9 : OMA.S_oeis_a288236.weight r0 6 = 11 := by
  apply q2 6 11 <;> norm_num

lemma qa : OMA.S_oeis_a288236.weight r0 7 = 13 := by
  apply q2 7 13 <;> norm_num

lemma qb : OMA.S_oeis_a288236.weight r0 8 = 14 := by
  apply q2 8 14 <;> norm_num

lemma qc : OMA.S_oeis_a288236.weight r0 9 = 16 := by
  apply q2 9 16 <;> norm_num

lemma qd : OMA.S_oeis_a288236.weight r0 10 = 18 := by
  apply q2 10 18 <;> norm_num

lemma qe : OMA.S_oeis_a288236.weight r0 11 = 19 := by
  apply q2 11 19 <;> norm_num

lemma qf : OMA.S_oeis_a288236.weight r0 12 = 21 := by
  apply q2 12 21 <;> norm_num

lemma qg : OMA.S_oeis_a288236.weight r0 13 = 23 := by
  apply q2 13 23 <;> norm_num

lemma qh : OMA.S_oeis_a288236.weight r0 14 = 24 := by
  apply q2 14 24 <;> norm_num

lemma qi : OMA.S_oeis_a288236.weight r0 15 = 26 := by
  apply q2 15 26 <;> norm_num

lemma qj : OMA.S_oeis_a288236.weight r0 16 = 28 := by
  apply q2 16 28 <;> norm_num

lemma qk : OMA.S_oeis_a288236.weight r0 17 = 29 := by
  apply q2 17 29 <;> norm_num

lemma ql : OMA.S_oeis_a288236.weight r0 18 = 31 := by
  apply q2 18 31 <;> norm_num

lemma qm (k : ℕ) :
    1 ≤ OMA.S_oeis_a288236.weight r0 (k + 1) - OMA.S_oeis_a288236.weight r0 k ∧
    OMA.S_oeis_a288236.weight r0 (k + 1) - OMA.S_oeis_a288236.weight r0 k ≤ 2 := by
  unfold OMA.S_oeis_a288236.weight
  have hr1 : (1 : ℝ) < r0 := by linarith [q0]
  have hr2 : r0 < (2 : ℝ) := by linarith [q1]
  set x : ℝ := ((k : ℝ) + 1) * r0
  have hnext : (((k + 1 : ℕ) : ℝ) + 1) * r0 = x + r0 := by
    push_cast
    dsimp [x]
    ring
  rw [hnext]
  have hfl : (⌊x⌋ : ℝ) ≤ x := Int.floor_le x
  have hfl_lt : x < (⌊x⌋ : ℝ) + 1 := Int.lt_floor_add_one x
  have hlow_int : ⌊x⌋ + 1 ≤ ⌊x + r0⌋ := by
    rw [Int.le_floor]
    push_cast
    linarith
  have hhigh_int : ⌊x + r0⌋ ≤ ⌊x⌋ + 2 := by
    have hlt : ⌊x + r0⌋ < ⌊x⌋ + 3 := by
      rw [Int.floor_lt]
      push_cast
      linarith
    omega
  constructor
  · exact_mod_cast (by omega : (1 : ℤ) ≤ ⌊x + r0⌋ - ⌊x⌋)
  · exact_mod_cast (by omega : ⌊x + r0⌋ - ⌊x⌋ ≤ 2)

noncomputable def D : PowerSeries ℚ := OMA.S_oeis_a288236.denominator r0
noncomputable def P : PowerSeries ℚ := (1 + X) * (1 + X ^ 3)
noncomputable def D1 : PowerSeries ℚ := (1 + X) * D
noncomputable def H : PowerSeries ℚ := (1 + X ^ 3) * D1
noncomputable def C : PowerSeries ℚ := H⁻¹

lemma qn : H = P * D := by
  unfold H D1 P
  rw [← mul_assoc, mul_comm (1 + X ^ 3) (1 + X)]

lemma qo (n : ℕ) :
    coeff n D = (-1 : ℚ) ^ n * OMA.S_oeis_a288236.weight r0 n := by
  unfold D OMA.S_oeis_a288236.denominator
  simp

lemma qp : coeff 0 D1 = 1 := by
  unfold D1
  rw [add_mul, one_mul, map_add, show (X : PowerSeries ℚ) * D = X ^ 1 * D by rw [pow_one]]
  rw [coeff_X_pow_mul']
  simp [qo, q3]

lemma qq (n : ℕ) :
    coeff (n + 1) D1 = (-1 : ℚ) ^ (n + 1) * (OMA.S_oeis_a288236.weight r0 (n + 1) - OMA.S_oeis_a288236.weight r0 n) := by
  unfold D1
  rw [add_mul, one_mul, map_add, show (X : PowerSeries ℚ) * D = X ^ 1 * D by rw [pow_one]]
  rw [coeff_X_pow_mul']
  simp only [Nat.one_le_iff_ne_zero, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false,
    not_false_eq_true, ↓reduceIte, Nat.add_sub_cancel, qo]
  rw [pow_succ]
  ring

lemma qr {k : ℕ} (hk : k < 3) : coeff k H = coeff k D1 := by
  unfold H
  rw [add_mul, one_mul, map_add, coeff_X_pow_mul', if_neg (not_le.mpr hk), add_zero]

lemma qs (m : ℕ) :
    coeff (m + 3) H = coeff (m + 3) D1 + coeff m D1 := by
  unfold H
  rw [add_mul, one_mul, map_add, coeff_X_pow_mul', if_pos (Nat.le_add_left 3 m), Nat.add_sub_cancel]

lemma qt : coeff 0 H = 1 := by
  rw [qr (by omega), qp]

lemma qu : coeff 1 H = -2 := by
  rw [qr (by omega), qq 0, q3, q4]
  norm_num

lemma qv : coeff 2 H = 1 := by
  rw [qr (by omega), qq 1, q4, q5]
  norm_num

lemma qw : coeff 3 H = -1 := by
  rw [qs 0, qq 2, qp, q5, q6]
  norm_num

lemma qx (k : ℕ) (hk1 : 4 ≤ k) (hk2 : k ≤ 18) : coeff k H = 0 := by
  rcases eq_or_ne k 4 with rfl | h4
  · rw [qs 1, qq 3, qq 0, q3, q4, q6, q7]; norm_num
  rcases eq_or_ne k 5 with rfl | h5
  · rw [qs 2, qq 4, qq 1, q4, q5, q7, q8]; norm_num
  rcases eq_or_ne k 6 with rfl | h6
  · rw [qs 3, qq 5, qq 2, q5, q6, q8, q9]; norm_num
  rcases eq_or_ne k 7 with rfl | h7
  · rw [qs 4, qq 6, qq 3, q6, q7, q9, qa]; norm_num
  rcases eq_or_ne k 8 with rfl | h8
  · rw [qs 5, qq 7, qq 4, q7, q8, qa, qb]; norm_num
  rcases eq_or_ne k 9 with rfl | h9
  · rw [qs 6, qq 8, qq 5, q8, q9, qb, qc]; norm_num
  rcases eq_or_ne k 10 with rfl | h10
  · rw [qs 7, qq 9, qq 6, q9, qa, qc, qd]; norm_num
  rcases eq_or_ne k 11 with rfl | h11
  · rw [qs 8, qq 10, qq 7, qa, qb, qd, qe]; norm_num
  rcases eq_or_ne k 12 with rfl | h12
  · rw [qs 9, qq 11, qq 8, qb, qc, qe, qf]; norm_num
  rcases eq_or_ne k 13 with rfl | h13
  · rw [qs 10, qq 12, qq 9, qc, qd, qf, qg]; norm_num
  rcases eq_or_ne k 14 with rfl | h14
  · rw [qs 11, qq 13, qq 10, qd, qe, qg, qh]; norm_num
  rcases eq_or_ne k 15 with rfl | h15
  · rw [qs 12, qq 14, qq 11, qe, qf, qh, qi]; norm_num
  rcases eq_or_ne k 16 with rfl | h16
  · rw [qs 13, qq 15, qq 12, qf, qg, qi, qj]; norm_num
  rcases eq_or_ne k 17 with rfl | h17
  · rw [qs 14, qq 16, qq 13, qg, qh, qj, qk]; norm_num
  have h18 : k = 18 := by omega
  subst h18
  rw [qs 15, qq 17, qq 14, qh, qi, qk, ql]
  norm_num

lemma qy (k : ℕ) (hk : 4 ≤ k) : |coeff k H| ≤ 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [show m + 4 = (m + 1) + 3 by omega, qs (m + 1)]
  rw [show m + 1 + 3 = (m + 3) + 1 by omega, qq (m + 3), qq m]
  obtain ⟨h1a, h1b⟩ := qm (m + 3)
  obtain ⟨h2a, h2b⟩ := qm m
  have hp : (-1 : ℚ) ^ (m + 3 + 1) = - ((-1 : ℚ) ^ (m + 1)) := by
    rw [show m + 3 + 1 = m + 1 + 3 by omega, pow_add]
    norm_num
  rw [hp]
  have hlin : -((-1 : ℚ) ^ (m + 1)) * (OMA.S_oeis_a288236.weight r0 (m + 3 + 1) - OMA.S_oeis_a288236.weight r0 (m + 3)) +
      (-1 : ℚ) ^ (m + 1) * (OMA.S_oeis_a288236.weight r0 (m + 1) - OMA.S_oeis_a288236.weight r0 m) =
      (-1 : ℚ) ^ (m + 1) * ((OMA.S_oeis_a288236.weight r0 (m + 1) - OMA.S_oeis_a288236.weight r0 m) -
        (OMA.S_oeis_a288236.weight r0 (m + 3 + 1) - OMA.S_oeis_a288236.weight r0 (m + 3))) := by
    ring
  rw [hlin, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_le]
  constructor <;> linarith

lemma qz : H * C = 1 := by
  apply PowerSeries.mul_inv_cancel
  rw [← coeff_zero_eq_constantCoeff, qt]
  norm_num

lemma qA : D⁻¹ = P * C := by
  have hD : D * D⁻¹ = 1 := by
    apply PowerSeries.mul_inv_cancel
    rw [← coeff_zero_eq_constantCoeff, qo, q3]
    norm_num
  have hPC : D * (P * C) = 1 := by
    rw [← mul_assoc, mul_comm D P, ← qn, qz]
  calc D⁻¹ = D⁻¹ * 1 := (mul_one D⁻¹).symm
    _ = D⁻¹ * (D * (P * C)) := by rw [hPC]
    _ = (D⁻¹ * D) * (P * C) := (mul_assoc _ _ _).symm
    _ = 1 * (P * C) := by rw [mul_comm D⁻¹ D, hD]
    _ = P * C := one_mul _

noncomputable def c (n : ℕ) : ℚ := coeff n C

lemma c_0 : c 0 = 1 := by
  have h := congr_arg (coeff 0) qz
  rw [coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton] at h
  change coeff 0 H * c 0 = coeff 0 (1 : PowerSeries ℚ) at h
  rw [qt, coeff_zero_one, one_mul] at h
  exact h

lemma c_rec (n : ℕ) (hn : 1 ≤ n) :
    c n = - ∑ k ∈ Finset.Icc 1 n, coeff k H * c (n - k) := by
  have h := congr_arg (coeff n) qz
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i H * coeff j C)] at h
  have h0 : coeff n (1 : PowerSeries ℚ) = 0 := by
    rw [coeff_one, if_neg (by omega)]
  rw [h0, Finset.sum_range_succ'] at h
  simp only [Nat.sub_zero, qt, one_mul] at h
  have hsum : ∑ x ∈ Finset.range n, coeff (x + 1) H * coeff (n - (x + 1)) C =
      ∑ k ∈ Finset.Icc 1 n, coeff k H * c (n - k) := by
    apply Finset.sum_bij (fun x _ => x + 1)
    · intro x hx
      rw [Finset.mem_range] at hx
      rw [Finset.mem_Icc]
      omega
    · intro x _ y _ hxy
      omega
    · intro k hk
      rw [Finset.mem_Icc] at hk
      refine ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro x _
      rfl
  rw [hsum] at h
  change _ + c n = 0 at h
  linarith

lemma c_1 : c 1 = 2 := by
  rw [c_rec 1 (by omega)]
  norm_num [Finset.Icc_self, qu, c_0]

lemma c_2 : c 2 = 3 := by
  rw [c_rec 2 (by omega)]
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  rw [hIcc, Finset.sum_pair (by omega)]
  norm_num [qu, qv, c_1, c_0]

lemma c_3 : c 3 = 5 := by
  rw [c_rec 3 (by omega)]
  have hIcc : Finset.Icc 1 3 = {1, 2, 3} := by decide
  rw [hIcc, Finset.sum_insert (by decide), Finset.sum_pair (by omega)]
  norm_num [qu, qv, qw, c_2, c_1, c_0]

lemma qB (n : ℕ) (hn : 4 ≤ n) :
    c n = 2 * c (n - 1) - c (n - 2) + c (n - 3) - ∑ k ∈ Finset.Icc 19 n, coeff k H * c (n - k) := by
  rw [c_rec n (by omega)]
  have hsplit1 : Finset.Icc 1 n = {1, 2, 3} ∪ Finset.Icc 4 n := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    omega
  have hdisj1 : Disjoint ({1, 2, 3} : Finset ℕ) (Finset.Icc 4 n) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk1
    simp only [Finset.mem_Icc] at hk2
    omega
  rw [hsplit1, Finset.sum_union hdisj1]
  have h123 : ∑ k ∈ ({1, 2, 3} : Finset ℕ), coeff k H * c (n - k) =
      -2 * c (n - 1) + c (n - 2) - c (n - 3) := by
    rw [Finset.sum_insert (by decide), Finset.sum_pair (by omega), qu, qv, qw]
    ring
  have htail : ∑ k ∈ Finset.Icc 4 n, coeff k H * c (n - k) =
      ∑ k ∈ Finset.Icc 19 n, coeff k H * c (n - k) := by
    by_cases h19 : n < 19
    · have hzero1 : ∑ k ∈ Finset.Icc 4 n, coeff k H * c (n - k) = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        rw [Finset.mem_Icc] at hk
        rw [qx k hk.1 (by omega), zero_mul]
      have hzero2 : ∑ k ∈ Finset.Icc 19 n, coeff k H * c (n - k) = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        rw [Finset.mem_Icc] at hk
        omega
      rw [hzero1, hzero2]
    · have hle : 19 ≤ n := by omega
      have hsplit2 : Finset.Icc 4 n = Finset.Icc 4 18 ∪ Finset.Icc 19 n := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_union]
        omega
      have hdisj2 : Disjoint (Finset.Icc 4 18) (Finset.Icc 19 n) := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        simp only [Finset.mem_Icc] at hk1 hk2
        omega
      rw [hsplit2, Finset.sum_union hdisj2]
      have hzero : ∑ k ∈ Finset.Icc 4 18, coeff k H * c (n - k) = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        rw [Finset.mem_Icc] at hk
        rw [qx k hk.1 hk.2, zero_mul]
      rw [hzero, zero_add]
  rw [h123, htail]
  ring

lemma qC (m : ℕ) :
    ∑ i ∈ Finset.range m, (2 / 3 : ℚ) ^ i ≤ 3 := by
  have h : ∑ i ∈ Finset.range m, (2 / 3 : ℚ) ^ i = 3 * (1 - (2 / 3 : ℚ) ^ m) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  rw [h]
  have hpos : (0 : ℚ) ≤ (2 / 3 : ℚ) ^ m := by positivity
  linarith

lemma qD :
    ∀ n : ℕ, 0 < c n ∧ (1 ≤ n → (3 / 2 : ℚ) * c (n - 1) ≤ c n ∧ c n ≤ 2 * c (n - 1)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · exact ⟨by rw [c_0]; norm_num, fun h => by omega⟩
    rcases eq_or_ne n 1 with rfl | hn1
    · exact ⟨by rw [c_1]; norm_num, fun _ => by rw [c_1, c_0]; norm_num⟩
    rcases eq_or_ne n 2 with rfl | hn2
    · exact ⟨by rw [c_2]; norm_num, fun _ => by rw [c_2, c_1]; norm_num⟩
    rcases eq_or_ne n 3 with rfl | hn3
    · exact ⟨by rw [c_3]; norm_num, fun _ => by rw [c_3, c_2]; norm_num⟩
    have hn4 : 4 ≤ n := by omega
    have hprev1 := ih (n - 1) (by omega)
    have hprev2 := ih (n - 2) (by omega)
    have hprev3 := ih (n - 3) (by omega)
    have hc1_pos : 0 < c (n - 1) := hprev1.1
    have hc1_bnd := hprev1.2 (by omega)
    have hc2_bnd := hprev2.2 (by omega)
    rw [show n - 1 - 1 = n - 2 by omega] at hc1_bnd
    rw [show n - 2 - 1 = n - 3 by omega] at hc2_bnd
    have hc2_l : (1 / 2 : ℚ) * c (n - 1) ≤ c (n - 2) := by linarith [hc1_bnd.2]
    have hc2_u : c (n - 2) ≤ (2 / 3 : ℚ) * c (n - 1) := by linarith [hc1_bnd.1]
    have hc3_l : (1 / 4 : ℚ) * c (n - 1) ≤ c (n - 3) := by linarith [hc2_bnd.2]
    have hc3_u : c (n - 3) ≤ (4 / 9 : ℚ) * c (n - 1) := by linarith [hc2_bnd.1]
    have hback : ∀ i : ℕ, i ≤ n - 1 → c (n - 1 - i) ≤ (2 / 3 : ℚ) ^ i * c (n - 1) := by
      intro i hi
      induction i with
      | zero => simp
      | succ i ihi =>
        have hi' : i ≤ n - 1 := by omega
        have hstep := (ih (n - 1 - i) (by omega)).2 (by omega)
        have hle : c (n - 1 - (i + 1)) ≤ (2 / 3 : ℚ) * c (n - 1 - i) := by
          rw [show n - 1 - (i + 1) = (n - 1 - i) - 1 by omega]
          linarith [hstep.1]
        calc c (n - 1 - (i + 1)) ≤ (2 / 3 : ℚ) * c (n - 1 - i) := hle
          _ ≤ (2 / 3 : ℚ) * ((2 / 3 : ℚ) ^ i * c (n - 1)) :=
            mul_le_mul_of_nonneg_left (ihi hi') (by norm_num)
          _ = (2 / 3 : ℚ) ^ (i + 1) * c (n - 1) := by rw [← mul_assoc, ← pow_succ']
    have htail_abs : |∑ k ∈ Finset.Icc 19 n, coeff k H * c (n - k)| ≤ (1 / 100 : ℚ) * c (n - 1) := by
      by_cases h19 : n < 19
      · have hzero : ∑ k ∈ Finset.Icc 19 n, coeff k H * c (n - k) = 0 := by
          apply Finset.sum_eq_zero
          intro k hk
          rw [Finset.mem_Icc] at hk
          omega
        rw [hzero, abs_zero]
        positivity
      · have hle19 : 19 ≤ n := by omega
        calc |∑ k ∈ Finset.Icc 19 n, coeff k H * c (n - k)|
            ≤ ∑ k ∈ Finset.Icc 19 n, |coeff k H * c (n - k)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ k ∈ Finset.Icc 19 n, (2 / 3 : ℚ) ^ (k - 1) * c (n - 1) := by
              apply Finset.sum_le_sum
              intro k hk
              rw [Finset.mem_Icc] at hk
              have hc_nk_pos : 0 < c (n - k) := (ih (n - k) (by omega)).1
              have hH : |coeff k H| ≤ 1 := qy k (by omega)
              rw [abs_mul, abs_of_pos hc_nk_pos]
              have hle_ck : c (n - k) ≤ (2 / 3 : ℚ) ^ (k - 1) * c (n - 1) := by
                rw [show n - k = n - 1 - (k - 1) by omega]
                exact hback (k - 1) (by omega)
              calc |coeff k H| * c (n - k) ≤ 1 * c (n - k) :=
                    mul_le_mul_of_nonneg_right hH hc_nk_pos.le
                _ = c (n - k) := one_mul _
                _ ≤ (2 / 3 : ℚ) ^ (k - 1) * c (n - 1) := hle_ck
          _ = (∑ k ∈ Finset.Icc 19 n, (2 / 3 : ℚ) ^ (k - 1)) * c (n - 1) := by
              rw [← Finset.sum_mul]
          _ ≤ (1 / 100 : ℚ) * c (n - 1) := by
              apply mul_le_mul_of_nonneg_right _ hc1_pos.le
              have hsum_shift : ∑ k ∈ Finset.Icc 19 n, (2 / 3 : ℚ) ^ (k - 1) =
                  (2 / 3 : ℚ) ^ 18 * ∑ j ∈ Finset.range (n - 18), (2 / 3 : ℚ) ^ j := by
                rw [Finset.mul_sum]
                apply Finset.sum_bij (fun k _ => k - 19)
                · intro k hk
                  rw [Finset.mem_Icc] at hk
                  rw [Finset.mem_range]
                  omega
                · intro k1 hk1 k2 hk2 heq
                  rw [Finset.mem_Icc] at hk1 hk2
                  omega
                · intro j hj
                  rw [Finset.mem_range] at hj
                  refine ⟨j + 19, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
                · intro k hk
                  rw [Finset.mem_Icc] at hk
                  rw [← pow_add, show 18 + (k - 19) = k - 1 by omega]
              rw [hsum_shift]
              exact (mul_le_mul_of_nonneg_left (qC (n - 18)) (by positivity)).trans (by norm_num)
    rw [abs_le] at htail_abs
    have hrec := qB n hn4
    have hlow : (3 / 2 : ℚ) * c (n - 1) ≤ c n := by linarith [htail_abs.2]
    have hhigh : c n ≤ 2 * c (n - 1) := by linarith [htail_abs.1]
    have hpos : 0 < c n := by linarith
    exact ⟨hpos, fun _ => ⟨hlow, hhigh⟩⟩

lemma qE : StrictMono c := by
  apply strictMono_nat_of_lt_succ
  intro n
  have h := qD (n + 1)
  have hpos := (qD n).1
  have hratio := (h.2 (by omega)).1
  simp only [Nat.add_sub_cancel] at hratio
  linarith

lemma qF (n : ℕ) :
    OMA.S_oeis_a288236.a r0 n =
      c n + (if 1 ≤ n then c (n - 1) else 0) +
      (if 3 ≤ n then c (n - 3) else 0) + (if 4 ≤ n then c (n - 4) else 0) := by
  unfold OMA.S_oeis_a288236.a
  change coeff n D⁻¹ = _
  rw [qA]
  have hP : P = 1 + X ^ 1 + X ^ 3 + X ^ 4 := by
    unfold P
    rw [add_mul, mul_add, mul_add, one_mul, one_mul, mul_one, pow_one]
    rw [show (X : PowerSeries ℚ) * X ^ 3 = X ^ 4 by rw [← pow_succ']]
    abel
  rw [hP, add_mul, add_mul, add_mul, one_mul, map_add, map_add, map_add]
  rw [coeff_X_pow_mul' C 1 n, coeff_X_pow_mul' C 3 n, coeff_X_pow_mul' C 4 n]
  rfl

theorem OMA.solution : type_of% @OMA.S_oeis_a288236.main := by
  apply strictMono_nat_of_lt_succ
  intro n
  change OMA.S_oeis_a288236.a r0 n <
    OMA.S_oeis_a288236.a r0 (n + 1)
  rw [qF n, qF (n + 1)]
  have h0 : c n < c (n + 1) :=
    qE (Nat.lt_succ_self n)
  have h1 : (if 1 ≤ n then c (n - 1) else 0) ≤
      (if 1 ≤ n + 1 then c (n + 1 - 1) else 0) := by
    split_ifs with hle1 hle2
    · exact (qE (by omega)).le
    · omega
    · exact (qD (n + 1 - 1)).1.le
    · exact le_rfl
  have h3 : (if 3 ≤ n then c (n - 3) else 0) ≤
      (if 3 ≤ n + 1 then c (n + 1 - 3) else 0) := by
    split_ifs with hle1 hle2
    · exact (qE (by omega)).le
    · omega
    · exact (qD (n + 1 - 3)).1.le
    · exact le_rfl
  have h4 : (if 4 ≤ n then c (n - 4) else 0) ≤
      (if 4 ≤ n + 1 then c (n + 1 - 4) else 0) := by
    split_ifs with hle1 hle2
    · exact (qE (by omega)).le
    · omega
    · exact (qD (n + 1 - 4)).1.le
    · exact le_rfl
  linarith
