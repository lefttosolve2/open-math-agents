import OMAStatements.S_oeis_a289245

open OMA.S_oeis_a289245 PowerSeries Finset

private lemma sb : 5 / 2 < slope ∧ slope < 8 / 3 := by
  unfold slope; have := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5); have := Real.sqrt_nonneg 5; constructor <;> nlinarith

private lemma wt : weight 0 = 1 ∧ weight 1 = 4 ∧ weight 2 = 6 := by
  have ⟨lo, hi⟩ := sb
  have h0 : ⌊slope⌋ = 2 := Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
  have h1 : ⌊2 * slope⌋ = 5 := Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
  have h2 : ⌊3 * slope⌋ = 7 := Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
  norm_num [weight, h0, h1, h2]

private lemma df (n : ℕ) : 2 ≤ weight (n + 1) - weight n ∧ weight (n + 1) - weight n ≤ 3 := by
  set x := ((n : ℝ) + 1) * slope with hx; have ⟨lo, hi⟩ := sb
  have h1 : ⌊x + ((2 : ℤ) : ℝ)⌋ ≤ ⌊x + slope⌋ := Int.floor_mono (by push_cast; linarith)
  have h2 : ⌊x + slope⌋ ≤ ⌊x + ((3 : ℤ) : ℝ)⌋ := Int.floor_mono (by push_cast; linarith)
  rw [Int.floor_add_intCast] at h1 h2; unfold weight
  rw [← hx, show (((n + 1 : ℕ) : ℝ) + 1) * slope = x + slope by push_cast; ring]; omega

private noncomputable abbrev D := alternatingSeries weight 0
private noncomputable def sa (F : PowerSeries ℤ) := F + F * X
private noncomputable def b (n : ℕ) := coeff n (sa (sa D))
private noncomputable def t (n : ℕ) := coeff n (sa (sa (1 : PowerSeries ℤ)))

private lemma s0 (F : PowerSeries ℤ) : coeff 0 (sa F) = coeff 0 F := by simp [sa]
private lemma ss (F : PowerSeries ℤ) (n : ℕ) : coeff (n + 1) (sa F) = coeff (n + 1) F + coeff n F := by simp [sa, coeff_succ_mul_X]
private lemma dc (n : ℕ) : coeff n D = (-1 : ℤ) ^ n * weight n := by simp [alternatingSeries]

private lemma st : b 0 = 1 ∧ b 1 = -2 ∧ b 2 = -1 := by
  obtain ⟨w0, w1, w2⟩ := wt; norm_num [b, ss, s0, dc, w0, w1, w2]

private lemma cv (n : ℕ) : (∑ j ∈ range (n + 1), a j * b (n - j)) = t n := by
  have inv : generating * D = 1 := invOfUnit_mul D 1 (by rw [← coeff_zero_eq_constantCoeff_apply, dc, wt.1]; simp)
  have pr : generating * sa (sa D) = sa (sa 1) := by
    calc generating * sa (sa D) = (generating * D) * (1 + X) ^ 2 := by unfold sa; ring
      _ = sa (sa 1) := by rw [inv]; unfold sa; ring
  have h := congrArg (coeff (R := ℤ) n) pr
  rwa [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h

private lemma gr (m : ℕ) : 0 < a m ∧ (∑ j ∈ range m, a j) ≤ a m ∧ 2 * a m ≤ a (m + 1) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero =>
      obtain ⟨b0, b1, _⟩ := st; have h0 := cv 0; have h1 := cv 1
      norm_num [sum_range_succ, b0, b1, t, s0, ss, coeff_one] at h0 h1; simp [show a 0 = 1 by omega, show a 1 = 4 by omega]
    | succ n =>
      obtain ⟨pos, _, _⟩ := ih n (by omega)
      have tl : (∑ j ∈ range n, a j * b (n + 2 - j)) ≤ ∑ j ∈ range n, a j := by
        refine sum_le_sum fun j hj => ?_
        have := mem_range.mp hj
        have coef : b (n + 2 - j) ≤ 1 := by
          have f : b ((n - j) + 2) = (-1 : ℤ) ^ (n - j) * ((weight (n - j + 2) - weight (n - j + 1)) - (weight (n - j + 1) - weight (n - j))) := by
            simp only [b, ss, dc, pow_succ]; ring
          obtain ⟨_, _⟩ := df (n - j); obtain ⟨_, _⟩ := df (n - j + 1)
          change 2 ≤ weight (n - j + 2) - weight (n - j + 1) at *; change weight (n - j + 2) - weight (n - j + 1) ≤ 3 at *
          have bd : b ((n - j) + 2) ≤ 1 := by rcases neg_one_pow_eq_or ℤ (n - j) with h | h <;> rw [f, h] <;> omega
          simpa only [show n + 2 - j = (n - j) + 2 by omega] using bd
        simpa using mul_le_mul_of_nonneg_left coef (ih j (by omega)).1.le
      have eq := cv (n + 2); rw [sum_range_succ, sum_range_succ, sum_range_succ] at eq
      obtain ⟨b0, b1, b2⟩ := st
      simp only [Nat.sub_self, show n + 2 - (n + 1) = 1 by omega, show n + 2 - n = 2 by omega, b0, b1, b2, mul_one, mul_neg] at eq
      have rn : 0 ≤ t (n + 2) := by cases n <;> simp [t, ss, s0, coeff_one] <;> norm_num
      rw [sum_range_succ]; refine ⟨by omega, by omega, ?_⟩; linarith

theorem OMA.solution : type_of% @OMA.S_oeis_a289245.main := strictMono_nat_of_lt_succ fun n => by
  obtain ⟨_, _, _⟩ := gr n; omega
