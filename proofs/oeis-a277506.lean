import OMAStatements.S_oeis_a277506

namespace Proof_oeis_a277506

open Finset PowerSeries OMA.S_oeis_a277506

private def t (i : ℕ) : ℚ := if i = 0 then 0 else (i : ℚ) ^ (i - 1)

private lemma fd (k : ℕ) (hk : 2 ≤ k) :
    ∑ i ∈ range (k + 1), ((-1 : ℚ) ^ (k - i) * (k.choose i : ℚ)) * (i : ℚ) ^ (k - 1) = 0 := by
  have h := fwdDiff_iter_eq_sum_shift (1 : ℚ) (fun r : ℚ => r ^ (k - 1)) k 0
  rw [fwdDiff_iter_pow_eq_zero_of_lt (by omega)] at h
  simpa [zsmul_eq_mul] using h.symm

private lemma Ssum (k : ℕ) :
    ∑ i ∈ range (k + 1), (k.choose i : ℚ) * t i * (-(i : ℚ)) ^ (k - i) =
      if k = 1 then 1 else 0 := by
  rcases Nat.lt_or_ge k 2 with h | h
  · interval_cases k <;> simp [sum_range_succ, t]
  · rw [if_neg (by omega), ← fd k h]
    refine sum_congr rfl fun i hi => ?_
    have hi' : i ≤ k := by
      have := mem_range.1 hi
      omega
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · have : k - 1 ≠ 0 := by omega
      simp [t, this]
    · have e : (i : ℚ) ^ (k - 1) = (i : ℚ) ^ (i - 1) * (i : ℚ) ^ (k - i) := by
        rw [← pow_add]
        congr 1
        omega
      rw [neg_pow, e]
      simp only [t, if_neg (by omega : i ≠ 0)]
      ring

private lemma abel (n : ℕ) (hn : 1 ≤ n) :
    ∑ i ∈ range (n + 1), (n.choose i : ℚ) * t i * ((n : ℚ) - i) ^ (n - i) = (n : ℚ) ^ n := by
  have e : ∀ i ∈ range (n + 1), ((n : ℚ) - i) ^ (n - i) =
      ∑ m ∈ range (n + 1), (n : ℚ) ^ m * (-(i : ℚ)) ^ (n - i - m) * ((n - i).choose m : ℚ) := by
    intro i _
    rw [sub_eq_add_neg, add_pow]
    refine sum_subset (range_subset_range.2 (by omega)) fun m _ hm => ?_
    have hm' : n - i < m := by
      have := mt mem_range.2 hm
      omega
    simp [Nat.choose_eq_zero_of_lt hm']
  have inner : ∀ m ∈ range (n + 1),
      ∑ i ∈ range (n + 1), (n.choose i : ℚ) * t i *
        ((n : ℚ) ^ m * (-(i : ℚ)) ^ (n - i - m) * ((n - i).choose m : ℚ)) =
      (n.choose m : ℚ) * (n : ℚ) ^ m * (if n - m = 1 then 1 else 0) := by
    intro m hm
    have hm' : m ≤ n := by
      have := mem_range.1 hm
      omega
    rw [← Ssum (n - m), mul_sum]
    have hz : ∀ i ∈ range (n + 1), i ∉ range (n - m + 1) →
        (n.choose i : ℚ) * t i *
          ((n : ℚ) ^ m * (-(i : ℚ)) ^ (n - i - m) * ((n - i).choose m : ℚ)) = 0 := by
      intro i hi hi2
      have h1 : i ≤ n := by
        have := mem_range.1 hi
        omega
      have h2 : n - i < m := by
        have := mt mem_range.2 hi2
        omega
      rw [Nat.choose_eq_zero_of_lt h2]
      simp
    rw [← sum_subset (range_subset_range.2 (by omega : n - m + 1 ≤ n + 1)) hz]
    · refine sum_congr rfl fun i hi => ?_
      symm
      have hi' : i ≤ n - m := by
        have := mem_range.1 hi
        omega
      have hch : (n.choose m : ℚ) * ((n - m).choose i : ℚ) =
          (n.choose i : ℚ) * ((n - i).choose m : ℚ) := by
        rw [Nat.cast_choose ℚ hm', Nat.cast_choose ℚ hi', Nat.cast_choose ℚ (by omega : i ≤ n),
          Nat.cast_choose ℚ (by omega : m ≤ n - i), Nat.sub_right_comm n i m]
        have h1 : (m.factorial : ℚ) ≠ 0 := by positivity
        have h2 : (i.factorial : ℚ) ≠ 0 := by positivity
        have h3 : ((n - m).factorial : ℚ) ≠ 0 := by positivity
        have h4 : ((n - i).factorial : ℚ) ≠ 0 := by positivity
        have h5 : ((n - m - i).factorial : ℚ) ≠ 0 := by positivity
        field_simp
      rw [Nat.sub_right_comm n i m]
      linear_combination (t i * (n : ℚ) ^ m * (-(i : ℚ)) ^ (n - m - i)) * hch
  calc ∑ i ∈ range (n + 1), (n.choose i : ℚ) * t i * ((n : ℚ) - i) ^ (n - i)
      = ∑ i ∈ range (n + 1), ∑ m ∈ range (n + 1), (n.choose i : ℚ) * t i *
          ((n : ℚ) ^ m * (-(i : ℚ)) ^ (n - i - m) * ((n - i).choose m : ℚ)) := by
        refine sum_congr rfl fun i hi => ?_
        rw [e i hi, mul_sum]
    _ = ∑ m ∈ range (n + 1), (n.choose m : ℚ) * (n : ℚ) ^ m * (if n - m = 1 then 1 else 0) := by
        rw [sum_comm]
        exact sum_congr rfl inner
    _ = (n : ℚ) ^ n := by
        rw [sum_eq_single (n - 1)]
        · have h1 : n - (n - 1) = 1 := by omega
          have h2 : (n : ℚ) ^ n = (n : ℚ) * (n : ℚ) ^ (n - 1) := by
            rw [← pow_succ']
            congr 1
            omega
          have h3 : n.choose (n - 1) = n := by
            rw [Nat.choose_symm hn, Nat.choose_one_right]
          rw [if_pos h1, h2, h3]
          ring
        · intro m hm hne
          have := mem_range.1 hm
          rw [if_neg (by omega)]
          ring
        · intro h
          exact absurd (mem_range.2 (by omega)) h

private lemma solve_main : type_of% @OMA.S_oeis_a277506.main := by
  intro T hT0 hS hT n
  obtain ⟨E, hE⟩ : ∃ E : PowerSeries ℚ, E = PowerSeries.subst T (PowerSeries.exp ℚ) := ⟨_, rfl⟩
  rw [← hE] at hT
  have hc0 : coeff 0 T = 0 := by
    rw [coeff_zero_eq_constantCoeff_apply]
    exact hT0
  have hE0 : PowerSeries.constantCoeff E = 1 := by
    have h1 : PowerSeries.subst T (PowerSeries.exp ℚ - 1) = E - 1 := by
      rw [hE, ← PowerSeries.coe_substAlgHom hS, map_sub, map_one]
    have h2 : PowerSeries.constantCoeff (PowerSeries.subst T (PowerSeries.exp ℚ - 1)) = 0 :=
      PowerSeries.constantCoeff_subst_eq_zero hT0 _ (by simp)
    rw [h1] at h2
    simpa [sub_eq_zero] using h2
  have hD : derivative ℚ T = E + T * derivative ℚ T := by
    have hdE : derivative ℚ E = E * derivative ℚ T := by
      rw [hE, PowerSeries.derivative_subst hS, PowerSeries.derivative_exp]
    have h := congrArg (derivative ℚ) hT
    rw [Derivation.leibniz, PowerSeries.derivative_X, hdE] at h
    calc derivative ℚ T = X * (E * derivative ℚ T) + E := by simpa using h
      _ = E + (X * E) * derivative ℚ T := by ring
      _ = E + T * derivative ℚ T := by rw [← hT]
  have hXD : ∀ m, coeff m (X * derivative ℚ T) = (m : ℚ) * coeff m T := by
    intro m
    cases m with
    | zero => simp
    | succ m =>
      rw [coeff_succ_X_mul, coeff_derivative]
      push_cast
      ring
  have hODE : X * derivative ℚ T = T + T * (X * derivative ℚ T) := by
    calc X * derivative ℚ T = X * (E + T * derivative ℚ T) := by rw [← hD]
      _ = X * E + T * (X * derivative ℚ T) := by ring
      _ = T + T * (X * derivative ℚ T) := by rw [← hT]
  have hc1 : coeff 1 T = 1 := by
    have h := congrArg (coeff (0 + 1)) hT
    rw [coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply, hE0] at h
    simpa using h
  have hc : ∀ m, coeff m T = t m / (m.factorial : ℚ) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      rcases Nat.lt_or_ge m 2 with h | h
      · interval_cases m
        · rw [hc0]
          simp [t]
        · rw [hc1]
          simp [t]
      · have h1 := congrArg (coeff m) hODE
        rw [hXD, map_add, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j => coeff i T * coeff j (X * derivative ℚ T)), sum_range_succ] at h1
        simp only [hXD, Nat.sub_self, Nat.cast_zero, zero_mul, mul_zero, add_zero] at h1
        have hsum : ∑ i ∈ range m, coeff i T * (((m - i : ℕ) : ℚ) * coeff (m - i) T) =
            ((m : ℚ) ^ m - (m : ℚ) ^ (m - 1)) / m.factorial := by
          have hab := abel m (by omega)
          rw [sum_range_succ] at hab
          have ht : t m = (m : ℚ) ^ (m - 1) := by
            simp only [t, if_neg (by omega : m ≠ 0)]
          have hthis : ∑ i ∈ range m, (m.choose i : ℚ) * t i * ((m : ℚ) - i) ^ (m - i) =
              (m : ℚ) ^ m - (m : ℚ) ^ (m - 1) := by
            rw [ht] at hab
            simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero,
              mul_one] at hab
            linarith
          rw [← hthis, sum_div]
          refine sum_congr rfl fun i hi => ?_
          have hi' : i < m := mem_range.1 hi
          rcases Nat.eq_zero_or_pos i with rfl | hpos
          · simp [t, hc0]
          · rw [ih i hi', ih (m - i) (by omega)]
            have hmi : m - i ≠ 0 := by omega
            have e1 : t (m - i) = ((m : ℚ) - i) ^ (m - i - 1) := by
              simp only [t, if_neg hmi, Nat.cast_sub hi'.le]
            have e2 : ((m : ℚ) - i) ^ (m - i) = ((m : ℚ) - i) * ((m : ℚ) - i) ^ (m - i - 1) := by
              rw [← pow_succ']
              congr 1
              omega
            rw [e1, e2, Nat.cast_choose ℚ hi'.le, Nat.cast_sub hi'.le]
            have f1 : (i.factorial : ℚ) ≠ 0 := by positivity
            have f2 : ((m - i).factorial : ℚ) ≠ 0 := by positivity
            have f3 : (m.factorial : ℚ) ≠ 0 := by positivity
            field_simp
        rw [hsum] at h1
        have ht : t m = (m : ℚ) ^ (m - 1) := by
          simp only [t, if_neg (by omega : m ≠ 0)]
        have hmm : (m : ℚ) ^ m = (m : ℚ) * (m : ℚ) ^ (m - 1) := by
          rw [← pow_succ']
          congr 1
          omega
        rw [hmm] at h1
        have hm1 : (m : ℚ) - 1 ≠ 0 := by
          have : (2 : ℚ) ≤ (m : ℚ) := by exact_mod_cast h
          intro h0
          linarith
        have key : ((m : ℚ) - 1) *
            (coeff m T - (m : ℚ) ^ (m - 1) / (m.factorial : ℚ)) = 0 := by
          linear_combination h1
        rw [ht]
        rcases mul_eq_zero.1 key with h0 | h0
        · exact absurd h0 hm1
        · exact sub_eq_zero.1 h0
  have hU : ∀ k, coeff k (1 + X * derivative ℚ T) = (k : ℚ) ^ k / k.factorial := by
    intro k
    rw [map_add, hXD, hc, coeff_one]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [t]
    · have hkk : (k : ℚ) ^ k = k * (k : ℚ) ^ (k - 1) := by
        rw [← pow_succ']
        congr 1
        omega
      rw [if_neg (by omega), hkk]
      simp only [t, if_neg (by omega : k ≠ 0)]
      ring
  have hV : ((1 - T) * (1 - X))⁻¹ =
      PowerSeries.mk (fun n => ∑ k ∈ range (n + 1), (k : ℚ) ^ k / k.factorial) := by
    rw [PowerSeries.inv_eq_iff_mul_eq_one (by simp [hT0])]
    have h2 : PowerSeries.mk (fun n => ∑ k ∈ range (n + 1), (k : ℚ) ^ k / k.factorial) * (1 - X) =
        1 + X * derivative ℚ T := by
      ext k
      rw [mul_sub, mul_one, map_sub, hU]
      cases k with
      | zero => simp
      | succ k =>
        rw [coeff_succ_mul_X, coeff_mk, coeff_mk, sum_range_succ _ (k + 1)]
        ring
    calc PowerSeries.mk (fun n => ∑ k ∈ range (n + 1), (k : ℚ) ^ k / k.factorial) *
          ((1 - T) * (1 - X))
        = (PowerSeries.mk (fun n => ∑ k ∈ range (n + 1), (k : ℚ) ^ k / k.factorial) * (1 - X)) *
          (1 - T) := by ring
      _ = 1 := by
        rw [h2]
        linear_combination hODE
  rw [hV, coeff_mk, a, mul_sum]
  push_cast
  refine sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n := by
    have := mem_range.1 hk
    omega
  have hfac := Nat.factorial_mul_descFactorial (Nat.sub_le n k)
  rw [Nat.sub_sub_self hk'] at hfac
  rw [← hfac]
  push_cast
  have f1 : (k.factorial : ℚ) ≠ 0 := by positivity
  field_simp

end Proof_oeis_a277506

theorem OMA.solution : type_of% @OMA.S_oeis_a277506.main := Proof_oeis_a277506.solve_main
