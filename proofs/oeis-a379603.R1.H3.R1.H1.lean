import OMAReductions.R_oeis_a379603_R1_H3_R1

-- Proof of oeis-a379603.R1.H3.R1.H1
-- Credit: @tarnhold

/-! Leading-digit obstruction restricting `q = k^2 / 10^(2n+1)` to `{2, 3, 22, 25, 27}`. -/

open OMA.S_oeis_a379603 OMA.R_oeis_a379603_R1

namespace OeisA379603H1Proof

private def allLe3 (x : ℕ) : Bool :=
  (Nat.digits 10 x).all fun d => decide (d ≤ 3)

private def checkQuotients : Bool :=
  (List.range 28).all fun q =>
    if q == 2 || q == 3 || q == 22 || q == 25 || q == 27 then true
    else
      (List.range 3400).all fun x =>
        !(allLe3 x && decide (400000 * (3 * q + 2) ≤ 3 * (x + 2) ^ 2) &&
          decide (x ^ 2 < 400000 * (q + 1)))

private lemma checkQuotients_true : checkQuotients = true := by decide +kernel

private lemma allLe3_of_div_le3 :
    ∀ x : ℕ, (∀ i : ℕ, x / 10 ^ i % 10 ≤ 3) → allLe3 x = true := by
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro hx
    unfold allLe3
    rcases Nat.eq_zero_or_pos x with rfl | hxpos
    · simp
    · rw [Nat.digits_def' (by decide : 1 < 10) hxpos, List.all_cons, Bool.and_eq_true]
      refine ⟨?_, ?_⟩
      · simp only [decide_eq_true_eq]
        simpa using hx 0
      · apply ih (x / 10) (Nat.div_lt_self hxpos (by decide))
        intro i
        rw [Nat.div_div_eq_div_mul, ← pow_succ']
        exact hx (i + 1)

end OeisA379603H1Proof

theorem OMA.solution : OMA.R_oeis_a379603_R1_H3_R1.H1 := by
  intro n k hn hk hkb hlow hhigh
  set q := k ^ 2 / 10 ^ (2 * n + 1) with hqdef
  set r := k ^ 2 % 10 ^ (2 * n + 1) with hrdef
  have hpow2 : 100 ^ n = 10 ^ (2 * n) := by
    rw [show (100 : ℕ) = 10 ^ 2 by norm_num, ← pow_mul]
  have hdiv3 : 3 ∣ 5 * 10 ^ n + 1 := three_dvd_five_pow_add_one n
  have h3ev : 3 * ((5 * 10 ^ n + 1) / 3) = 5 * 10 ^ n + 1 := Nat.mul_div_cancel' hdiv3
  have hpow_gt : (5 * 10 ^ n + 1) / 3 ≤ 10 ^ (2 * n) := by
    have h10n : 10 ^ n ≤ 10 ^ (2 * n) := Nat.pow_le_pow_right (by decide) (by omega)
    have h10 : 10 ^ 5 ≤ 10 ^ n := Nat.pow_le_pow_right (by decide) hn
    have hmul : 10 ^ n * 10 ^ n = 10 ^ (2 * n) := by rw [← pow_add, two_mul]
    nlinarith
  have hk_ub : 3 * k < 50 * 10 ^ n := by
    have hev : evenValue n = 10 ^ (2 * n) - (5 * 10 ^ n + 1) / 3 := by
      unfold evenValue; rw [hpow2]
    have h102n : 10 ^ (2 * n + 1) = 10 * 10 ^ (2 * n) := by rw [pow_succ']
    rw [hev, h102n] at hkb
    have hsub : 10 * 10 ^ (2 * n) - (10 * (10 ^ (2 * n) - (5 * 10 ^ n + 1) / 3) + 6) =
        10 * ((5 * 10 ^ n + 1) / 3) - 6 := by
      omega
    rw [hsub] at hkb
    omega
  have hq_le : q ≤ 27 := by
    have hsq10 : (10 ^ n) ^ 2 = 10 ^ (2 * n) := by rw [← pow_mul, mul_comm]
    have hsq0 : (3 * k) ^ 2 < (50 * 10 ^ n) ^ 2 := Nat.pow_lt_pow_left hk_ub (by decide)
    have hsq : 9 * k ^ 2 < 2500 * 10 ^ (2 * n) := by
      rw [mul_pow, mul_pow, hsq10] at hsq0
      linarith only [hsq0]
    have h28 : 28 * 10 ^ (2 * n + 1) = 280 * 10 ^ (2 * n) := by rw [pow_succ']; ring
    have hdiv : q * 10 ^ (2 * n + 1) ≤ k ^ 2 := Nat.div_mul_le_self (k ^ 2) (10 ^ (2 * n + 1))
    have hpos : 0 < 10 ^ (2 * n) := by positivity
    nlinarith only [hsq, h28, hdiv, hpos]
  have hq_lt28 : q < 28 := by omega
  have hr_lb : 2 * 10 ^ (2 * n + 1) ≤ 3 * r + 2 :=
    lower_bound_of_digits_ge_six (2 * n + 1) r hlow
  have hk2_eq : k ^ 2 = q * 10 ^ (2 * n + 1) + r := by
    rw [hqdef, hrdef, mul_comm]
    exact (Nat.div_add_mod (k ^ 2) (10 ^ (2 * n + 1))).symm
  have hr_lt : r < 10 ^ (2 * n + 1) := Nat.mod_lt _ (by positivity)
  have hk2_lb : (3 * q + 2) * 10 ^ (2 * n + 1) ≤ 3 * k ^ 2 + 2 := by
    nlinarith
  have hk2_ub : k ^ 2 < (q + 1) * 10 ^ (2 * n + 1) := by
    nlinarith
  by_cases hgood : q = 2 ∨ q = 3 ∨ q = 22 ∨ q = 25 ∨ q = 27
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    exact hgood
  · exfalso
    set M := 2 * k - q - 1 with hMdef
    set P := 10 ^ (n - 2) with hPdef
    set x := M / P with hxdef
    have hPpos : 0 < P := by positivity
    have hPge : 1000 ≤ P := by
      have : 10 ^ 3 ≤ 10 ^ (n - 2) := Nat.pow_le_pow_right (by decide) (by omega)
      simpa [P] using this
    have hPsq : 10 ^ (2 * n + 1) = 100000 * P ^ 2 := by
      rw [hPdef, ← pow_mul, show 100000 = 10 ^ 5 by norm_num, ← pow_add]
      congr 1; omega
    have h2k_ge : q + 1 ≤ 2 * k := by
      have h10 : 10 ^ 11 ≤ 10 ^ (2 * n + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      nlinarith only [hk2_lb, h10, hq_le]
    have hx_le : x * P ≤ M := Nat.div_mul_le_self M P
    have hx_lt : M < (x + 1) * P := by
      have h1 : M < M / P * P + P := Nat.lt_div_mul_add hPpos
      rw [← hxdef] at h1
      linarith only [h1]
    have hM_eq : M + (q + 1) = 2 * k := by rw [hMdef]; omega
    have h2k_lb : x * P < 2 * k := by linarith only [hx_le, hM_eq]
    have h2k_ub : 2 * k < (x + 2) * P := by
      have hqP : q + 1 < P := by omega
      linarith only [hx_lt, hM_eq, hqP]
    have hx_sq_ub : x ^ 2 < 400000 * (q + 1) := by
      have h1 : (x * P) ^ 2 < (2 * k) ^ 2 := Nat.pow_lt_pow_left h2k_lb (by decide)
      have h2 : (2 * k) ^ 2 = 4 * k ^ 2 := by ring
      have h3 : 4 * k ^ 2 < 4 * (q + 1) * (100000 * P ^ 2) := by
        rw [← hPsq]; linarith only [hk2_ub]
      have h4 : x ^ 2 * P ^ 2 < 400000 * (q + 1) * P ^ 2 := by
        calc
          x ^ 2 * P ^ 2 = (x * P) ^ 2 := by ring
          _ < (2 * k) ^ 2 := h1
          _ = 4 * k ^ 2 := h2
          _ < 4 * (q + 1) * (100000 * P ^ 2) := h3
          _ = 400000 * (q + 1) * P ^ 2 := by ring
      exact lt_of_mul_lt_mul_right h4 (Nat.zero_le _)
    have hx_sq_lb : 400000 * (3 * q + 2) ≤ 3 * (x + 2) ^ 2 := by
      have h1 : (2 * k) ^ 2 < ((x + 2) * P) ^ 2 := Nat.pow_lt_pow_left h2k_ub (by decide)
      have h2 : 4 * (3 * q + 2) * (100000 * P ^ 2) ≤ 3 * (2 * k) ^ 2 + 8 := by
        rw [← hPsq]; linarith only [hk2_lb]
      have h3 : 400000 * (3 * q + 2) * P ^ 2 < 3 * (x + 2) ^ 2 * P ^ 2 + 8 := by
        calc
          400000 * (3 * q + 2) * P ^ 2 = 4 * (3 * q + 2) * (100000 * P ^ 2) := by ring
          _ ≤ 3 * (2 * k) ^ 2 + 8 := h2
          _ < 3 * ((x + 2) * P) ^ 2 + 8 := by linarith only [h1]
          _ = 3 * (x + 2) ^ 2 * P ^ 2 + 8 := by ring
      have hPsq_ge : 10 ≤ P ^ 2 := by nlinarith only [hPge]
      by_contra! hlt
      have hstep : 3 * (x + 2) ^ 2 + 1 ≤ 400000 * (3 * q + 2) := by omega
      have hmul : (3 * (x + 2) ^ 2 + 1) * P ^ 2 ≤ 400000 * (3 * q + 2) * P ^ 2 :=
        Nat.mul_le_mul_right (P ^ 2) hstep
      nlinarith only [h3, hmul, hPsq_ge]
    have hx_lt3400 : x < 3400 := by
      have : x ^ 2 < 400000 * 28 := by nlinarith only [hx_sq_ub, hq_le]
      nlinarith only [this]
    have hx_le3 : OeisA379603H1Proof.allLe3 x = true := by
      apply OeisA379603H1Proof.allLe3_of_div_le3
      intro i
      rw [hxdef, hPdef, Nat.div_div_eq_div_mul, ← pow_add]
      exact hhigh (n - 2 + i)
    have hchk := List.all_eq_true.mp OeisA379603H1Proof.checkQuotients_true q
      (List.mem_range.mpr hq_lt28)
    have hcond : (q == 2 || q == 3 || q == 22 || q == 25 || q == 27) = false := by
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
      tauto
    have hchk' : (List.range 3400).all (fun x =>
        !(OeisA379603H1Proof.allLe3 x && decide (400000 * (3 * q + 2) ≤ 3 * (x + 2) ^ 2) &&
          decide (x ^ 2 < 400000 * (q + 1)))) = true := by
      simpa only [hcond, Bool.false_eq_true, ↓reduceIte] using hchk
    have hfail := List.all_eq_true.mp hchk' x (List.mem_range.mpr hx_lt3400)
    rw [hx_le3] at hfail
    simp only [Bool.true_and, decide_eq_true hx_sq_lb, decide_eq_true hx_sq_ub, Bool.and_self,
      Bool.not_true] at hfail
    exact Bool.false_ne_true hfail
