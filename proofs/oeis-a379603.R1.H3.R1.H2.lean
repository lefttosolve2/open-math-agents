import OMAReductions.R_oeis_a379603_R1_H3_R1

-- Proof of oeis-a379603.R1.H3.R1.H2
-- Credit: @tarnhold

/-! Exclusion of the endpoint quotient `q = 27` in `oeis-a379603.R1.H3.R1` via exact base-10 complement arithmetic. -/

open OMA.S_oeis_a379603 OMA.R_oeis_a379603_R1

namespace OeisA379603H2Proof

private lemma three_dvd_pow_sub_one (m : ℕ) : 3 ∣ 10 ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨t, ht⟩ := ih
    have h1 : 1 ≤ 10 ^ m := Nat.one_le_pow m 10 (by omega)
    refine ⟨10 * t + 3, ?_⟩
    rw [pow_succ']
    omega

private lemma upper_bound_of_digits_le_three :
    ∀ m x : ℕ, x < 10 ^ m → (∀ i : ℕ, x / 10 ^ i % 10 ≤ 3) → 3 * x ≤ 10 ^ m - 1 := by
  intro m
  induction m with
  | zero =>
    intro x hx _
    simp at hx
    omega
  | succ m ih =>
    intro x hx hdig
    have h0 : x % 10 ≤ 3 := by simpa using hdig 0
    have hdiv_lt : x / 10 < 10 ^ m := by rw [pow_succ'] at hx; omega
    have hdiv_dig : ∀ i : ℕ, (x / 10) / 10 ^ i % 10 ≤ 3 := by
      intro i
      rw [Nat.div_div_eq_div_mul, ← pow_succ']
      exact hdig (i + 1)
    have hih := ih (x / 10) hdiv_lt hdiv_dig
    have hsplit : x = 10 * (x / 10) + x % 10 := (Nat.div_add_mod x 10).symm
    have h1 : 1 ≤ 10 ^ m := Nat.one_le_pow m 10 (by omega)
    rw [pow_succ']
    omega

private lemma sub_repunit_digits_le_three :
    ∀ m M D : ℕ, M + D = (10 ^ m - 1) / 3 →
      (∀ i : ℕ, M / 10 ^ i % 10 ≤ 3) →
      ∀ i : ℕ, D / 10 ^ i % 10 ≤ 3 := by
  intro m
  induction m with
  | zero =>
    intro M D hsum _ i
    simp at hsum
    have : D = 0 := by omega
    subst this; simp
  | succ m ih =>
    intro M D hsum hM i
    have hdiv3 := three_dvd_pow_sub_one m
    have h3 : 3 * ((10 ^ m - 1) / 3) = 10 ^ m - 1 := Nat.mul_div_cancel' hdiv3
    have h1 : 1 ≤ 10 ^ m := Nat.one_le_pow m 10 (by omega)
    have hrep : (10 ^ (m + 1) - 1) / 3 = 10 * ((10 ^ m - 1) / 3) + 3 := by
      have hdiv3' := three_dvd_pow_sub_one (m + 1)
      have h3' : 3 * ((10 ^ (m + 1) - 1) / 3) = 10 ^ (m + 1) - 1 := Nat.mul_div_cancel' hdiv3'
      rw [pow_succ'] at h3'
      omega
    have hM0 : M % 10 ≤ 3 := by simpa using hM 0
    have hMsplit : M = 10 * (M / 10) + M % 10 := (Nat.div_add_mod M 10).symm
    have hDsplit : D = 10 * (D / 10) + D % 10 := (Nat.div_add_mod D 10).symm
    have hDlt : D % 10 < 10 := Nat.mod_lt D (by omega)
    have hD0 : D % 10 ≤ 3 := by omega
    have hdivsum : M / 10 + D / 10 = (10 ^ m - 1) / 3 := by omega
    have hMrest : ∀ j : ℕ, (M / 10) / 10 ^ j % 10 ≤ 3 := by
      intro j
      rw [Nat.div_div_eq_div_mul, ← pow_succ']
      exact hM (j + 1)
    cases i with
    | zero => simpa using hD0
    | succ j =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul]
      exact ih (M / 10) (D / 10) hdivsum hMrest j

private lemma nine_dvd_pow_sub_one (m : ℕ) : 9 ∣ 10 ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨t, ht⟩ := ih
    have h1 : 1 ≤ 10 ^ m := Nat.one_le_pow m 10 (by omega)
    refine ⟨10 * t + 1, ?_⟩
    rw [pow_succ']
    omega

end OeisA379603H2Proof

theorem OMA.solution : OMA.R_oeis_a379603_R1_H3_R1.H2 := by
  intro n k hn hk hkb hlow hhigh hq27
  set r := k ^ 2 % 10 ^ (2 * n + 1) with hrdef
  have hk2_eq : k ^ 2 = 27 * 10 ^ (2 * n + 1) + r := by
    have hdiv := Nat.div_add_mod (k ^ 2) (10 ^ (2 * n + 1))
    rw [hq27, mul_comm] at hdiv
    exact hdiv.symm
  have hr_lb : 2 * 10 ^ (2 * n + 1) ≤ 3 * r + 2 :=
    lower_bound_of_digits_ge_six (2 * n + 1) r hlow
  have hk2_lb : 83 * 10 ^ (2 * n + 1) ≤ 3 * k ^ 2 + 2 := by omega
  have hpow2 : 100 ^ n = 10 ^ (2 * n) := by
    rw [show (100 : ℕ) = 10 ^ 2 by norm_num, ← pow_mul]
  have hdiv3 : 3 ∣ 5 * 10 ^ n + 1 := three_dvd_five_pow_add_one n
  have h3ev : 3 * ((5 * 10 ^ n + 1) / 3) = 5 * 10 ^ n + 1 := Nat.mul_div_cancel' hdiv3
  have h10n5 : 10 ^ 5 ≤ 10 ^ n := Nat.pow_le_pow_right (by decide) hn
  have hpow_gt : (5 * 10 ^ n + 1) / 3 ≤ 10 ^ (2 * n) := by
    have hmul : 10 ^ n * 10 ^ n = 10 ^ (2 * n) := by rw [← pow_add, two_mul]
    nlinarith
  have hk_ub : 3 * k ≤ 50 * 10 ^ n - 11 := by
    have hev : evenValue n = 10 ^ (2 * n) - (5 * 10 ^ n + 1) / 3 := by
      unfold evenValue; rw [hpow2]
    have h102n : 10 ^ (2 * n + 1) = 10 * 10 ^ (2 * n) := by rw [pow_succ']
    rw [hev, h102n] at hkb
    have hsub : 10 * 10 ^ (2 * n) - (10 * (10 ^ (2 * n) - (5 * 10 ^ n + 1) / 3) + 6) =
        10 * ((5 * 10 ^ n + 1) / 3) - 6 := by omega
    rw [hsub] at hkb
    omega
  have h2k_ge : 28 ≤ 2 * k := by
    have h10 : 10 ^ 11 ≤ 10 ^ (2 * n + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    nlinarith
  set M := 2 * k - 28 with hMdef
  have hM_dig : ∀ i : ℕ, M / 10 ^ i % 10 ≤ 3 := by
    intro i
    have h1 := hhigh i
    rw [hq27, show 2 * k - 27 - 1 = M by omega] at h1
    exact h1
  have hdiv3_n2 : 3 ∣ 10 ^ (n + 2) - 1 := OeisA379603H2Proof.three_dvd_pow_sub_one (n + 2)
  have h3rep : 3 * ((10 ^ (n + 2) - 1) / 3) = 10 ^ (n + 2) - 1 := Nat.mul_div_cancel' hdiv3_n2
  have h10n2 : 10 ^ (n + 2) = 100 * 10 ^ n := by rw [pow_add]; ring
  have hM_le_rep : M + 35 ≤ (10 ^ (n + 2) - 1) / 3 := by
    omega
  set D := (10 ^ (n + 2) - 1) / 3 - M with hDdef
  have hMD : M + D = (10 ^ (n + 2) - 1) / 3 := by omega
  have hD_dig : ∀ i : ℕ, D / 10 ^ i % 10 ≤ 3 :=
    OeisA379603H2Proof.sub_repunit_digits_le_three (n + 2) M D hMD hM_dig
  have hD_ge35 : 35 ≤ D := by omega
  have hD_ge100 : 100 ≤ D := by
    by_contra! hlt
    have h1 := OeisA379603H2Proof.upper_bound_of_digits_le_three 2 D hlt hD_dig
    omega
  have hD_lt : D < 10 ^ (n - 1) := by
    by_contra! hge
    have h10n_eq : 10 ^ n = 10 * 10 ^ (n - 1) := by
      have : n = (n - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ']
    have h6k : 6 * k ≤ 997 * 10 ^ (n - 1) + 83 := by
      have : 3 * M + 3 * D = 10 ^ (n + 2) - 1 := by omega
      omega
    have hnm1 : 10000 ≤ 10 ^ (n - 1) := by
      have : 10 ^ 4 ≤ 10 ^ (n - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      simpa using this
    have hsq_ub : 36 * k ^ 2 ≤ (997 * 10 ^ (n - 1) + 83) ^ 2 := by
      have : (6 * k) ^ 2 ≤ (997 * 10 ^ (n - 1) + 83) ^ 2 := Nat.pow_le_pow_left h6k 2
      linarith only [this]
    have h2n1_eq : 10 ^ (2 * n + 1) = 1000 * (10 ^ (n - 1)) ^ 2 := by
      rw [← pow_mul, show (1000 : ℕ) = 10 ^ 3 by norm_num, ← pow_add]
      congr 1; omega
    have hsq_lb : 996000 * (10 ^ (n - 1)) ^ 2 ≤ 36 * k ^ 2 + 24 := by
      rw [h2n1_eq] at hk2_lb
      omega
    have hgap : (997 * 10 ^ (n - 1) + 83) ^ 2 + 24 < 996000 * (10 ^ (n - 1)) ^ 2 := by
      nlinarith only [hnm1]
    omega
  let L := Nat.log 10 D
  have hL_ge2 : 2 ≤ L := Nat.le_log_of_pow_le (by decide : 1 < 10) (by simpa using hD_ge100)
  have hL_lt : L < n - 1 := Nat.log_lt_of_lt_pow (by omega) hD_lt
  have hL_le : L ≤ n - 2 := by omega
  have hD_lo : 10 ^ L ≤ D := Nat.pow_log_le_self 10 (by omega)
  have hD_hi : D < 10 ^ (L + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 10) D
  have h3D_ub : 3 * D ≤ 10 ^ (L + 1) - 1 :=
    OeisA379603H2Proof.upper_bound_of_digits_le_three (L + 1) D hD_hi hD_dig
  set E := 3 * D - 83 with hEdef
  have h3D_ge : 83 ≤ 3 * D := by omega
  have h6k_eq : 6 * k + E = 10 ^ (n + 2) := by
    have : 3 * M + 3 * D = 10 ^ (n + 2) - 1 := by omega
    omega
  have hE_lo : 3 * 10 ^ L - 83 ≤ E := by omega
  have hE_hi : E < 10 ^ (L + 1) := by omega
  set P := 10 ^ (n + 2 + L) with hPdef
  have hPpos : 0 < P := by positivity
  have h10L_ge : 100 ≤ 10 ^ L := by
    have : 10 ^ 2 ≤ 10 ^ L := Nat.pow_le_pow_right (by decide) hL_ge2
    simpa using this
  have hP_eq : P = 10 ^ L * 10 ^ (n + 2) := by
    dsimp [P]; rw [← pow_add]; congr 1; omega
  have h2n1_P : 10 ^ (2 * n + 1) = 10 ^ (n - 1 - L) * P := by
    dsimp [P]; rw [← pow_add]; congr 1; omega
  have h36r : 36 * r + 2 * E * 10 ^ (n + 2) = 28 * 10 ^ (2 * n + 1) + E ^ 2 := by
    have h10_2n4 : (10 ^ (n + 2)) ^ 2 = 1000 * 10 ^ (2 * n + 1) := by
      rw [← pow_mul, show (1000 : ℕ) = 10 ^ 3 by norm_num, ← pow_add]
      congr 1; omega
    have hz1 : (6 : ℤ) * (k : ℤ) + (E : ℤ) = (10 ^ (n + 2) : ℤ) := by exact_mod_cast h6k_eq
    have hz2 : (10 ^ (n + 2) : ℤ) ^ 2 = 1000 * (10 ^ (2 * n + 1) : ℤ) := by
      exact_mod_cast h10_2n4
    have hr_z : (k : ℤ) ^ 2 = 27 * (10 ^ (2 * n + 1) : ℤ) + (r : ℤ) := by exact_mod_cast hk2_eq
    have hsq_z : (36 : ℤ) * (k : ℤ) ^ 2 + 2 * (E : ℤ) * (10 ^ (n + 2) : ℤ) =
        1000 * (10 ^ (2 * n + 1) : ℤ) + (E : ℤ) ^ 2 := by
      nlinarith only [hz1, hz2]
    zify
    linarith only [hsq_z, hr_z]
  obtain ⟨t, ht⟩ := OeisA379603H2Proof.nine_dvd_pow_sub_one (n - 1 - L)
  have h10k_ge : 1 ≤ 10 ^ (n - 1 - L) := Nat.one_le_pow _ 10 (by omega)
  have h28_split : 28 * 10 ^ (2 * n + 1) = 36 * (7 * t * P) + 28 * P := by
    rw [h2n1_P]
    have hpow : 10 ^ (n - 1 - L) = 9 * t + 1 := by omega
    rw [hpow]; ring
  have hE2_lt : E ^ 2 < P := by
    have hE1 : E < 10 ^ (L + 1) := hE_hi
    have hsq : E ^ 2 < 10 ^ (2 * L + 2) := by
      calc
        E ^ 2 < (10 ^ (L + 1)) ^ 2 := Nat.pow_lt_pow_left hE1 (by decide)
        _ = 10 ^ (2 * L + 2) := by rw [← pow_mul]; congr 1; omega
    have hpow_le : 10 ^ (2 * L + 2) ≤ P := by
      dsimp [P]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    exact lt_of_lt_of_le hsq hpow_le
  have h2E_lt : 2 * E * 10 ^ (n + 2) < 20 * P := by
    rw [hP_eq]
    have h1 : E < 10 * 10 ^ L := by rw [← pow_succ']; exact hE_hi
    have hpos : 0 < 10 ^ (n + 2) := by positivity
    nlinarith only [h1, hpos]
  have h2E_le28 : 2 * E * 10 ^ (n + 2) ≤ 28 * P := by linarith only [h2E_lt]
  have h36r' : 36 * r + 2 * E * 10 ^ (n + 2) = 36 * (7 * t * P) + 28 * P + E ^ 2 := by
    linarith only [h36r, h28_split]
  have hr_ge_Q : 7 * t * P ≤ r := by
    have hnn : 0 ≤ E ^ 2 := Nat.zero_le _
    linarith only [h36r', h2E_lt, hnn]
  set R := r - 7 * t * P with hRdef
  have hr_split_Q : r = 7 * t * P + R := by
    rw [hRdef]; exact (Nat.add_sub_of_le hr_ge_Q).symm
  have h36R : 36 * R + 2 * E * 10 ^ (n + 2) = 28 * P + E ^ 2 := by
    linarith only [h36r', hr_split_Q]
  have hR_lt_P : R < P := by
    have hnn : 0 ≤ 2 * E * 10 ^ (n + 2) := Nat.zero_le _
    linarith only [h36R, hE2_lt, hnn]
  have hR_eq_mod : R = r % P := by
    have hsplit : r = P * (7 * t) + R := by linarith only [hr_split_Q]
    rw [hsplit, Nat.mul_add_mod, Nat.mod_eq_of_lt hR_lt_P]
  have hR_dig : ∀ i : ℕ, i < n + 2 + L → 6 ≤ R / 10 ^ i % 10 := by
    intro i hi
    have hlt_2n1 : i < 2 * n + 1 := by omega
    have hdiv_r : r / 10 ^ i % 10 = R / 10 ^ i % 10 := by
      rw [hR_eq_mod]
      have hr_split : r = (r / P) * P + r % P := by rw [mul_comm]; exact (Nat.div_add_mod r P).symm
      conv_lhs => rw [hr_split]
      exact div_ten_pow_add_of_lt (Nat.mod_lt r hPpos) hi
    rw [← hdiv_r]
    exact hlow i hlt_2n1
  have hR_lb : 2 * P ≤ 3 * R + 2 := lower_bound_of_digits_ge_six (n + 2 + L) R hR_dig
  have h2E_lb : 434 * P ≤ 200 * E * 10 ^ (n + 2) := by
    rw [hP_eq]
    have hE_add : 3 * 10 ^ L ≤ E + 83 := by omega
    have hE_bound : 217 * 10 ^ L ≤ 100 * E := by linarith only [hE_add, h10L_ge]
    have hpos : 0 < 10 ^ (n + 2) := by positivity
    nlinarith only [hE_bound, hpos]
  have h100E2 : 100 * E ^ 2 ≤ P := by
    have hsq : E ^ 2 < 10 ^ (2 * L + 2) := by
      calc
        E ^ 2 < (10 ^ (L + 1)) ^ 2 := Nat.pow_lt_pow_left hE_hi (by decide)
        _ = 10 ^ (2 * L + 2) := by rw [← pow_mul]; congr 1; omega
    have h100 : 100 * 10 ^ (2 * L + 2) ≤ P := by
      dsimp [P]
      rw [show (100 : ℕ) = 10 ^ 2 by norm_num, ← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    nlinarith only [hsq, h100]
  have hP_ge_1000 : 10000 ≤ P := by
    dsimp [P]
    have : 10 ^ 4 ≤ 10 ^ (n + 2 + L) := Nat.pow_le_pow_right (by decide) (by omega)
    simpa using this
  have hscale : 200 * E * 10 ^ (n + 2) = 100 * (2 * E * 10 ^ (n + 2)) := by ring
  linarith only [hR_lb, h36R, hscale, h2E_lb, h100E2, hP_ge_1000]
