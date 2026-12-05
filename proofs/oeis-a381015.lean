import OMAStatements.S_oeis_a381015

-- Problem: A381015: a(n) = n + (number of trailing 0's of n).
-- Proof by maha2.

namespace OMA.OeisA381015Proof

open OMA.S_oeis_a381015

private lemma geom_sum_mul_eq (A k : ℕ) (hA : 1 ≤ A) :
    (A - 1) * (∑ i ∈ Finset.range k, A ^ i) = A ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have h1 : 1 ≤ A ^ k := Nat.one_le_pow k A (by omega)
    have h2 : 1 ≤ A ^ (k + 1) := Nat.one_le_pow (k + 1) A (by omega)
    zify [hA, h1, h2]
    ring

private lemma geom_sum_mod (A k m : ℕ) (hAm : A % m = 1 % m) :
    (∑ i ∈ Finset.range k, A ^ i) % m = k % m := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih]
    have hpow : A ^ k % m = 1 % m := by
      clear ih
      induction k with
      | zero => simp
      | succ j ihj =>
        rw [pow_succ, Nat.mul_mod, ihj, hAm, ← Nat.mul_mod, one_mul]
    rw [hpow, ← Nat.add_mod]

private lemma not_dvd_five_step (t : ℕ) :
    ¬ 5 ∣ (1 + 10 * t + 50 * t ^ 2 + 125 * t ^ 3 + 125 * t ^ 4) := by
  intro h
  have hm : (1 + 10 * t + 50 * t ^ 2 + 125 * t ^ 3 + 125 * t ^ 4) % 5 = 0 :=
    Nat.mod_eq_zero_of_dvd h
  have h1 : 1 + 10 * t + 50 * t ^ 2 + 125 * t ^ 3 + 125 * t ^ 4 =
      1 + 5 * (2 * t + 10 * t ^ 2 + 25 * t ^ 3 + 25 * t ^ 4) := by ring
  rw [h1] at hm
  omega

private lemma pow_five_sub_one_eq (t : ℕ) :
    (1 + 5 * t) ^ 5 - 1 =
      (5 * t) * (5 * (1 + 10 * t + 50 * t ^ 2 + 125 * t ^ 3 + 125 * t ^ 4)) := by
  have h1 : 1 ≤ (1 + 5 * t) ^ 5 := Nat.one_le_pow 5 (1 + 5 * t) (by omega)
  zify [h1]
  ring

private lemma v5_pow_sub_one :
    ∀ k : ℕ, 1 ≤ k → ∀ A : ℕ, 2 ≤ A → 5 ∣ A - 1 →
      (A ^ k - 1).factorization 5 = (A - 1).factorization 5 + k.factorization 5 := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk A hA h5
    by_cases h5k : 5 ∣ k
    · rcases h5k with ⟨m, rfl⟩
      have hm1 : 1 ≤ m := by omega
      have hmlt : m < 5 * m := by omega
      have hAm_ge : 2 ≤ A ^ m := by
        calc 2 ≤ A := hA
          _ = A ^ 1 := (pow_one A).symm
          _ ≤ A ^ m := Nat.pow_le_pow_right (by omega) hm1
      have hAmod : A % 5 = 1 := by
        rcases h5 with ⟨r, hr⟩
        omega
      have hBmod : A ^ m % 5 = 1 := by
        have : A ^ m % 5 = 1 % 5 := by
          clear ih hmlt hAm_ge hm1 hk
          induction m with
          | zero => simp
          | succ j ihj =>
            simp [pow_succ, Nat.mul_mod, ihj, hAmod]
        simpa using this
      have h5B : 5 ∣ A ^ m - 1 := by omega
      rcases h5B with ⟨t, ht⟩
      have hB_eq : A ^ m = 1 + 5 * t := by omega
      have hpow_eq : A ^ (5 * m) - 1 =
          (A ^ m - 1) * (5 * (1 + 10 * t + 50 * t ^ 2 + 125 * t ^ 3 + 125 * t ^ 4)) := by
        rw [mul_comm 5 m, pow_mul, hB_eq, pow_five_sub_one_eq]
        simp
      have hne1 : A ^ m - 1 ≠ 0 := by omega
      have hne2 : 5 ≠ 0 := by omega
      have hne3 : 1 + 10 * t + 50 * t ^ 2 + 125 * t ^ 3 + 125 * t ^ 4 ≠ 0 := by positivity
      rw [hpow_eq, Nat.factorization_mul hne1 (mul_ne_zero hne2 hne3),
        Nat.factorization_mul hne2 hne3]
      simp only [Finsupp.coe_add, Pi.add_apply]
      have hf5 : (5 : ℕ).factorization 5 = 1 := Nat.Prime.factorization_self (by decide)
      have hf3 : (1 + 10 * t + 50 * t ^ 2 + 125 * t ^ 3 + 125 * t ^ 4).factorization 5 = 0 :=
        Nat.factorization_eq_zero_of_not_dvd (not_dvd_five_step t)
      rw [hf5, hf3, ih m hmlt hm1 A hA h5, Nat.factorization_mul hne2 (by omega)]
      simp only [Finsupp.coe_add, Pi.add_apply, hf5]
      omega
    · have hAmod : A % 5 = 1 % 5 := by
        rcases h5 with ⟨r, hr⟩
        omega
      have hsum_mod : (∑ i ∈ Finset.range k, A ^ i) % 5 = k % 5 :=
        geom_sum_mod A k 5 hAmod
      have h5_not_sum : ¬ 5 ∣ ∑ i ∈ Finset.range k, A ^ i := by
        intro hd
        apply h5k
        have hm := Nat.mod_eq_zero_of_dvd hd
        rw [hsum_mod] at hm
        exact Nat.dvd_of_mod_eq_zero hm
      have hsum_ne : ∑ i ∈ Finset.range k, A ^ i ≠ 0 := by
        intro h0
        apply h5_not_sum
        rw [h0]
        exact dvd_zero 5
      have hneA : A - 1 ≠ 0 := by omega
      rw [← geom_sum_mul_eq A k (by omega), Nat.factorization_mul hneA hsum_ne]
      simp only [Finsupp.coe_add, Pi.add_apply]
      rw [Nat.factorization_eq_zero_of_not_dvd h5_not_sum,
        Nat.factorization_eq_zero_of_not_dvd h5k]

private lemma v2_pow_sub_one :
    ∀ k : ℕ, 1 ≤ k → ∀ A : ℕ, 2 ≤ A → 4 ∣ A - 1 →
      (A ^ k - 1).factorization 2 = (A - 1).factorization 2 + k.factorization 2 := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk A hA h4
    by_cases h2k : 2 ∣ k
    · rcases h2k with ⟨m, rfl⟩
      have hm1 : 1 ≤ m := by omega
      have hmlt : m < 2 * m := by omega
      have hAm_ge : 2 ≤ A ^ m := by
        calc 2 ≤ A := hA
          _ = A ^ 1 := (pow_one A).symm
          _ ≤ A ^ m := Nat.pow_le_pow_right (by omega) hm1
      have hAmod : A % 4 = 1 := by
        rcases h4 with ⟨r, hr⟩
        omega
      have hBmod : A ^ m % 4 = 1 := by
        have : A ^ m % 4 = 1 % 4 := by
          clear ih hmlt hAm_ge hm1 hk
          induction m with
          | zero => simp
          | succ j ihj =>
            simp [pow_succ, Nat.mul_mod, ihj, hAmod]
        simpa using this
      have h4B : 4 ∣ A ^ m - 1 := by omega
      rcases h4B with ⟨t, ht⟩
      have hB_eq : A ^ m = 1 + 4 * t := by omega
      have hpow_eq : A ^ (2 * m) - 1 = (A ^ m - 1) * (2 * (1 + 2 * t)) := by
        rw [mul_comm 2 m, pow_mul, hB_eq]
        have h0 : 1 ≤ 1 + 4 * t := by omega
        have h1 : 1 ≤ (1 + 4 * t) ^ 2 := Nat.one_le_pow 2 (1 + 4 * t) (by omega)
        zify [h0, h1]
        ring
      have hne1 : A ^ m - 1 ≠ 0 := by omega
      have hne2 : 2 ≠ 0 := by omega
      have hne3 : 1 + 2 * t ≠ 0 := by omega
      rw [hpow_eq, Nat.factorization_mul hne1 (mul_ne_zero hne2 hne3),
        Nat.factorization_mul hne2 hne3]
      simp only [Finsupp.coe_add, Pi.add_apply]
      have hf2 : (2 : ℕ).factorization 2 = 1 := Nat.Prime.factorization_self (by decide)
      have h2_not : ¬ 2 ∣ (1 + 2 * t) := by omega
      have hf3 : (1 + 2 * t).factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd h2_not
      rw [hf2, hf3, ih m hmlt hm1 A hA h4, Nat.factorization_mul hne2 (by omega)]
      simp only [Finsupp.coe_add, Pi.add_apply, hf2]
      omega
    · have hAmod : A % 2 = 1 % 2 := by
        rcases h4 with ⟨r, hr⟩
        omega
      have hsum_mod : (∑ i ∈ Finset.range k, A ^ i) % 2 = k % 2 :=
        geom_sum_mod A k 2 hAmod
      have h2_not_sum : ¬ 2 ∣ ∑ i ∈ Finset.range k, A ^ i := by
        intro hd
        apply h2k
        have hm := Nat.mod_eq_zero_of_dvd hd
        rw [hsum_mod] at hm
        exact Nat.dvd_of_mod_eq_zero hm
      have hsum_ne : ∑ i ∈ Finset.range k, A ^ i ≠ 0 := by
        intro h0
        apply h2_not_sum
        rw [h0]
        exact dvd_zero 2
      have hneA : A - 1 ≠ 0 := by omega
      rw [← geom_sum_mul_eq A k (by omega), Nat.factorization_mul hneA hsum_ne]
      simp only [Finsupp.coe_add, Pi.add_apply]
      rw [Nat.factorization_eq_zero_of_not_dvd h2_not_sum,
        Nat.factorization_eq_zero_of_not_dvd h2k]

private lemma v2_eleven_pow_sub_one_ge :
    ∀ k : ℕ, 1 ≤ k → 1 + k.factorization 2 ≤ (11 ^ k - 1).factorization 2 := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    by_cases h2k : 2 ∣ k
    · rcases h2k with ⟨m, rfl⟩
      have hm1 : 1 ≤ m := by omega
      have hmlt : m < 2 * m := by omega
      have h11m_ge : 2 ≤ 11 ^ m := by
        calc 2 ≤ 11 := by omega
          _ = 11 ^ 1 := (pow_one 11).symm
          _ ≤ 11 ^ m := Nat.pow_le_pow_right (by omega) hm1
      have hpow_eq : 11 ^ (2 * m) - 1 = (11 ^ m - 1) * (11 ^ m + 1) := by
        rw [mul_comm 2 m, pow_mul]
        have h0 : 1 ≤ 11 ^ m := by omega
        have h1 : 1 ≤ (11 ^ m) ^ 2 := Nat.one_le_pow 2 (11 ^ m) (by omega)
        zify [h0, h1]
        ring
      have hodd : 11 ^ m % 2 = 1 := by
        clear ih hmlt h11m_ge hm1 hk hpow_eq
        induction m with
        | zero => simp
        | succ j ihj =>
          rw [pow_succ, Nat.mul_mod, ihj]
      have hdvd2 : 2 ∣ 11 ^ m + 1 := by omega
      have hf_ge1 : 1 ≤ (11 ^ m + 1).factorization 2 := by
        have hpos : 0 < (11 ^ m + 1).factorization 2 :=
          Nat.Prime.factorization_pos_of_dvd (by decide) (by omega) hdvd2
        omega
      rw [hpow_eq, Nat.factorization_mul (by omega) (by omega)]
      simp only [Finsupp.coe_add, Pi.add_apply]
      rw [Nat.factorization_mul (by omega) (by omega)]
      simp only [Finsupp.coe_add, Pi.add_apply]
      have hf2 : (2 : ℕ).factorization 2 = 1 := Nat.Prime.factorization_self (by decide)
      rw [hf2]
      have hih := ih m hmlt hm1
      omega
    · rw [Nat.factorization_eq_zero_of_not_dvd h2k]
      have hodd : 11 ^ k % 2 = 1 := by
        clear ih hk h2k
        induction k with
        | zero => simp
        | succ j ihj =>
          rw [pow_succ, Nat.mul_mod, ihj]
      have h11k_ge : 2 ≤ 11 ^ k := by
        calc 2 ≤ 11 := by omega
          _ = 11 ^ 1 := (pow_one 11).symm
          _ ≤ 11 ^ k := Nat.pow_le_pow_right (by omega) hk
      have hdvd2 : 2 ∣ 11 ^ k - 1 := by omega
      have hpos : 0 < (11 ^ k - 1).factorization 2 :=
        Nat.Prime.factorization_pos_of_dvd (by decide) (by omega) hdvd2
      omega

private lemma tower_lt_succ (a : ℕ) (ha : 2 ≤ a) : ∀ h : ℕ, tower a h < tower a (h + 1)
  | 0 => by simp [tower]; omega
  | h + 1 => by
    simp only [tower]
    exact Nat.pow_lt_pow_right (by omega) (tower_lt_succ a ha h)

private lemma tower_diff_succ (a : ℕ) (ha : 2 ≤ a) (h : ℕ) :
    tower a (h + 2) - tower a (h + 1) =
      a ^ tower a h * (a ^ (tower a (h + 1) - tower a h) - 1) := by
  have hlt : tower a h < tower a (h + 1) := tower_lt_succ a ha h
  have hadd : tower a h + (tower a (h + 1) - tower a h) = tower a (h + 1) :=
    Nat.add_sub_of_le (le_of_lt hlt)
  change a ^ tower a (h + 1) - a ^ tower a h =
    a ^ tower a h * (a ^ (tower a (h + 1) - tower a h) - 1)
  rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add, hadd]

private lemma ten_pow_factorization_two (n : ℕ) : (10 ^ n).factorization 2 = n := by
  have h10 : (10 : ℕ) = 2 * 5 := by norm_num
  rw [h10, mul_pow, Nat.factorization_mul (by positivity) (by positivity)]
  simp only [Finsupp.coe_add, Pi.add_apply, Nat.factorization_pow]
  have h22 : (2 : ℕ).factorization 2 = 1 := Nat.Prime.factorization_self (by decide)
  have h52 : (5 : ℕ).factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (by decide)
  simp [h22, h52]

private lemma ten_pow_factorization_five (n : ℕ) : (10 ^ n).factorization 5 = n := by
  have h10 : (10 : ℕ) = 2 * 5 := by norm_num
  rw [h10, mul_pow, Nat.factorization_mul (by positivity) (by positivity)]
  simp only [Finsupp.coe_add, Pi.add_apply, Nat.factorization_pow]
  have h55 : (5 : ℕ).factorization 5 = 1 := Nat.Prime.factorization_self (by decide)
  have h25 : (2 : ℕ).factorization 5 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (by decide)
  simp [h55, h25]

private lemma base_not_dvd_two (n : ℕ) (hn : 1 ≤ n) : ¬ 2 ∣ (10 ^ n + 1) ^ n := by
  have h10 : 10 ^ n % 2 = 0 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [pow_succ]
    omega
  have hA : (10 ^ n + 1) % 2 = 1 := by omega
  have ha : (10 ^ n + 1) ^ n % 2 = 1 := by
    have : ∀ k, (10 ^ n + 1) ^ k % 2 = 1 := by
      intro k
      induction k with
      | zero => simp
      | succ j ih =>
        rw [pow_succ, Nat.mul_mod, ih, hA]
    exact this n
  omega

private lemma base_not_dvd_five (n : ℕ) (hn : 1 ≤ n) : ¬ 5 ∣ (10 ^ n + 1) ^ n := by
  have h10 : 10 ^ n % 5 = 0 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [pow_succ]
    omega
  have hA : (10 ^ n + 1) % 5 = 1 := by omega
  have ha : (10 ^ n + 1) ^ n % 5 = 1 := by
    have : ∀ k, (10 ^ n + 1) ^ k % 5 = 1 := by
      intro k
      induction k with
      | zero => simp
      | succ j ih =>
        rw [pow_succ, Nat.mul_mod, ih, hA]
    exact this n
  omega

private lemma base_ge_two (n : ℕ) (hn : 1 ≤ n) : 2 ≤ (10 ^ n + 1) ^ n := by
  have hA : 2 ≤ 10 ^ n + 1 := by
    have : 1 ≤ 10 ^ n := Nat.one_le_pow n 10 (by omega)
    omega
  calc 2 ≤ 10 ^ n + 1 := hA
    _ = (10 ^ n + 1) ^ 1 := (pow_one _).symm
    _ ≤ (10 ^ n + 1) ^ n := Nat.pow_le_pow_right (by omega) hn

private lemma v5_tower_diff (n : ℕ) (hn : 1 ≤ n) :
    ∀ h : ℕ, (tower ((10 ^ n + 1) ^ n) (h + 1) - tower ((10 ^ n + 1) ^ n) h).factorization 5 =
      (h + 1) * (n + n.factorization 5) := by
  set A := 10 ^ n + 1 with hAdef
  set a := A ^ n with hadef
  have ha2 : 2 ≤ a := base_ge_two n hn
  have hA2 : 2 ≤ A := by
    have : 1 ≤ 10 ^ n := Nat.one_le_pow n 10 (by omega)
    omega
  have h5A : 5 ∣ A - 1 := by
    have hsub : A - 1 = 10 ^ n := by omega
    rw [hsub]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [pow_succ]
    exact ⟨10 ^ m * 2, by ring⟩
  have hv5A : (A - 1).factorization 5 = n := by
    have hsub : A - 1 = 10 ^ n := by omega
    rw [hsub, ten_pow_factorization_five]
  have ha_f5 : a.factorization 5 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (base_not_dvd_five n hn)
  intro h
  induction h with
  | zero =>
    simp only [tower, pow_one, zero_add, one_mul]
    rw [hadef, v5_pow_sub_one n hn A hA2 h5A, hv5A]
  | succ h ih =>
    rw [tower_diff_succ a ha2 h]
    have hDpos : 1 ≤ tower a (h + 1) - tower a h := by
      have := tower_lt_succ a ha2 h
      omega
    have hne1 : a ^ tower a h ≠ 0 := by positivity
    have hne2 : a ^ (tower a (h + 1) - tower a h) - 1 ≠ 0 := by
      have : 2 ≤ a ^ (tower a (h + 1) - tower a h) := by
        calc 2 ≤ a := ha2
          _ = a ^ 1 := (pow_one a).symm
          _ ≤ a ^ (tower a (h + 1) - tower a h) := Nat.pow_le_pow_right (by omega) hDpos
      omega
    rw [Nat.factorization_mul hne1 hne2]
    simp only [Finsupp.coe_add, Pi.add_apply, Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply,
      smul_eq_mul, ha_f5, mul_zero, zero_add]
    have hpow : a ^ (tower a (h + 1) - tower a h) = A ^ (n * (tower a (h + 1) - tower a h)) := by
      rw [hadef, ← pow_mul]
    rw [hpow, v5_pow_sub_one (n * (tower a (h + 1) - tower a h)) (by nlinarith) A hA2 h5A, hv5A,
      Nat.factorization_mul (by omega) (by omega)]
    simp only [Finsupp.coe_add, Pi.add_apply, ih]
    ring

private lemma v2_tower_diff_ge_two (n : ℕ) (hn : 2 ≤ n) :
    ∀ h : ℕ, (tower ((10 ^ n + 1) ^ n) (h + 1) - tower ((10 ^ n + 1) ^ n) h).factorization 2 =
      (h + 1) * (n + n.factorization 2) := by
  set A := 10 ^ n + 1 with hAdef
  set a := A ^ n with hadef
  have hn1 : 1 ≤ n := by omega
  have ha2 : 2 ≤ a := base_ge_two n hn1
  have hA2 : 2 ≤ A := by
    have : 1 ≤ 10 ^ n := Nat.one_le_pow n 10 (by omega)
    omega
  have h4A : 4 ∣ A - 1 := by
    have hsub : A - 1 = 10 ^ n := by omega
    rw [hsub]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [pow_add]
    exact ⟨10 ^ m * 25, by ring⟩
  have hv2A : (A - 1).factorization 2 = n := by
    have hsub : A - 1 = 10 ^ n := by omega
    rw [hsub, ten_pow_factorization_two]
  have ha_f2 : a.factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (base_not_dvd_two n hn1)
  intro h
  induction h with
  | zero =>
    simp only [tower, pow_one, zero_add, one_mul]
    rw [hadef, v2_pow_sub_one n hn1 A hA2 h4A, hv2A]
  | succ h ih =>
    rw [tower_diff_succ a ha2 h]
    have hDpos : 1 ≤ tower a (h + 1) - tower a h := by
      have := tower_lt_succ a ha2 h
      omega
    have hne1 : a ^ tower a h ≠ 0 := by positivity
    have hne2 : a ^ (tower a (h + 1) - tower a h) - 1 ≠ 0 := by
      have : 2 ≤ a ^ (tower a (h + 1) - tower a h) := by
        calc 2 ≤ a := ha2
          _ = a ^ 1 := (pow_one a).symm
          _ ≤ a ^ (tower a (h + 1) - tower a h) := Nat.pow_le_pow_right (by omega) hDpos
      omega
    rw [Nat.factorization_mul hne1 hne2]
    simp only [Finsupp.coe_add, Pi.add_apply, Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply,
      smul_eq_mul, ha_f2, mul_zero, zero_add]
    have hpow : a ^ (tower a (h + 1) - tower a h) = A ^ (n * (tower a (h + 1) - tower a h)) := by
      rw [hadef, ← pow_mul]
    rw [hpow, v2_pow_sub_one (n * (tower a (h + 1) - tower a h)) (by nlinarith) A hA2 h4A, hv2A,
      Nat.factorization_mul (by omega) (by omega)]
    simp only [Finsupp.coe_add, Pi.add_apply, ih]
    ring

private lemma v2_tower_diff_one :
    ∀ h : ℕ, h + 1 ≤ (tower 11 (h + 1) - tower 11 h).factorization 2 := by
  have ha_f2 : (11 : ℕ).factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (by decide)
  intro h
  induction h with
  | zero =>
    have h0 : tower 11 1 - tower 11 0 = 10 := by decide
    rw [h0]
    have h10 : (10 : ℕ) = 10 ^ 1 := by norm_num
    rw [h10, ten_pow_factorization_two]
  | succ h ih =>
    rw [tower_diff_succ 11 (by omega) h]
    have hDpos : 1 ≤ tower 11 (h + 1) - tower 11 h := by
      have := tower_lt_succ 11 (by omega) h
      omega
    have hne1 : 11 ^ tower 11 h ≠ 0 := by positivity
    have hne2 : 11 ^ (tower 11 (h + 1) - tower 11 h) - 1 ≠ 0 := by
      have : 2 ≤ 11 ^ (tower 11 (h + 1) - tower 11 h) := by
        calc 2 ≤ 11 := by omega
          _ = 11 ^ 1 := (pow_one 11).symm
          _ ≤ 11 ^ (tower 11 (h + 1) - tower 11 h) := Nat.pow_le_pow_right (by omega) hDpos
      omega
    rw [Nat.factorization_mul hne1 hne2]
    simp only [Finsupp.coe_add, Pi.add_apply, Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply,
      smul_eq_mul, ha_f2, mul_zero, zero_add]
    have hstep := v2_eleven_pow_sub_one_ge (tower 11 (h + 1) - tower 11 h) hDpos
    omega

private lemma agreeingDigits_eq (n : ℕ) (hn : 1 ≤ n) (h : ℕ) :
    agreeingDigits ((10 ^ n + 1) ^ n) h = (h + 1) * (n + trailingZeros n) := by
  unfold agreeingDigits trailingZeros
  dsimp only
  by_cases hn1 : n = 1
  · subst hn1
    have h11 : (10 ^ 1 + 1) ^ 1 = 11 := by norm_num
    have hv5 := v5_tower_diff 1 (by omega) h
    have hv2 := v2_tower_diff_one h
    simp only [Nat.factorization_one, Finsupp.coe_zero, Pi.zero_apply, min_self, add_zero] at hv5 ⊢
    rw [h11] at hv5 ⊢
    rw [hv5]
    omega
  · have hn2 : 2 ≤ n := by omega
    rw [v2_tower_diff_ge_two n hn2 h, v5_tower_diff n hn h]
    rcases le_total (n.factorization 2) (n.factorization 5) with hle | hle
    · have h1 : (h + 1) * (n + n.factorization 2) ≤ (h + 1) * (n + n.factorization 5) :=
        Nat.mul_le_mul_left _ (by omega)
      rw [min_eq_left h1, min_eq_left hle]
    · have h1 : (h + 1) * (n + n.factorization 5) ≤ (h + 1) * (n + n.factorization 2) :=
        Nat.mul_le_mul_left _ (by omega)
      rw [min_eq_right h1, min_eq_right hle]

private lemma hasConstantSpeed_main (n : ℕ) (hn : 1 ≤ n) :
    HasConstantSpeed ((10 ^ n + 1) ^ n) (n + trailingZeros n) := by
  refine ⟨0, fun h _ => ?_⟩
  rw [agreeingDigits_eq n hn (h + 1), agreeingDigits_eq n hn h]
  ring

private lemma trailingZeros_eq_zero_of_not_dvd_ten (n : ℕ) (h10 : ¬ 10 ∣ n) :
    trailingZeros n = 0 := by
  unfold trailingZeros
  by_contra hne
  have h2pos : 0 < n.factorization 2 := by omega
  have h5pos : 0 < n.factorization 5 := by omega
  have h2dvd : 2 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h5dvd : 5 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have hcop : Nat.Coprime 2 5 := by decide
  have h10dvd : 10 ∣ n := by
    have := hcop.mul_dvd_of_dvd_of_dvd h2dvd h5dvd
    simpa using this
  exact h10 h10dvd

private lemma odd_pow_mod_five_eq_one (y p : ℕ) (hp : p % 2 = 1) (h : y ^ p % 5 = 1) :
    y % 5 = 1 := by
  obtain ⟨s, rfl⟩ : ∃ s, p = 2 * s + 1 := ⟨p / 2, by omega⟩
  have hsq : ∀ b : ℕ, (b ^ (2 * s + 1)) % 5 = ((b ^ 2 % 5) ^ s * (b % 5)) % 5 := by
    intro b
    rw [pow_add, pow_one, pow_mul, Nat.mul_mod, Nat.pow_mod (b ^ 2), Nat.mod_mul_mod]
  have h4 : ∀ t : ℕ, 4 ^ t % 5 = 1 ∨ 4 ^ t % 5 = 4 := by
    intro t
    induction t with
    | zero => left; simp
    | succ j ih =>
      rw [pow_succ, Nat.mul_mod]
      rcases ih with h1 | h4
      · right; rw [h1]
      · left; rw [h4]
  have hr : y % 5 < 5 := Nat.mod_lt y (by omega)
  have hmod : y ^ (2 * s + 1) % 5 = ((y % 5) ^ 2 % 5) ^ s * (y % 5) % 5 := by
    rw [Nat.pow_mod, hsq (y % 5)]
    simp only [Nat.mod_mod]
  rw [hmod] at h
  interval_cases hrval : y % 5
  · simp at h
  · rfl
  · have h2 : (2 ^ 2 % 5) = 4 := by decide
    rw [h2] at h
    rcases h4 s with h1 | h4'
    · rw [Nat.mul_mod, h1] at h; omega
    · rw [Nat.mul_mod, h4'] at h; omega
  · have h3 : (3 ^ 2 % 5) = 4 := by decide
    rw [h3] at h
    rcases h4 s with h1 | h4'
    · rw [Nat.mul_mod, h1] at h; omega
    · rw [Nat.mul_mod, h4'] at h; omega
  · have h42 : (4 ^ 2 % 5) = 1 := by decide
    rw [h42] at h
    simp at h

private lemma eq_five_pow_of_dvd_ten_pow_odd (Φ n : ℕ) (hΦpos : 0 < Φ)
    (hdvd : Φ ∣ 10 ^ n) (hodd : ¬ 2 ∣ Φ) :
    Φ = 5 ^ (Φ.factorization 5) := by
  have hne : Φ ≠ 0 := Nat.pos_iff_ne_zero.mp hΦpos
  have hprod := Nat.prod_factorization_pow_eq_self hne
  have hsub : Φ.primeFactors ⊆ {5} := by
    intro q hq
    rw [Finset.mem_singleton]
    have hqp : Nat.Prime q := Nat.prime_of_mem_primeFactors hq
    have hqdvd : q ∣ Φ := Nat.dvd_of_mem_primeFactors hq
    have hq10 : q ∣ 10 ^ n := dvd_trans hqdvd hdvd
    have hq10' : q ∣ 2 * 5 := by
      have := hqp.dvd_of_dvd_pow hq10
      simpa using this
    rcases hqp.dvd_mul.mp hq10' with hq2 | hq5
    · have : q = 2 := (Nat.prime_dvd_prime_iff_eq hqp (by decide)).mp hq2
      subst this
      exact absurd hqdvd hodd
    · exact (Nat.prime_dvd_prime_iff_eq hqp (by decide)).mp hq5
  by_cases h5 : 5 ∈ Φ.primeFactors
  · have heq : Φ.primeFactors = {5} :=
      Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr h5)
    calc Φ = Φ.factorization.prod (fun p k => p ^ k) := hprod.symm
      _ = ∏ p ∈ Φ.primeFactors, p ^ Φ.factorization p := by
        rw [Finsupp.prod, Nat.support_factorization]
      _ = 5 ^ Φ.factorization 5 := by rw [heq, Finset.prod_singleton]
  · have hempty : Φ.primeFactors = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro q hq
      have hq5 : q = 5 := Finset.mem_singleton.mp (hsub hq)
      subst hq5
      exact h5 hq
    have hf5 : Φ.factorization 5 = 0 := by
      rw [Nat.factorization_eq_zero_iff]
      right; left
      intro hd
      exact h5 (Nat.mem_primeFactors.mpr ⟨by decide, hd, hne⟩)
    calc Φ = Φ.factorization.prod (fun p k => p ^ k) := hprod.symm
      _ = ∏ p ∈ Φ.primeFactors, p ^ Φ.factorization p := by
        rw [Finsupp.prod, Nat.support_factorization]
      _ = 1 := by rw [hempty, Finset.prod_empty]
      _ = 5 ^ Φ.factorization 5 := by rw [hf5, pow_zero]

private lemma ten_pow_add_one_not_perfect_power (n : ℕ) (hn : 1 ≤ n)
    (m k : ℕ) (hk : 2 ≤ k) (h : 10 ^ n + 1 = m ^ k) : False := by
  obtain ⟨p, hp, hpk⟩ := Nat.exists_prime_and_dvd (by omega : k ≠ 1)
  rcases hpk with ⟨q, rfl⟩
  set y := m ^ q with hydef
  have hyp : 10 ^ n + 1 = y ^ p := by
    rw [h, hydef, ← pow_mul, mul_comm]
  have hy2 : 2 ≤ y := by
    by_contra hlt
    have hy1 : y ≤ 1 := by omega
    have hyp1 : y ^ p ≤ 1 := by
      calc y ^ p ≤ 1 ^ p := Nat.pow_le_pow_left hy1 p
        _ = 1 := one_pow p
    have h10 : 10 ≤ 10 ^ n := by
      calc 10 = 10 ^ 1 := (pow_one 10).symm
        _ ≤ 10 ^ n := Nat.pow_le_pow_right (by omega) hn
    omega
  by_cases hp2 : p = 2
  · subst hp2
    have h10mod3 : 10 ^ n % 3 = 1 := by
      clear hyp hy2 h hn
      induction n with
      | zero => simp
      | succ j ih =>
        rw [pow_succ, Nat.mul_mod, ih]
    have hsq3 : y ^ 2 % 3 = 2 := by
      rw [← hyp]
      omega
    have hr : y % 3 < 3 := Nat.mod_lt y (by omega)
    have hsq3' : y ^ 2 % 3 = (y % 3) ^ 2 % 3 := by
      rw [Nat.pow_mod]
    rw [hsq3'] at hsq3
    interval_cases (y % 3) <;> omega
  · have hpodd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with rfl | hodd
      · exact absurd rfl hp2
      · exact hodd
    have hp3 : 3 ≤ p := by
      have := hp.two_le
      omega
    have h10_5 : 10 ^ n % 5 = 0 := by
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hn
      rw [pow_succ]
      omega
    have hyp_mod5 : y ^ p % 5 = 1 := by
      rw [← hyp]
      omega
    have hy_mod5 : y % 5 = 1 := odd_pow_mod_five_eq_one y p hpodd hyp_mod5
    have h5y : 5 ∣ y - 1 := by omega
    have h10_2 : 10 ^ n % 2 = 0 := by
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hn
      rw [pow_succ]
      omega
    have hy_odd : y % 2 = 1 := by
      by_contra hev
      have hy0 : y % 2 = 0 := by omega
      have h2y : 2 ∣ y := Nat.dvd_of_mod_eq_zero hy0
      have h2yp : 2 ∣ y ^ p := dvd_pow h2y (by omega)
      rw [← hyp] at h2yp
      omega
    set Φ := ∑ i ∈ Finset.range p, y ^ i with hΦdef
    have hmul : (y - 1) * Φ = 10 ^ n := by
      rw [hΦdef, geom_sum_mul_eq y p (by omega), ← hyp]
      omega
    have hΦ_dvd : Φ ∣ 10 ^ n := ⟨y - 1, by rw [mul_comm, hmul]⟩
    have hΦ_mod2 : Φ % 2 = 1 := by
      rw [hΦdef, geom_sum_mod y p 2 (by omega)]
      exact hpodd
    have hΦ_odd : ¬ 2 ∣ Φ := by omega
    have hΦ_ge7 : 7 ≤ Φ := by
      have hsub : ({0, 1, 2} : Finset ℕ) ⊆ Finset.range p := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [Finset.mem_range]
        omega
      have hle := Finset.sum_le_sum_of_subset (f := fun i => y ^ i) hsub
      simp only [Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1, 2} : Finset ℕ)),
        Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)),
        Finset.sum_singleton, pow_zero, pow_one] at hle
      nlinarith
    have hΦ_eq : Φ = 5 ^ (Φ.factorization 5) :=
      eq_five_pow_of_dvd_ten_pow_odd Φ n (by omega) hΦ_dvd hΦ_odd
    have hfv5 : (y ^ p - 1).factorization 5 = (y - 1).factorization 5 + p.factorization 5 :=
      v5_pow_sub_one p (by omega) y hy2 h5y
    have hmul' : (y - 1) * Φ = y ^ p - 1 := geom_sum_mul_eq y p (by omega)
    rw [← hmul', Nat.factorization_mul (by omega) (by omega)] at hfv5
    simp only [Finsupp.coe_add, Pi.add_apply] at hfv5
    have hΦf5 : Φ.factorization 5 = p.factorization 5 := by omega
    have hpf5 : p.factorization 5 ≤ 1 := by
      by_cases hp5 : p = 5
      · subst hp5
        rw [Nat.Prime.factorization_self (by decide)]
      · have hnd : ¬ 5 ∣ p := by
          intro hd
          exact hp5 ((Nat.prime_dvd_prime_iff_eq (by decide) hp).mp hd).symm
        rw [Nat.factorization_eq_zero_of_not_dvd hnd]
        omega
    have hΦle5 : Φ ≤ 5 := by
      rw [hΦ_eq, hΦf5]
      calc 5 ^ p.factorization 5 ≤ 5 ^ 1 := Nat.pow_le_pow_right (by omega) hpf5
        _ = 5 := pow_one 5
    omega

private lemma exists_root_of_coprime_pow_eq (A m n' k' : ℕ) (hA : 1 ≤ A)
    (hcop : Nat.Coprime n' k') (heq : A ^ n' = m ^ k') : ∃ c : ℕ, A = c ^ k' := by
  refine ⟨∏ p ∈ A.primeFactors, p ^ (A.factorization p / k'), ?_⟩
  rw [← Finset.prod_pow]
  have hdiv : ∀ p ∈ A.primeFactors, k' ∣ A.factorization p := by
    intro p _
    have hfac := congr_arg (fun x => x.factorization p) heq
    simp only [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hfac
    have hd : k' ∣ n' * A.factorization p := ⟨m.factorization p, by linarith⟩
    exact hcop.symm.dvd_of_dvd_mul_left hd
  have hprod : ∏ p ∈ A.primeFactors, (p ^ (A.factorization p / k')) ^ k' =
      ∏ p ∈ A.primeFactors, p ^ (A.factorization p) := by
    apply Finset.prod_congr rfl
    intro p hp
    rw [← pow_mul, Nat.div_mul_cancel (hdiv p hp)]
  rw [hprod]
  have hself := Nat.prod_factorization_pow_eq_self (by omega : A ≠ 0)
  rw [Finsupp.prod, Nat.support_factorization] at hself
  exact hself.symm

private lemma isGreatest_power (n : ℕ) (hn : 1 ≤ n) :
    IsGreatest {k : ℕ | ∃ m : ℕ, (10 ^ n + 1) ^ n = m ^ k} n := by
  refine ⟨⟨10 ^ n + 1, rfl⟩, ?_⟩
  rintro k ⟨m, hm⟩
  by_cases hk0 : k = 0
  · omega
  have hk1 : 1 ≤ k := by omega
  set d := Nat.gcd n k with hddef
  have hdpos : 1 ≤ d := Nat.pos_of_ne_zero (by
    intro h0
    have := Nat.gcd_eq_zero_iff.mp h0
    omega)
  set n' := n / d
  set k' := k / d
  have hnd : n' * d = n := Nat.div_mul_cancel (Nat.gcd_dvd_left n k)
  have hkd : k' * d = k := Nat.div_mul_cancel (Nat.gcd_dvd_right n k)
  have hcop : Nat.Coprime n' k' := Nat.coprime_div_gcd_div_gcd (by omega)
  have hpowd : ((10 ^ n + 1) ^ n') ^ d = (m ^ k') ^ d := by
    rw [← pow_mul, ← pow_mul, hnd, hkd, hm]
  have heq : (10 ^ n + 1) ^ n' = m ^ k' :=
    Nat.pow_left_injective (by omega : d ≠ 0) hpowd
  have hk'1 : 1 ≤ k' := by
    by_contra h0
    have hk'0 : k' = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_ge h0)
    rw [hk'0, zero_mul] at hkd
    omega
  obtain ⟨c, hc⟩ := exists_root_of_coprime_pow_eq (10 ^ n + 1) m n' k' (Nat.succ_pos _) hcop heq
  by_cases hk'2 : 2 ≤ k'
  · exact False.elim (ten_pow_add_one_not_perfect_power n hn c k' hk'2 hc)
  · have hk'eq1 : k' = 1 := by omega
    rw [hk'eq1, one_mul] at hkd
    have hdle : d ≤ n := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left n k)
    omega

end OMA.OeisA381015Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a381015.main := by
  intro n hn
  refine ⟨OMA.OeisA381015Proof.hasConstantSpeed_main n hn, ?_⟩
  intro h10
  refine ⟨OMA.OeisA381015Proof.isGreatest_power n hn, ?_⟩
  have htz := OMA.OeisA381015Proof.trailingZeros_eq_zero_of_not_dvd_ten n h10
  have hcs := OMA.OeisA381015Proof.hasConstantSpeed_main n hn
  simpa [htz] using hcs
