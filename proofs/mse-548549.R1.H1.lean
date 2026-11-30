import OMAReductions.R_mse_548549_R1

/-!
# Repdigit plus one is never a perfect square

Proves `OMA.R_mse_548549_R1.H1`: for every digit `1 ≤ d ≤ 8` and `1 ≤ n`,
`ddd d n = 1 + d * ∑ j ∈ range (n + 1), 10 ^ j` is not a perfect square.

* Digits `d ∈ {1, 2, 6, 7}` fail modulo `10`.
* Digit `d = 3` fails modulo `4`.
* Digit `d = 4` fails modulo `25`.
* Digits `d = 5` and `d = 8` are ruled out by factoring `9 * ddd d n = d * 10 ^ (n + 1) + (9 - d)`
  as a difference of squares and using `5 ^ b ∣ (c - 1) * (c + 1)`.
-/

-- Credit: @matheusjunior

open Finset OMA.S_mse_548549

private lemma nine_mul_sum_pow_ten (n : ℕ) :
    9 * ∑ j ∈ range (n + 1), 10 ^ j + 1 = 10 ^ (n + 1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.mul_add, Nat.add_right_comm, ih]
    ring

private lemma nine_mul_ddd (d n : ℕ) :
    9 * ddd d n + d = d * 10 ^ (n + 1) + 9 := by
  unfold ddd
  have h := nine_mul_sum_pow_ten n
  have hd := congrArg (d * ·) h
  linarith

private lemma sum_pow_ten_mod_hundred (n : ℕ) (hn : 1 ≤ n) :
    (∑ j ∈ range (n + 1), 10 ^ j) % 100 = 11 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  clear hn
  induction m with
  | zero => decide
  | succ m ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih]
    have h100 : 100 ∣ 10 ^ (m + 2) := by
      rw [show m + 2 = 2 + m by omega, pow_add]
      exact dvd_mul_right (10 ^ 2) _
    rw [Nat.mod_eq_zero_of_dvd h100]

private lemma ddd_mod_hundred (d n : ℕ) (hn : 1 ≤ n) :
    ddd d n % 100 = (1 + 11 * d) % 100 := by
  unfold ddd
  rw [Nat.add_mod, Nat.mul_mod, sum_pow_ten_mod_hundred n hn]
  symm
  rw [mul_comm 11 d, Nat.add_mod, Nat.mul_mod]

private lemma not_sq_of_mod_ten {m : ℕ} (h : m % 10 = 2 ∨ m % 10 = 3 ∨ m % 10 = 7 ∨ m % 10 = 8) :
    ¬ IsSquare m := by
  rintro ⟨r, hr⟩
  have hmod : (r * r) % 10 = m % 10 := by rw [← hr]
  rw [Nat.mul_mod] at hmod
  have hlt : r % 10 < 10 := Nat.mod_lt r (by decide)
  interval_cases (r % 10) <;> omega

private lemma not_sq_of_mod_four {m : ℕ} (h : m % 4 = 2) : ¬ IsSquare m := by
  rintro ⟨r, hr⟩
  have hmod : (r * r) % 4 = 2 := by rw [← hr, h]
  rw [Nat.mul_mod] at hmod
  have hlt : r % 4 < 4 := Nat.mod_lt r (by decide)
  interval_cases (r % 4) <;> omega

private lemma not_sq_of_mod_twentyfive {m : ℕ} (h : m % 25 = 20) : ¬ IsSquare m := by
  rintro ⟨r, hr⟩
  have hmod : (r * r) % 25 = 20 := by rw [← hr, h]
  rw [Nat.mul_mod] at hmod
  have hlt : r % 25 < 25 := Nat.mod_lt r (by decide)
  interval_cases (r % 25) <;> omega

private lemma no_diff_sq_two_five {a b c : ℕ} (hc : 1 ≤ c)
    (heq : (c - 1) * (c + 1) = 2 ^ a * 5 ^ b) (hgt : 2 ^ a + 2 < 5 ^ b) : False := by
  have h5prime : Nat.Prime 5 := by decide
  have h5pow_dvd : 5 ^ b ∣ (c - 1) * (c + 1) := ⟨2 ^ a, by rw [heq, mul_comm]⟩
  have h5pos : 0 < 5 ^ b := pow_pos (by decide) b
  have hcop_or : Nat.Coprime (5 ^ b) (c - 1) ∨ Nat.Coprime (5 ^ b) (c + 1) := by
    by_cases h5 : 5 ∣ c - 1
    · right
      refine Nat.Coprime.pow_left b ?_
      exact (h5prime.coprime_iff_not_dvd).2 fun h5' => by
        have hsub : 5 ∣ (c + 1) - (c - 1) := Nat.dvd_sub h5' h5
        have h2 : (c + 1) - (c - 1) = 2 := by omega
        rw [h2] at hsub
        omega
    · left
      exact Nat.Coprime.pow_left b ((h5prime.coprime_iff_not_dvd).2 h5)
  rcases hcop_or with hcop | hcop
  · have hdvd : 5 ^ b ∣ c + 1 := hcop.dvd_of_dvd_mul_left h5pow_dvd
    obtain ⟨k, hk⟩ := hdvd
    have hmul : (c - 1) * k = 2 ^ a := by
      apply Nat.eq_of_mul_eq_mul_right h5pos
      calc
        (c - 1) * k * 5 ^ b = (c - 1) * (5 ^ b * k) := by ring
        _ = (c - 1) * (c + 1) := by rw [← hk]
        _ = 2 ^ a * 5 ^ b := heq
    have hkpos : 1 ≤ k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      rw [hk0, mul_zero] at hmul
      exact absurd hmul.symm (pow_ne_zero a (by decide))
    have hcle : c - 1 ≤ 2 ^ a := by
      calc
        c - 1 = (c - 1) * 1 := (Nat.mul_one _).symm
        _ ≤ (c - 1) * k := Nat.mul_le_mul_left _ hkpos
        _ = 2 ^ a := hmul
    have h5le : 5 ^ b ≤ c + 1 := by
      rw [hk]
      exact Nat.le_mul_of_pos_right _ (by omega)
    omega
  · have hdvd : 5 ^ b ∣ c - 1 := hcop.dvd_of_dvd_mul_right h5pow_dvd
    obtain ⟨k, hk⟩ := hdvd
    have hmul : k * (c + 1) = 2 ^ a := by
      apply Nat.eq_of_mul_eq_mul_right h5pos
      calc
        k * (c + 1) * 5 ^ b = 5 ^ b * k * (c + 1) := by ring
        _ = (c - 1) * (c + 1) := by rw [← hk]
        _ = 2 ^ a * 5 ^ b := heq
    have hkpos : 1 ≤ k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      rw [hk0, zero_mul] at hmul
      exact absurd hmul.symm (pow_ne_zero a (by decide))
    have hcle : c + 1 ≤ 2 ^ a := by
      calc
        c + 1 = 1 * (c + 1) := (Nat.one_mul _).symm
        _ ≤ k * (c + 1) := Nat.mul_le_mul_right _ hkpos
        _ = 2 ^ a := hmul
    have h5le : 5 ^ b ≤ c - 1 := by
      rw [hk]
      exact Nat.le_mul_of_pos_right _ (by omega)
    omega

private lemma pow_two_add_two_lt_pow_five_d8 (n : ℕ) (hn : 2 ≤ n) :
    2 ^ (n + 4) + 2 < 5 ^ (n + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  induction m with
  | zero => decide
  | succ m ih =>
    have h1 : 2 ^ (m + 1 + 2 + 4) = 2 * 2 ^ (m + 2 + 4) := by ring
    have h2 : 5 ^ (m + 1 + 2 + 1) = 5 * 5 ^ (m + 2 + 1) := by ring
    omega

private lemma pow_two_add_two_lt_pow_five_d5 (n : ℕ) (hn : 1 ≤ n) :
    2 ^ (n - 1) + 2 < 5 ^ (n + 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  induction m with
  | zero => decide
  | succ m ih =>
    simp only [Nat.add_sub_cancel] at ih ⊢
    have h1 : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    have h2 : 5 ^ (m + 1 + 1 + 2) = 5 * 5 ^ (m + 1 + 2) := by ring
    omega

private lemma not_sq_ddd_five (n : ℕ) (hn : 1 ≤ n) : ¬ IsSquare (ddd 5 n) := by
  rintro ⟨r, hr⟩
  have h9 := nine_mul_ddd 5 n
  rw [hr] at h9
  have hsq : (3 * r) ^ 2 = 5 * 10 ^ (n + 1) + 4 := by nlinarith
  have heven : 2 ∣ 3 * r := by
    have h2sq : 2 ∣ (3 * r) * (3 * r) := by
      have h10 : 2 ∣ 10 ^ (n + 1) := dvd_pow (by decide : 2 ∣ 10) (Nat.succ_ne_zero n)
      have h5 : 2 ∣ 5 * 10 ^ (n + 1) + 4 := Nat.dvd_add (dvd_mul_of_dvd_right h10 5) (by decide)
      rw [← sq, hsq]
      exact h5
    exact (Nat.prime_two.dvd_mul.mp h2sq).elim id id
  obtain ⟨s, hs⟩ := heven
  have hs_pos : 1 ≤ s := by
    by_contra h0
    have hs0 : s = 0 := by omega
    rw [hs0, mul_zero] at hs
    rw [hs] at hsq
    have : 0 < 5 * 10 ^ (n + 1) := by positivity
    omega
  have hfact : (s - 1) * (s + 1) = 2 ^ (n - 1) * 5 ^ (n + 2) := by
    have h4 : 4 * ((s - 1) * (s + 1)) = 4 * (2 ^ (n - 1) * 5 ^ (n + 2)) := by
      have hmul_sub : (s - 1) * (s + 1) + 1 = s * s := by
        zify [hs_pos]
        ring
      have hten : 5 * 10 ^ (n + 1) = 4 * (2 ^ (n - 1) * 5 ^ (n + 2)) := by
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        simp only [Nat.add_sub_cancel]
        have : (10 : ℕ) = 2 * 5 := rfl
        rw [this, mul_pow]
        ring
      rw [hs] at hsq
      nlinarith
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) h4
  exact no_diff_sq_two_five hs_pos hfact (pow_two_add_two_lt_pow_five_d5 n hn)

private lemma not_sq_ddd_eight (n : ℕ) (hn : 1 ≤ n) : ¬ IsSquare (ddd 8 n) := by
  by_cases hn1 : n = 1
  · subst hn1
    rintro ⟨r, hr⟩
    have h89 : ddd 8 1 = 89 := by decide
    rw [h89] at hr
    have hlt : r < 10 := by nlinarith
    interval_cases r <;> omega
  · have hn2 : 2 ≤ n := by omega
    rintro ⟨r, hr⟩
    have h9 := nine_mul_ddd 8 n
    rw [hr] at h9
    have hsq : (3 * r) ^ 2 = 8 * 10 ^ (n + 1) + 1 := by nlinarith
    have hc : 1 ≤ 3 * r := by
      by_contra h0
      have hr0 : 3 * r = 0 := by omega
      rw [hr0] at hsq
      omega
    have hfact : (3 * r - 1) * (3 * r + 1) = 2 ^ (n + 4) * 5 ^ (n + 1) := by
      have hmul_sub : (3 * r - 1) * (3 * r + 1) + 1 = (3 * r) ^ 2 := by
        zify [hc]
        ring
      have hten : 8 * 10 ^ (n + 1) = 2 ^ (n + 4) * 5 ^ (n + 1) := by
        have : (10 : ℕ) = 2 * 5 := rfl
        rw [this, mul_pow]
        ring
      omega
    exact no_diff_sq_two_five hc hfact (pow_two_add_two_lt_pow_five_d8 n hn2)

theorem OMA.solution : OMA.R_mse_548549_R1.H1 := by
  intro d n hd1 hd8 hn
  have h100 := ddd_mod_hundred d n hn
  interval_cases d
  · exact not_sq_of_mod_ten (Or.inl (by omega))
  · exact not_sq_of_mod_ten (Or.inr (Or.inl (by omega)))
  · exact not_sq_of_mod_four (by omega)
  · exact not_sq_of_mod_twentyfive (by omega)
  · exact not_sq_ddd_five n hn
  · exact not_sq_of_mod_ten (Or.inr (Or.inr (Or.inl (by omega))))
  · exact not_sq_of_mod_ten (Or.inr (Or.inr (Or.inr (by omega))))
  · exact not_sq_ddd_eight n hn
