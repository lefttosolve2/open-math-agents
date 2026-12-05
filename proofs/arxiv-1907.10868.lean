import OMAStatements.S_arxiv_1907_10868
import Mathlib

open OMA.S_arxiv_1907_10868


lemma oma1907_m_succ (j : ℕ) : m (j + 1) = ∏ l : Fin (j + 1), (2 * m l ^ 4 + 1) := by
  rw [m]

lemma oma1907_m_odd (j : ℕ) : Odd (m j) := by
  cases j with
  | zero => rw [m]; exact odd_one
  | succ j =>
    rw [oma1907_m_succ]
    exact Finset.prod_induction _ Odd (fun a b ha hb => ha.mul hb) odd_one
      (fun x _ => ⟨m x ^ 4, by ring⟩)

lemma oma1907_N_mod (j : ℕ) : (2 * m j ^ 4 + 1) % 4 = 3 := by
  obtain ⟨t, ht⟩ := (oma1907_m_odd j).pow (n := 4)
  rw [ht]
  omega

lemma oma1907_not_sq (n : ℕ) (h : n % 4 = 3) : ¬ ∃ x y : ℕ, n = x ^ 2 + y ^ 2 := by
  rintro ⟨x, y, rfl⟩
  have key : ∀ a : ℕ, a ^ 2 % 4 = 0 ∨ a ^ 2 % 4 = 1 := by
    intro a
    rw [Nat.pow_mod]
    have : a % 4 < 4 := Nat.mod_lt _ (by norm_num)
    interval_cases a % 4 <;> simp
  have hx := key x
  have hy := key y
  omega

lemma oma1907_bad_prime (n : ℕ) (h : n % 4 = 3) :
    ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ Odd (padicValNat p n) := by
  have h1 := oma1907_not_sq n h
  rw [Nat.eq_sq_add_sq_iff] at h1
  push Not at h1
  obtain ⟨q, hq, hq4, hodd⟩ := h1
  exact ⟨q, Nat.prime_of_mem_primeFactors hq, hq4, Nat.not_even_iff_odd.mp hodd⟩

lemma oma1907_key (n p c : ℕ) (hn : n ≠ 0) (hc : c ≠ 0) (hp : p.Prime) (hp4 : p % 4 = 3)
    (hodd : Odd (padicValNat p n)) : ¬ ∃ a b : ℕ, n * c ^ 2 = a ^ 2 + b ^ 2 := by
  intro h
  rw [Nat.eq_sq_add_sq_iff] at h
  have := Fact.mk hp
  have hdiv : p ∣ n := by
    apply dvd_of_one_le_padicValNat
    rcases hodd with ⟨k, hk⟩
    omega
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  have hmem : p ∈ (n * c ^ 2).primeFactors := by
    rw [Nat.mem_primeFactors]
    exact ⟨hp, Dvd.dvd.mul_right hdiv _, mul_ne_zero hn hc2⟩
  have h2 := h p hmem hp4
  rw [padicValNat.mul hn hc2, padicValNat.pow] at h2
  rcases h2 with ⟨k, hk⟩
  rcases hodd with ⟨l, hl⟩
  omega

lemma oma1907_rat (n : ℕ) (x y : ℚ) (h : x ^ 2 + y ^ 2 = (n : ℚ)) :
    ∃ a b c : ℕ, c ≠ 0 ∧ n * c ^ 2 = a ^ 2 + b ^ 2 := by
  refine ⟨x.num.natAbs * y.den, y.num.natAbs * x.den, x.den * y.den,
    mul_ne_zero x.den_nz y.den_nz, ?_⟩
  have h2 : ((x.num : ℚ) * y.den) ^ 2 + ((y.num : ℚ) * x.den) ^ 2
      = n * ((x.den : ℚ) * y.den) ^ 2 := by
    rw [← Rat.mul_den_eq_num x, ← Rat.mul_den_eq_num y, ← h]
    ring
  have h3 : (x.num * y.den) ^ 2 + (y.num * x.den) ^ 2
      = (n : ℤ) * ((x.den : ℤ) * y.den) ^ 2 := by
    exact_mod_cast h2
  zify
  have e1 : (|x.num| * (y.den : ℤ)) ^ 2 = (x.num * y.den) ^ 2 := by
    rw [mul_pow, sq_abs, mul_pow]
  have e2 : (|y.num| * (x.den : ℤ)) ^ 2 = (y.num * x.den) ^ 2 := by
    rw [mul_pow, sq_abs, mul_pow]
  rw [e1, e2]
  exact h3.symm

lemma oma1907_dvd_m (l i : ℕ) (h : l < i) : (2 * m l ^ 4 + 1) ∣ m i := by
  obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  rw [oma1907_m_succ]
  exact Finset.dvd_prod_of_mem (fun l : Fin (i' + 1) => 2 * m l ^ 4 + 1)
    (Finset.mem_univ (⟨l, h⟩ : Fin (i' + 1)))

lemma oma1907_not_dvd_lt (p l i : ℕ) (hp : p.Prime) (h : l < i)
    (h1 : p ∣ 2 * m l ^ 4 + 1) : ¬ p ∣ 2 * m i ^ 4 + 1 := by
  intro h2
  have h3 : p ∣ m i := h1.trans (oma1907_dvd_m l i h)
  have h4 : p ∣ 2 * m i ^ 4 := Dvd.dvd.mul_left (dvd_pow h3 (by norm_num)) 2
  have h5 : p ∣ 1 := (Nat.dvd_add_right h4).mp h2
  exact hp.one_lt.ne' (Nat.dvd_one.mp h5)

lemma oma1907_not_dvd (p j k : ℕ) (hp : p.Prime) (h : j ≠ k)
    (h1 : p ∣ 2 * m j ^ 4 + 1) : ¬ p ∣ 2 * m k ^ 4 + 1 := by
  rcases lt_or_gt_of_ne h with hlt | hgt
  · exact oma1907_not_dvd_lt p j k hp hlt h1
  · intro h2
    exact oma1907_not_dvd_lt p k j hp hgt h2 h1

theorem OMA.solution : type_of% @OMA.S_arxiv_1907_10868.main := by
  refine ⟨?_, ?_⟩
  · rintro j ⟨x, y, -, h⟩
    obtain ⟨p, hp, hp4, hodd⟩ := oma1907_bad_prime (2 * m j ^ 4 + 1) (oma1907_N_mod j)
    obtain ⟨a, b, c, hc, habc⟩ := oma1907_rat _ x y h
    exact oma1907_key (2 * m j ^ 4 + 1) p c (by omega) hc hp hp4 hodd ⟨a, b, habc⟩
  · rintro j k hjk ⟨x, y, -, h⟩
    obtain ⟨p, hp, hp4, hodd⟩ := oma1907_bad_prime (2 * m j ^ 4 + 1) (oma1907_N_mod j)
    have := Fact.mk hp
    have hk0 : ((2 * m k ^ 4 + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h' : (((2 * m k ^ 4 + 1 : ℕ) : ℚ) * x) ^ 2 + (((2 * m k ^ 4 + 1 : ℕ) : ℚ) * y) ^ 2
        = (((2 * m j ^ 4 + 1) * (2 * m k ^ 4 + 1) : ℕ) : ℚ) := by
      rw [mul_pow, mul_pow, ← mul_add, h, Nat.cast_mul]
      field_simp
    obtain ⟨a, b, c, hc, habc⟩ := oma1907_rat _ _ _ h'
    have hdiv : p ∣ 2 * m j ^ 4 + 1 := by
      apply dvd_of_one_le_padicValNat
      rcases hodd with ⟨t, ht⟩
      omega
    have hndiv : ¬ p ∣ 2 * m k ^ 4 + 1 := oma1907_not_dvd p j k hp hjk hdiv
    have hodd' : Odd (padicValNat p ((2 * m j ^ 4 + 1) * (2 * m k ^ 4 + 1))) := by
      rw [padicValNat.mul (by omega) (by omega), padicValNat.eq_zero_of_not_dvd hndiv, add_zero]
      exact hodd
    exact oma1907_key _ p c (Nat.mul_ne_zero (by omega) (by omega)) hc hp hp4 hodd' ⟨a, b, habc⟩
