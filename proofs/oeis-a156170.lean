import OMAStatements.S_oeis_a156170

/-!
# Proof of OEIS A156170

We prove that the coefficients `a n` of the formal exponential
`exp(sum_{m >= 1} (sum_{k >= 1} k^m * x^k)^m / m)` satisfy
`Real.log (a n : ℝ) / ((n : ℝ) ^ 2 * Real.log 2 / 4) → 1` as `n → ∞`.

The proof proceeds by elementary two-sided bounds on `a n`:
1. Using `k ≤ 2 ^ (k - 1)` for `k ≥ 1`, induction on `j` gives
   `powerCoeff (innerCoeff m) j n ≤ 2 ^ n * 2 ^ (m * (n - j))`, hence
   `logCoeff n ≤ 2 ^ (2 * n) * 2 ^ (n ^ 2 / 4)`.
2. A second induction on `j` yields
   `powerCoeff logCoeff j n ≤ 2 ^ (3 * n) * 2 ^ (n ^ 2 / 4)`, and thus
   `a n ≤ 2 ^ (4 * n) * 2 ^ (n ^ 2 / 4)`.
3. Conversely, induction on `m` shows `2 ^ (M * (n - m)) ≤ powerCoeff (innerCoeff M) m n`
   whenever `m ≤ n ≤ 2 * m`. Setting `m = M = (n + 1) / 2` gives `m * (n - m) = n ^ 2 / 4`
   and `2 ^ (n ^ 2 / 4) / n ≤ a n` for `n ≥ 2`.
4. Taking logarithms and dividing by `n ^ 2 * Real.log 2 / 4`, both sides squeeze to `1`.
-/

namespace OMA.A156170Proof

open OMA.S_oeis_a156170
open scoped BigOperators Topology

private lemma innerCoeff_nonneg (m k : ℕ) : 0 ≤ innerCoeff m k := by
  unfold innerCoeff
  split_ifs <;> positivity

private lemma innerCoeff_zero (m : ℕ) : innerCoeff m 0 = 0 := by
  simp [innerCoeff]

private lemma powerCoeff_nonneg {f : ℕ → ℚ} (hf : ∀ k, 0 ≤ f k) :
    ∀ j n, 0 ≤ powerCoeff f j n
  | 0, n => by
      simp only [powerCoeff]
      split_ifs <;> norm_num
  | j + 1, n => by
      simp only [powerCoeff]
      exact Finset.sum_nonneg fun k _ => mul_nonneg (hf k) (powerCoeff_nonneg hf j (n - k))

private lemma powerCoeff_eq_zero_of_lt {f : ℕ → ℚ} (hf0 : f 0 = 0) :
    ∀ j n, n < j → powerCoeff f j n = 0
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | j + 1, n, h => by
      simp only [powerCoeff]
      apply Finset.sum_eq_zero
      intro k hk_mem
      simp only [Finset.mem_range] at hk_mem
      by_cases hk : k = 0
      · subst hk; simp [hf0]
      · have hlt : n - k < j := by omega
        simp [powerCoeff_eq_zero_of_lt hf0 j (n - k) hlt]

private lemma logCoeff_zero : logCoeff 0 = 0 := by
  simp [logCoeff]

private lemma logCoeff_nonneg (n : ℕ) : 0 ≤ logCoeff n := by
  unfold logCoeff
  exact Finset.sum_nonneg fun m _ =>
    div_nonneg (powerCoeff_nonneg (innerCoeff_nonneg m) m n) (Nat.cast_nonneg m)

private lemma nat_le_two_pow_pred : ∀ k : ℕ, 1 ≤ k → k ≤ 2 ^ (k - 1)
  | 0, h => absurd h (by omega)
  | 1, _ => by norm_num
  | k + 2, _ => by
      have ih := nat_le_two_pow_pred (k + 1) (by omega)
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      change k + 2 ≤ 2 ^ (k + 1)
      have h1 : k + 1 ≤ 2 ^ k := ih
      omega

private lemma innerCoeff_le_two_pow (m k : ℕ) (hk : 1 ≤ k) :
    innerCoeff m k ≤ (2 : ℚ) ^ (m * (k - 1)) := by
  have hk0 : k ≠ 0 := by omega
  simp only [innerCoeff, hk0, ↓reduceIte]
  have h1 : (k : ℚ) ≤ (2 : ℚ) ^ (k - 1) := by
    exact_mod_cast nat_le_two_pow_pred k hk
  calc
    (k : ℚ) ^ m ≤ ((2 : ℚ) ^ (k - 1)) ^ m :=
      pow_le_pow_left₀ (Nat.cast_nonneg k) h1 m
    _ = (2 : ℚ) ^ (m * (k - 1)) := by
      rw [← pow_mul, mul_comm]

private lemma sum_two_pow_sub_eq :
    ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, (2 : ℚ) ^ (n - k) = (2 : ℚ) ^ n - 1
  | 0 => by simp
  | n + 1 => by
      have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmem : n + 1 ∉ Finset.Icc 1 n := by
        simp only [Finset.mem_Icc]
        omega
      rw [hIcc, Finset.sum_insert hnotmem]
      have hsum :
          ∑ k ∈ Finset.Icc 1 n, (2 : ℚ) ^ (n + 1 - k) =
            2 * ∑ k ∈ Finset.Icc 1 n, (2 : ℚ) ^ (n - k) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k hk
        simp only [Finset.mem_Icc] at hk
        have hexp : n + 1 - k = (n - k) + 1 := by omega
        rw [hexp, pow_succ']
      rw [Nat.sub_self, pow_zero, hsum, sum_two_pow_sub_eq n]
      ring

private lemma sum_two_pow_sub_le (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (2 : ℚ) ^ (n - k) ≤ (2 : ℚ) ^ n := by
  rw [sum_two_pow_sub_eq]
  linarith

private lemma sum_range_eq_sum_Icc {f : ℕ → ℚ} (hf0 : f 0 = 0) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), f k = ∑ k ∈ Finset.Icc 1 n, f k := by
  have h : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have h0 : 0 ∉ Finset.Icc 1 n := by
    simp only [Finset.mem_Icc]
    omega
  rw [h, Finset.sum_insert h0, hf0, zero_add]

private lemma powerCoeff_innerCoeff_le (m : ℕ) :
    ∀ j n, powerCoeff (innerCoeff m) j n ≤ (2 : ℚ) ^ n * (2 : ℚ) ^ (m * (n - j))
  | 0, n => by
      simp only [powerCoeff]
      split_ifs with h
      · subst h; simp
      · positivity
  | j + 1, n => by
      simp only [powerCoeff]
      rw [sum_range_eq_sum_Icc (by simp [innerCoeff_zero])]
      calc
        ∑ k ∈ Finset.Icc 1 n, innerCoeff m k * powerCoeff (innerCoeff m) j (n - k)
          ≤ ∑ k ∈ Finset.Icc 1 n, (2 : ℚ) ^ (n - k) * (2 : ℚ) ^ (m * (n - (j + 1))) := by
            apply Finset.sum_le_sum
            intro k hk
            simp only [Finset.mem_Icc] at hk
            by_cases hlt : n - k < j
            · rw [powerCoeff_eq_zero_of_lt (innerCoeff_zero m) j (n - k) hlt, mul_zero]
              positivity
            · have h1 := innerCoeff_le_two_pow m k hk.1
              have h2 := powerCoeff_innerCoeff_le m j (n - k)
              have hmul := mul_le_mul h1 h2
                (powerCoeff_nonneg (innerCoeff_nonneg m) j (n - k)) (by positivity)
              have hexp : m * (k - 1) + m * (n - k - j) = m * (n - (j + 1)) := by
                rw [← mul_add]
                congr 1
                omega
              calc
                innerCoeff m k * powerCoeff (innerCoeff m) j (n - k)
                  ≤ (2 : ℚ) ^ (m * (k - 1)) * ((2 : ℚ) ^ (n - k) * (2 : ℚ) ^ (m * (n - k - j))) :=
                    hmul
                _ = (2 : ℚ) ^ (n - k) * ((2 : ℚ) ^ (m * (k - 1)) * (2 : ℚ) ^ (m * (n - k - j))) := by
                    ring
                _ = (2 : ℚ) ^ (n - k) * (2 : ℚ) ^ (m * (n - (j + 1))) := by
                    rw [← pow_add, hexp]
        _ = (∑ k ∈ Finset.Icc 1 n, (2 : ℚ) ^ (n - k)) * (2 : ℚ) ^ (m * (n - (j + 1))) := by
            rw [Finset.sum_mul]
        _ ≤ (2 : ℚ) ^ n * (2 : ℚ) ^ (m * (n - (j + 1))) :=
            mul_le_mul_of_nonneg_right (sum_two_pow_sub_le n) (by positivity)

private lemma mul_sub_le_sq_div_four (m n : ℕ) : m * (n - m) ≤ n ^ 2 / 4 := by
  rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 4)]
  rcases le_or_gt m n with h | h
  · zify [h]
    nlinarith [sq_nonneg ((n : ℤ) - 2 * (m : ℤ))]
  · have : n - m = 0 := by omega
    simp [this]

private lemma logCoeff_le (n : ℕ) :
    logCoeff n ≤ (2 : ℚ) ^ (2 * n) * (2 : ℚ) ^ (n ^ 2 / 4) := by
  unfold logCoeff
  calc
    ∑ m ∈ Finset.Icc 1 n, powerCoeff (innerCoeff m) m n / (m : ℚ)
      ≤ ∑ _m ∈ Finset.Icc 1 n, (2 : ℚ) ^ n * (2 : ℚ) ^ (n ^ 2 / 4) := by
        apply Finset.sum_le_sum
        intro m hm
        simp only [Finset.mem_Icc] at hm
        have hm1 : (1 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm.1
        have hdiv : powerCoeff (innerCoeff m) m n / (m : ℚ) ≤ powerCoeff (innerCoeff m) m n :=
          div_le_self (powerCoeff_nonneg (innerCoeff_nonneg m) m n) hm1
        have hpow : (2 : ℚ) ^ (m * (n - m)) ≤ (2 : ℚ) ^ (n ^ 2 / 4) :=
          pow_le_pow_right₀ (by norm_num) (mul_sub_le_sq_div_four m n)
        exact hdiv.trans ((powerCoeff_innerCoeff_le m m n).trans
          (mul_le_mul_of_nonneg_left hpow (by positivity)))
    _ = (n : ℚ) * ((2 : ℚ) ^ n * (2 : ℚ) ^ (n ^ 2 / 4)) := by
        simp [Nat.card_Icc]
    _ ≤ (2 : ℚ) ^ n * ((2 : ℚ) ^ n * (2 : ℚ) ^ (n ^ 2 / 4)) := by
        have hn : (n : ℚ) ≤ (2 : ℚ) ^ n := by
          exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
        exact mul_le_mul_of_nonneg_right hn (by positivity)
    _ = (2 : ℚ) ^ (2 * n) * (2 : ℚ) ^ (n ^ 2 / 4) := by
        rw [← mul_assoc, ← pow_add, two_mul]

private lemma sq_div_four_add_le (k n : ℕ) (hk : k ≤ n) :
    k ^ 2 / 4 + (n - k) ^ 2 / 4 ≤ n ^ 2 / 4 := by
  rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 4)]
  have h1 : k ^ 2 / 4 * 4 ≤ k ^ 2 := Nat.div_mul_le_self (k ^ 2) 4
  have h2 : (n - k) ^ 2 / 4 * 4 ≤ (n - k) ^ 2 := Nat.div_mul_le_self ((n - k) ^ 2) 4
  have h3 : k ^ 2 + (n - k) ^ 2 ≤ n ^ 2 := by
    zify [hk]
    nlinarith
  omega

private lemma powerCoeff_logCoeff_le :
    ∀ j n, powerCoeff logCoeff j n ≤ (2 : ℚ) ^ (3 * n) * (2 : ℚ) ^ (n ^ 2 / 4)
  | 0, n => by
      simp only [powerCoeff]
      split_ifs with h
      · subst h; simp
      · positivity
  | j + 1, n => by
      simp only [powerCoeff]
      rw [sum_range_eq_sum_Icc (by simp [logCoeff_zero])]
      calc
        ∑ k ∈ Finset.Icc 1 n, logCoeff k * powerCoeff logCoeff j (n - k)
          ≤ ∑ k ∈ Finset.Icc 1 n,
              ((2 : ℚ) ^ (2 * n) * (2 : ℚ) ^ (n - k)) * (2 : ℚ) ^ (n ^ 2 / 4) := by
            apply Finset.sum_le_sum
            intro k hk
            simp only [Finset.mem_Icc] at hk
            have h1 := logCoeff_le k
            have h2 := powerCoeff_logCoeff_le j (n - k)
            have hmul := mul_le_mul h1 h2
              (powerCoeff_nonneg logCoeff_nonneg j (n - k)) (by positivity)
            have hexp1 : 2 * k + 3 * (n - k) = 2 * n + (n - k) := by omega
            have hpow2 : (2 : ℚ) ^ (k ^ 2 / 4 + (n - k) ^ 2 / 4) ≤ (2 : ℚ) ^ (n ^ 2 / 4) :=
              pow_le_pow_right₀ (by norm_num) (sq_div_four_add_le k n hk.2)
            calc
              logCoeff k * powerCoeff logCoeff j (n - k)
                ≤ ((2 : ℚ) ^ (2 * k) * (2 : ℚ) ^ (k ^ 2 / 4)) *
                    ((2 : ℚ) ^ (3 * (n - k)) * (2 : ℚ) ^ ((n - k) ^ 2 / 4)) := hmul
              _ = ((2 : ℚ) ^ (2 * k) * (2 : ℚ) ^ (3 * (n - k))) *
                    ((2 : ℚ) ^ (k ^ 2 / 4) * (2 : ℚ) ^ ((n - k) ^ 2 / 4)) := by ring
              _ = (2 : ℚ) ^ (2 * k + 3 * (n - k)) * (2 : ℚ) ^ (k ^ 2 / 4 + (n - k) ^ 2 / 4) := by
                    rw [← pow_add, ← pow_add]
              _ = ((2 : ℚ) ^ (2 * n) * (2 : ℚ) ^ (n - k)) *
                    (2 : ℚ) ^ (k ^ 2 / 4 + (n - k) ^ 2 / 4) := by
                    rw [hexp1, pow_add]
              _ ≤ ((2 : ℚ) ^ (2 * n) * (2 : ℚ) ^ (n - k)) * (2 : ℚ) ^ (n ^ 2 / 4) :=
                    mul_le_mul_of_nonneg_left hpow2 (by positivity)
        _ = (2 : ℚ) ^ (2 * n) * (∑ k ∈ Finset.Icc 1 n, (2 : ℚ) ^ (n - k)) *
              (2 : ℚ) ^ (n ^ 2 / 4) := by
            rw [← Finset.sum_mul, ← Finset.mul_sum]
        _ ≤ (2 : ℚ) ^ (2 * n) * (2 : ℚ) ^ n * (2 : ℚ) ^ (n ^ 2 / 4) := by
            apply mul_le_mul_of_nonneg_right
            · exact mul_le_mul_of_nonneg_left (sum_two_pow_sub_le n) (by positivity)
            · positivity
        _ = (2 : ℚ) ^ (3 * n) * (2 : ℚ) ^ (n ^ 2 / 4) := by
            rw [← pow_add, show 2 * n + n = 3 * n by omega]

private lemma a_le (n : ℕ) :
    a n ≤ (2 : ℚ) ^ (4 * n) * (2 : ℚ) ^ (n ^ 2 / 4) := by
  unfold a
  calc
    ∑ j ∈ Finset.range (n + 1), powerCoeff logCoeff j n / (j.factorial : ℚ)
      ≤ ∑ _j ∈ Finset.range (n + 1), (2 : ℚ) ^ (3 * n) * (2 : ℚ) ^ (n ^ 2 / 4) := by
        apply Finset.sum_le_sum
        intro j _
        have hfac : (1 : ℚ) ≤ (j.factorial : ℚ) := by
          exact_mod_cast Nat.factorial_pos j
        exact (div_le_self (powerCoeff_nonneg logCoeff_nonneg j n) hfac).trans
          (powerCoeff_logCoeff_le j n)
    _ = ((n + 1 : ℕ) : ℚ) * ((2 : ℚ) ^ (3 * n) * (2 : ℚ) ^ (n ^ 2 / 4)) := by
        simp
    _ ≤ (2 : ℚ) ^ n * ((2 : ℚ) ^ (3 * n) * (2 : ℚ) ^ (n ^ 2 / 4)) := by
        have hn : ((n + 1 : ℕ) : ℚ) ≤ (2 : ℚ) ^ n := by
          exact_mod_cast Nat.lt_two_pow_self (n := n)
        exact mul_le_mul_of_nonneg_right hn (by positivity)
    _ = (2 : ℚ) ^ (4 * n) * (2 : ℚ) ^ (n ^ 2 / 4) := by
        rw [← mul_assoc, ← pow_add, show n + 3 * n = 4 * n by omega]

private lemma two_pow_le_powerCoeff_innerCoeff (M : ℕ) :
    ∀ m n, m ≤ n → n ≤ 2 * m → (2 : ℚ) ^ (M * (n - m)) ≤ powerCoeff (innerCoeff M) m n
  | 0, n, _, h2 => by
      have hn : n = 0 := by omega
      subst hn
      simp [powerCoeff]
  | m + 1, n, h1, h2 => by
      simp only [powerCoeff]
      by_cases hnm : n = m + 1
      · subst hnm
        have hmem : 1 ∈ Finset.range (m + 1 + 1) := by
          simp only [Finset.mem_range]; omega
        have hle := Finset.single_le_sum
          (fun k _ => mul_nonneg (innerCoeff_nonneg M k)
            (powerCoeff_nonneg (innerCoeff_nonneg M) m (m + 1 - k))) hmem
        have ih := two_pow_le_powerCoeff_innerCoeff M m m (le_refl m) (by omega)
        simp only [Nat.sub_self, mul_zero, pow_zero] at ih ⊢
        have hinner1 : innerCoeff M 1 = 1 := by simp [innerCoeff]
        have hsub : m + 1 - 1 = m := by omega
        rw [hinner1, one_mul, hsub] at hle
        exact ih.trans hle
      · have hmem : 2 ∈ Finset.range (n + 1) := by
          simp only [Finset.mem_range]; omega
        have hle := Finset.single_le_sum
          (fun k _ => mul_nonneg (innerCoeff_nonneg M k)
            (powerCoeff_nonneg (innerCoeff_nonneg M) m (n - k))) hmem
        have ih := two_pow_le_powerCoeff_innerCoeff M m (n - 2) (by omega) (by omega)
        have hinner2 : innerCoeff M 2 = (2 : ℚ) ^ M := by simp [innerCoeff]
        rw [hinner2] at hle
        have hexp : M + M * (n - 2 - m) = M * (n - (m + 1)) := by
          calc
            M + M * (n - 2 - m) = M * (1 + (n - 2 - m)) := by ring
            _ = M * (n - (m + 1)) := by congr 1; omega
        calc
          (2 : ℚ) ^ (M * (n - (m + 1)))
            = (2 : ℚ) ^ M * (2 : ℚ) ^ (M * (n - 2 - m)) := by
              rw [← pow_add, hexp]
          _ ≤ (2 : ℚ) ^ M * powerCoeff (innerCoeff M) m (n - 2) :=
              mul_le_mul_of_nonneg_left ih (by positivity)
          _ ≤ _ := hle

private lemma half_mul_sub_eq_sq_div_four (n : ℕ) :
    ((n + 1) / 2) * (n - (n + 1) / 2) = n ^ 2 / 4 := by
  have hdiv : n = 2 * (n / 2) + n % 2 := (Nat.div_add_mod n 2).symm
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · set q := n / 2
    have hn : n = 2 * q := by omega
    have h1 : (n + 1) / 2 = q := by omega
    rw [h1, hn]
    have h2 : 2 * q - q = q := by omega
    rw [h2]
    have h3 : (2 * q) ^ 2 = 4 * (q * q) := by ring
    rw [h3, Nat.mul_div_right _ (by norm_num : 0 < 4)]
  · set q := n / 2
    have hn : n = 2 * q + 1 := by omega
    have h1 : (n + 1) / 2 = q + 1 := by omega
    rw [h1, hn]
    have h2 : 2 * q + 1 - (q + 1) = q := by omega
    rw [h2]
    have h3 : (2 * q + 1) ^ 2 = 4 * ((q + 1) * q) + 1 := by ring
    rw [h3]
    omega

private lemma a_ge (n : ℕ) (hn : 2 ≤ n) :
    (2 : ℚ) ^ (n ^ 2 / 4) / (n : ℚ) ≤ a n := by
  have h1mem : 1 ∈ Finset.range (n + 1) := by
    simp only [Finset.mem_range]; omega
  have ha1 : powerCoeff logCoeff 1 n / ((1 : ℕ).factorial : ℚ) ≤ a n := by
    unfold a
    exact Finset.single_le_sum
      (fun j _ => div_nonneg (powerCoeff_nonneg logCoeff_nonneg j n) (Nat.cast_nonneg _)) h1mem
  have hpow1 : logCoeff n ≤ powerCoeff logCoeff 1 n := by
    simp only [powerCoeff]
    have hnmem : n ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_self n)
    have hle := Finset.single_le_sum
      (f := fun k => logCoeff k * (if n - k = 0 then (1 : ℚ) else 0))
      (fun k _ => mul_nonneg (logCoeff_nonneg k) (by split_ifs <;> norm_num)) hnmem
    simpa using hle
  set m := (n + 1) / 2
  have hm1 : 1 ≤ m := by omega
  have hmn : m ≤ n := by omega
  have hn2m : n ≤ 2 * m := by omega
  have hmem : m ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hm1, hmn⟩
  have hlog : powerCoeff (innerCoeff m) m n / (m : ℚ) ≤ logCoeff n := by
    unfold logCoeff
    exact Finset.single_le_sum
      (fun k _ => div_nonneg (powerCoeff_nonneg (innerCoeff_nonneg k) k n) (Nat.cast_nonneg _))
      hmem
  have hinner : (2 : ℚ) ^ (n ^ 2 / 4) ≤ powerCoeff (innerCoeff m) m n := by
    rw [← half_mul_sub_eq_sq_div_four n]
    exact two_pow_le_powerCoeff_innerCoeff m m n hmn hn2m
  have hmpos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (by omega : 0 < m)
  have hmle : (m : ℚ) ≤ (n : ℚ) := by exact_mod_cast hmn
  calc
    (2 : ℚ) ^ (n ^ 2 / 4) / (n : ℚ)
      ≤ (2 : ℚ) ^ (n ^ 2 / 4) / (m : ℚ) :=
        div_le_div_of_nonneg_left (by positivity) hmpos hmle
    _ ≤ powerCoeff (innerCoeff m) m n / (m : ℚ) :=
        div_le_div_of_nonneg_right hinner hmpos.le
    _ ≤ logCoeff n := hlog
    _ ≤ powerCoeff logCoeff 1 n := hpow1
    _ = powerCoeff logCoeff 1 n / ((1 : ℕ).factorial : ℚ) := by simp
    _ ≤ a n := ha1

private lemma main_proof :
    Filter.Tendsto
      (fun n : ℕ => Real.log (a n : ℝ) / ((n : ℝ) ^ 2 * Real.log 2 / 4))
      Filter.atTop (𝓝 1) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let lower : ℕ → ℝ := fun n =>
    1 - (4 / (n : ℝ) ^ 2 + 4 / (Real.log 2 * (n : ℝ)))
  let upper : ℕ → ℝ := fun n =>
    1 + 16 / (n : ℝ)
  have hlower_tendsto : Filter.Tendsto lower Filter.atTop (𝓝 1) := by
    have hinv : Filter.Tendsto (fun n : ℕ => (n : ℝ)⁻¹) Filter.atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have h1 : Filter.Tendsto (fun n : ℕ => 4 / (n : ℝ) ^ 2) Filter.atTop (𝓝 0) := by
      have hsq : Filter.Tendsto (fun n : ℕ => 4 * ((n : ℝ)⁻¹ * (n : ℝ)⁻¹)) Filter.atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (4 : ℝ))).mul (hinv.mul hinv)
      refine hsq.congr fun n => ?_
      ring
    have h2 : Filter.Tendsto (fun n : ℕ => 4 / (Real.log 2 * (n : ℝ))) Filter.atTop (𝓝 0) := by
      have hlin : Filter.Tendsto (fun n : ℕ => (4 / Real.log 2) * (n : ℝ)⁻¹) Filter.atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := 4 / Real.log 2)).mul hinv
      refine hlin.congr fun n => ?_
      ring
    simpa [lower] using tendsto_const_nhds.sub (h1.add h2)
  have hupper_tendsto : Filter.Tendsto upper Filter.atTop (𝓝 1) := by
    have hinv : Filter.Tendsto (fun n : ℕ => (n : ℝ)⁻¹) Filter.atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have h1 : Filter.Tendsto (fun n : ℕ => 16 / (n : ℝ)) Filter.atTop (𝓝 0) := by
      have hlin : Filter.Tendsto (fun n : ℕ => 16 * (n : ℝ)⁻¹) Filter.atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (16 : ℝ))).mul hinv
      refine hlin.congr fun n => ?_
      ring
    simpa [upper] using tendsto_const_nhds.add h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower_tendsto hupper_tendsto ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hc_pos : 0 < (n : ℝ) ^ 2 * Real.log 2 / 4 := by positivity
    have hge_rat : (2 : ℚ) ^ (n ^ 2 / 4) / (n : ℚ) ≤ a n := a_ge n hn
    have hge_real : (2 : ℝ) ^ (n ^ 2 / 4) / (n : ℝ) ≤ (a n : ℝ) := by
      have h := (Rat.cast_le (K := ℝ)).mpr hge_rat
      simpa using h
    have hlhs_pos : 0 < (2 : ℝ) ^ (n ^ 2 / 4) / (n : ℝ) := by positivity
    have hlog_le : Real.log ((2 : ℝ) ^ (n ^ 2 / 4) / (n : ℝ)) ≤ Real.log (a n : ℝ) :=
      Real.log_le_log hlhs_pos hge_real
    rw [Real.log_div (by positivity) hn_pos.ne', Real.log_pow] at hlog_le
    have hdiv_ge : (n : ℝ) ^ 2 / 4 - 1 ≤ ((n ^ 2 / 4 : ℕ) : ℝ) := by
      have hnat : n ^ 2 < 4 * (n ^ 2 / 4 + 1) := by omega
      have hreal : (n : ℝ) ^ 2 < 4 * (((n ^ 2 / 4 : ℕ) : ℝ) + 1) := by exact_mod_cast hnat
      linarith
    have hlogn_le : Real.log (n : ℝ) ≤ (n : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos hn_pos]
    have hnum : (n : ℝ) ^ 2 * Real.log 2 / 4 - Real.log 2 - (n : ℝ) ≤ Real.log (a n : ℝ) := by
      have h1 : ((n : ℝ) ^ 2 / 4 - 1) * Real.log 2 ≤ ((n ^ 2 / 4 : ℕ) : ℝ) * Real.log 2 :=
        mul_le_mul_of_nonneg_right hdiv_ge hlog2.le
      linarith
    have hdiv := div_le_div_of_nonneg_right hnum hc_pos.le
    have heq :
        ((n : ℝ) ^ 2 * Real.log 2 / 4 - Real.log 2 - (n : ℝ)) / ((n : ℝ) ^ 2 * Real.log 2 / 4) =
          lower n := by
      simp only [lower]
      field_simp [hn_pos.ne', hlog2.ne']
      ring
    linarith
  · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hc_pos : 0 < (n : ℝ) ^ 2 * Real.log 2 / 4 := by positivity
    have hge_rat : (2 : ℚ) ^ (n ^ 2 / 4) / (n : ℚ) ≤ a n := a_ge n hn
    have ha_pos : 0 < (a n : ℝ) := by
      have hge_real : (2 : ℝ) ^ (n ^ 2 / 4) / (n : ℝ) ≤ (a n : ℝ) := by
        have h := (Rat.cast_le (K := ℝ)).mpr hge_rat
        simpa using h
      exact lt_of_lt_of_le (by positivity) hge_real
    have hle_rat : a n ≤ (2 : ℚ) ^ (4 * n) * (2 : ℚ) ^ (n ^ 2 / 4) := a_le n
    have hle_real : (a n : ℝ) ≤ (2 : ℝ) ^ (4 * n) * (2 : ℝ) ^ (n ^ 2 / 4) := by
      have h := (Rat.cast_le (K := ℝ)).mpr hle_rat
      simpa using h
    have hlog_le : Real.log (a n : ℝ) ≤ Real.log ((2 : ℝ) ^ (4 * n) * (2 : ℝ) ^ (n ^ 2 / 4)) :=
      Real.log_le_log ha_pos hle_real
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hlog_le
    have hdiv_le : ((n ^ 2 / 4 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 / 4 := by
      have hnat : 4 * (n ^ 2 / 4) ≤ n ^ 2 := Nat.mul_div_le (n ^ 2) 4
      have hreal : 4 * ((n ^ 2 / 4 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hnat
      linarith
    have hnum : Real.log (a n : ℝ) ≤ (4 * (n : ℝ)) * Real.log 2 + (n : ℝ) ^ 2 * Real.log 2 / 4 := by
      have h1 : ((n ^ 2 / 4 : ℕ) : ℝ) * Real.log 2 ≤ ((n : ℝ) ^ 2 / 4) * Real.log 2 :=
        mul_le_mul_of_nonneg_right hdiv_le hlog2.le
      have h4n : ((4 * n : ℕ) : ℝ) = 4 * (n : ℝ) := by push_cast; ring
      rw [h4n] at hlog_le
      linarith
    have hdiv := div_le_div_of_nonneg_right hnum hc_pos.le
    have heq :
        ((4 * (n : ℝ)) * Real.log 2 + (n : ℝ) ^ 2 * Real.log 2 / 4) /
            ((n : ℝ) ^ 2 * Real.log 2 / 4) =
          upper n := by
      simp only [upper]
      field_simp [hn_pos.ne', hlog2.ne']
      ring
    linarith

end OMA.A156170Proof

open OMA.A156170Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a156170.main :=
  main_proof
