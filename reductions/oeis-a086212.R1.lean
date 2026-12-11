import OMAStatements.S_oeis_a086212
import Mathlib

-- Credit: @max-otc

namespace OMA.R_oeis_a086212_R1

open OMA.S_oeis_a086212 (a)

private abbrev decimal (n : ℕ) : ℕ := Nat.ofDigits 10 (Nat.digits 2 n)

private theorem decimal_step (n : ℕ) : decimal n = n % 2 + 10 * decimal (n / 2) := by
  cases n with
  | zero => rfl
  | succ n =>
    change Nat.ofDigits 10 (Nat.digits 2 (n + 1)) = _
    rw [Nat.digits_of_two_le_of_pos (by decide) (Nat.succ_pos n), Nat.ofDigits_cons]

private theorem decimal_strict : StrictMono decimal := by
  intro m n
  induction n using Nat.strong_induction_on generalizing m with
  | h n ih =>
    intro hmn
    by_cases h : m / 2 = n / 2
    · rw [decimal_step m, decimal_step n, h]
      omega
    have hlt : m / 2 < n / 2 := by omega
    have hdec := ih (n / 2) (by omega) hlt
    rw [decimal_step m, decimal_step n]
    omega

private theorem double_modEq {u v r s q : ℕ} (hr : r < 2) (hs : s < 2) :
    r + 2 * u ≡ s + 2 * v [MOD 2 * q] ↔ r = s ∧ u ≡ v [MOD q] := by
  constructor
  · intro h
    have hlow := h.of_dvd (dvd_mul_right 2 q)
    have he : r = s := by
      change (r + 2 * u) % 2 = (s + 2 * v) % 2 at hlow
      omega
    subst s
    exact ⟨rfl, Nat.ModEq.mul_left_cancel' (by decide) (Nat.ModEq.add_left_cancel' r h)⟩
  · rintro ⟨rfl, h⟩
    exact (Nat.ModEq.refl r).add (h.mul_left' 2)

private theorem decimal_modEq (k m n : ℕ) : decimal m ≡ decimal n [MOD 2 ^ k] ↔ m ≡ n [MOD 2 ^ k] := by
  induction k generalizing m n with
  | zero => simp [Nat.ModEq, Nat.mod_one]
  | succ k ih =>
    rw [pow_succ', decimal_step m, decimal_step n]
    have hdec : (m % 2 + 10 * decimal (m / 2) ≡ n % 2 + 10 * decimal (n / 2) [MOD 2 * 2 ^ k]) ↔
        m % 2 = n % 2 ∧ 5 * decimal (m / 2) ≡ 5 * decimal (n / 2) [MOD 2 ^ k] := by
      simpa only [← Nat.mul_assoc] using
        (double_modEq (u := 5 * decimal (m / 2)) (v := 5 * decimal (n / 2))
          (q := 2 ^ k) (Nat.mod_lt m (by decide)) (Nat.mod_lt n (by decide)))
    have hnat : (m ≡ n [MOD 2 * 2 ^ k]) ↔ m % 2 = n % 2 ∧ m / 2 ≡ n / 2 [MOD 2 ^ k] := by
      simpa only [Nat.mod_add_div] using
        (double_modEq (u := m / 2) (v := n / 2) (q := 2 ^ k)
          (Nat.mod_lt m (by decide)) (Nat.mod_lt n (by decide)))
    have hcop : (2 ^ k).Coprime 5 := (by decide : (2 : ℕ).Coprime 5).pow_left k
    rw [hdec, hnat, ← ih (m / 2) (n / 2)]
    exact and_congr_right fun _ => ⟨Nat.ModEq.cancel_left_of_coprime hcop, Nat.ModEq.mul_left 5⟩

private theorem nested (n : ℕ) : a n = decimal (decimal n) := rfl

/-- Reading the binary digits twice preserves equality of every low-bit prefix in both directions. -/
theorem low_bits (k m n : ℕ) : a m ≡ a n [MOD 2 ^ k] ↔ m ≡ n [MOD 2 ^ k] := by
  rw [nested, nested, decimal_modEq, decimal_modEq]

private theorem decimal_mod2 (n : ℕ) : decimal n % 2 = n % 2 := by
  rw [decimal_step n]
  omega

private theorem decimal_mod4 (n : ℕ) : decimal n % 4 = n % 4 := by
  have h := decimal_mod2 (n / 2)
  rw [decimal_step n]
  omega

private theorem decimal_mod8 (n : ℕ) : decimal n % 8 = n % 8 := by
  have h := decimal_mod4 (n / 2)
  rw [decimal_step n]
  omega

private theorem decimal_mod16 (n : ℕ) : decimal n % 16 = (n + 8 * (n / 2 % 2)) % 16 := by
  have h := decimal_mod8 (n / 2)
  rw [decimal_step n]
  omega

/-- The double recoding fixes the four lowest bits. -/
theorem nested_mod16 (n : ℕ) : a n % 16 = n % 16 := by
  have h₄ := decimal_mod4 n
  have h₂ : decimal n / 2 % 2 = n / 2 % 2 := by omega
  have h₁₆ := decimal_mod16 n
  rw [nested, decimal_mod16, h₂]
  omega

/-- The final decimal digit is the least significant bit of the original input. -/
theorem units_digit (n : ℕ) : a n % 10 = n % 2 := by
  rw [nested, decimal_step (decimal n), ← decimal_mod2 n]
  omega

private theorem digits_mod_three (l : List ℕ) : Nat.ofDigits 10 l ≡ l.sum [MOD 3] := by
  induction l with
  | nil => rfl
  | cons d l ih =>
    rw [Nat.ofDigits_cons, List.sum_cons]
    simpa using (Nat.ModEq.refl d).add ((show (10 : ℕ) ≡ 1 [MOD 3] by decide).mul ih)

/-- Divisibility by three is exactly the usual digit-sum test on the middle integer's binary digits. -/
theorem mod_three (n : ℕ) : a n % 3 = (Nat.digits 2 (decimal n)).sum % 3 :=
  digits_mod_three _

private abbrev balance (l : List ℕ) : ℤ := l.foldr (fun d z => (d : ℤ) - z) 0

private theorem digits_mod_eleven (l : List ℕ) : ((Nat.ofDigits 10 l : ℕ) : ℤ) ≡ balance l [ZMOD 11] := by
  induction l with
  | nil => rfl
  | cons d l ih =>
    rw [Nat.ofDigits_cons, Nat.cast_add, Nat.cast_mul]
    simpa [balance, sub_eq_add_neg] using
      (Int.ModEq.refl (d : ℤ)).add ((show (10 : ℤ) ≡ -1 [ZMOD 11] by decide).mul ih)

/-- Divisibility by eleven is equivalent to divisibility of the signed alternating sum. -/
theorem eleven_dvd (n : ℕ) : 11 ∣ a n ↔ (11 : ℤ) ∣ balance (Nat.digits 2 (decimal n)) := by
  have h := digits_mod_eleven (Nat.digits 2 (decimal n))
  change (a n : ℤ) ≡ balance (Nat.digits 2 (decimal n)) [ZMOD 11] at h
  rw [← Int.natCast_dvd_natCast, ← Int.modEq_zero_iff_dvd, ← Int.modEq_zero_iff_dvd]
  exact ⟨h.symm.trans, h.trans⟩

private theorem a_strict : StrictMono a := decimal_strict.comp decimal_strict

private theorem odd_input {n : ℕ} (hp : (a n).Prime) : n % 2 = 1 := by
  have hunit := units_digit n
  have hne : a n ≠ 2 := by omega
  have ho := hp.eq_two_or_odd.resolve_left hne
  omega

private theorem composite {p : ℕ} (d : ℕ) (hd : 1 < d) (hlt : d < p) (h : d ∣ p) : ¬ p.Prime := by
  intro hp
  rcases hp.eq_one_or_self_of_dvd d h with he | he <;> omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
/-- The only prime produced by an input at most 31 is 1100101 at input 5. -/
theorem small_primes {n : ℕ} (hn : n ≤ 31) : (a n).Prime ↔ n = 5 := by
  constructor
  · intro hp
    have hodd := odd_input hp
    interval_cases n <;> try omega
    · exact False.elim ((by decide : ¬ Nat.Prime 1) hp)
    · exact False.elim (composite (p := 1011) 3 (by decide) (by decide) (by decide) hp)
    · exact False.elim (composite (p := 1101111) 3 (by decide) (by decide) (by decide) hp)
    · exact False.elim (composite (p := 1111101001) 383 (by decide) (by decide) (by decide) hp)
    · exact False.elim (composite (p := 1111110011) 11 (by decide) (by decide) (by decide) hp)
    · exact False.elim (composite (p := 10001001101) 7 (by decide) (by decide) (by decide) hp)
    · exact False.elim (composite (p := 10001010111) 3 (by decide) (by decide) (by decide) hp)
    · exact False.elim (composite (p := 10011100010001) 3 (by decide) (by decide) (by decide) hp)
    · exact False.elim (composite (p := 10011100011011) 11 (by decide) (by decide) (by decide) hp)
    · exact False.elim (composite (p := 10011101110101) 3 (by decide) (by decide) (by decide) hp)
    · exact False.elim (composite (p := 10011101111111) 26099 (by decide) (by decide) (by decide) hp)
    · exact False.elim (composite (p := 10101011111001) 3 (by decide) (by decide) (by decide) hp)
    · exact False.elim (composite (p := 10101100000011) 3 (by decide) (by decide) (by decide) hp)
    · exact False.elim (composite (p := 10101101011101) 3 (by decide) (by decide) (by decide) hp)
    · exact False.elim (composite (p := 10101101100111) 3 (by decide) (by decide) (by decide) hp)
  · rintro rfl
    change Nat.Prime 1100101
    rw [Nat.prime_def_minFac]
    decide +kernel

/-- Beyond the certified initial range, prime outputs pass both digit tests. -/
theorem prime_digit_filters {n : ℕ} (hn : 31 < n) (hp : (a n).Prime) :
    (Nat.digits 2 (decimal n)).sum % 3 ≠ 0 ∧ ¬ (11 : ℤ) ∣ balance (Nat.digits 2 (decimal n)) := by
  have hsmall : 11 < a n := lt_trans (by decide : 11 < a 5) (a_strict (by omega : 5 < n))
  constructor
  · intro hs
    have hd : 3 ∣ a n := Nat.dvd_of_mod_eq_zero ((mod_three n).trans hs)
    rcases hp.eq_one_or_self_of_dvd 3 hd with h | h <;> omega
  · intro hs
    rcases hp.eq_one_or_self_of_dvd 11 ((eleven_dvd n).2 hs) with h | h <;> omega

/-- Every tail has a survivor of every finite prime sieve. -/
def H1 : Prop := ∀ N B : ℕ, ∃ n : ℕ, N < n ∧
  ∀ p : ℕ, p ≤ B → p.Prime → ¬ p ∣ a n

/-- Each tail has a cutoff at which any first survivor is small enough for the sieve to certify primality. -/
def H2 : Prop := ∀ N : ℕ, 31 ≤ N → ∃ B : ℕ, ∀ n : ℕ, N < n →
  (∀ p : ℕ, p ≤ B → p.Prime → ¬ p ∣ a n) →
  (∀ i : ℕ, N < i → i < n → ∃ p : ℕ, p ≤ B ∧ p.Prime ∧ p ∣ a i) →
  a n < (B + 1) ^ 2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a086212.main := by
  classical
  intro h₁ h₂
  apply Set.infinite_iff_exists_gt.2
  intro bound
  let N := max bound 31
  have hN : 31 ≤ N := le_max_right _ _
  obtain ⟨B, hB⟩ := h₂ N hN
  have hex := h₁ N B
  let n := Nat.find hex
  obtain ⟨hn, hs⟩ := Nat.find_spec hex
  have hreject (i : ℕ) (hi : N < i) (hin : i < n) : ∃ p : ℕ, p ≤ B ∧ p.Prime ∧ p ∣ a i := by
    have hb := Nat.find_min hex hin
    push Not at hb
    exact hb hi
  have hsize := hB n hn hs hreject
  have hlt := hn.trans_le (a_strict.id_le n)
  have hprime : (a n).Prime := by
    by_contra hnp
    have hlarge : 1 < a n := by omega
    have hmin := Nat.minFac_sq_le_self (by omega : 0 < a n) hnp
    have hfac : (a n).minFac ≤ B := by
      have hle := Nat.le_sqrt'.2 hmin
      have hsq := Nat.sqrt_lt'.2 hsize
      omega
    exact hs _ hfac (Nat.minFac_prime (by omega)) (Nat.minFac_dvd _)
  exact ⟨a n, ⟨hprime, n, rfl⟩, lt_of_le_of_lt (le_max_left bound 31) hlt⟩

/-- The two sieve requirements are jointly equivalent to infinitude of prime outputs. -/
theorem residual_iff : (type_of% @OMA.S_oeis_a086212.main) ↔ H1 ∧ H2 := by
  classical
  constructor
  · intro h
    have htail (N B : ℕ) : ∃ n : ℕ, N < n ∧ B < a n ∧ (a n).Prime := by
      obtain ⟨p, ⟨hp, n, rfl⟩, hgt⟩ := Set.infinite_iff_exists_gt.1 h (max (a N) B)
      exact ⟨n, a_strict.lt_iff_lt.1 (lt_of_le_of_lt (le_max_left _ _) hgt),
        lt_of_le_of_lt (le_max_right _ _) hgt, hp⟩
    constructor
    · intro N B
      obtain ⟨n, hn, hbig, hp⟩ := htail N B
      refine ⟨n, hn, fun p hle hq hd => ?_⟩
      rcases hp.eq_one_or_self_of_dvd p hd with he | he
      · exact hq.ne_one he
      · omega
    · intro N hN
      have hex : ∃ n : ℕ, N < n ∧ (a n).Prime := by
        obtain ⟨n, hn, _, hp⟩ := htail N 0
        exact ⟨n, hn, hp⟩
      let r := Nat.find hex
      obtain ⟨hr, hp⟩ := Nat.find_spec hex
      let B := (a r).sqrt
      have hsurv (p : ℕ) (hle : p ≤ B) (hq : p.Prime) (hd : p ∣ a r) : False := by
        have hsmall : B < a r := Nat.sqrt_lt_self hp.one_lt
        rcases hp.eq_one_or_self_of_dvd p hd with he | he
        · exact hq.ne_one he
        · exact (not_le_of_gt hsmall) (he ▸ hle)
      refine ⟨B, fun n hn hs hi => ?_⟩
      have hge : r ≤ n := by
        by_contra! hlt
        have hnp : ¬ (a n).Prime := fun h => Nat.find_min hex hlt ⟨hn, h⟩
        have hindex : n ≤ a n := a_strict.id_le n
        have hlarge : 1 < a n := by omega
        have hmin := Nat.minFac_sq_le_self (by omega : 0 < a n) hnp
        have hle : (a n).minFac ≤ B := Nat.le_sqrt'.2 (hmin.trans (a_strict hlt).le)
        exact hs _ hle (Nat.minFac_prime (by omega)) (Nat.minFac_dvd _)
      have hle : n ≤ r := by
        by_contra! hlt
        obtain ⟨p, hqB, hq, hd⟩ := hi r hr hlt
        exact hsurv p hqB hq hd
      have he := le_antisymm hle hge
      rw [he]
      exact Nat.lt_succ_sqrt' (a r)
  · rintro ⟨h₁, h₂⟩
    exact main h₁ h₂

end OMA.R_oeis_a086212_R1
