import OMAStatements.S_oeis_a285022
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Nat.Totient

/-!
# Disproof of OEIS A285022 (Sylvester's 1883 totient sum conjecture)

Sylvester conjectured in 1883 that for all `n >= 1`,
`sum_{k=1}^n phi(k) > 3 * n^2 / pi^2`.

This is false at `n = 820`: we have `sum_{k=1}^{820} phi(k) = 204376`, while
`3 * 820^2 / pi^2 > 3 * 820^2 / 3.1416^2 > 204376`.

To verify `sumTotient 820 <= 204376` quickly in the Lean kernel, we strip prime
factors in `[2, 3, 5, 7, 11, 13, 17, 19, 23]` using exact multiplicativity of
`Nat.totient` and bound the remaining cofactor `m` via `m.totient <= m - 1`
for `m >= 2` (which is exact for all `k <= 820` since `29^2 = 841 > 820`).
We sum the bound over `[1, 821)` using a binary-tree decomposition into
power-of-two intervals (`512 + 256 + 32 + 16 + 4 = 820`) to keep kernel
recursion depth logarithmic.
-/

namespace OMA.S_oeis_a285022_Disproof

private def stripPrime (p : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, acc, m => (acc, m)
  | fuel + 1, acc, m =>
    if m % p = 0 then
      let q := m / p
      if q % p = 0 then stripPrime p fuel (acc * p) q
      else stripPrime p fuel (acc * (p - 1)) q
    else (acc, m)

private lemma stripPrime_spec (p : ℕ) (hp : p.Prime) :
    ∀ fuel acc m,
      let res := stripPrime p fuel acc m
      acc * m.totient = res.1 * res.2.totient := by
  intro fuel
  induction fuel with
  | zero => intro acc m; rfl
  | succ fuel ih =>
    intro acc m
    simp only [stripPrime]
    split_ifs with h1 h2
    · have hdvd : p ∣ m := Nat.dvd_of_mod_eq_zero h1
      have hqdvd : p ∣ m / p := Nat.dvd_of_mod_eq_zero h2
      have hmul : p * (m / p) = m := Nat.mul_div_cancel' hdvd
      rw [← ih (acc * p) (m / p)]
      have htot : m.totient = p * (m / p).totient := by
        calc m.totient = (p * (m / p)).totient := by rw [hmul]
          _ = p * (m / p).totient := Nat.totient_mul_of_prime_of_dvd hp hqdvd
      rw [htot, mul_assoc]
    · have hdvd : p ∣ m := Nat.dvd_of_mod_eq_zero h1
      have hqndvd : ¬ p ∣ m / p := by
        intro h; exact h2 (Nat.mod_eq_zero_of_dvd h)
      have hmul : p * (m / p) = m := Nat.mul_div_cancel' hdvd
      rw [← ih (acc * (p - 1)) (m / p)]
      have htot : m.totient = (p - 1) * (m / p).totient := by
        calc m.totient = (p * (m / p)).totient := by rw [hmul]
          _ = (p - 1) * (m / p).totient := Nat.totient_mul_of_prime_of_not_dvd hp hqndvd
      rw [htot, mul_assoc]
    · rfl

private def stripPrimes : List ℕ → ℕ → ℕ → ℕ × ℕ
  | [], acc, m => (acc, m)
  | p :: ps, acc, m =>
    let res := stripPrime p 10 acc m
    stripPrimes ps res.1 res.2

private lemma stripPrimes_spec :
    ∀ ps, (∀ p ∈ ps, p.Prime) → ∀ acc m,
      let res := stripPrimes ps acc m
      acc * m.totient = res.1 * res.2.totient := by
  intro ps hps
  induction ps with
  | nil => intro acc m; rfl
  | cons p ps ih =>
    intro acc m
    simp only [stripPrimes]
    have hp : p.Prime := hps p (by simp)
    have hps' : ∀ q ∈ ps, q.Prime := fun q hq => hps q (by simp [hq])
    rw [stripPrime_spec p hp 10 acc m, ih hps']

private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23]

private def totientBound (n : ℕ) : ℕ :=
  let res := stripPrimes smallPrimes 1 n
  res.1 * (if res.2 ≤ 1 then res.2 else res.2 - 1)

private lemma totient_le_totientBound (n : ℕ) : n.totient ≤ totientBound n := by
  have hps : ∀ p ∈ smallPrimes, p.Prime := by decide
  have hspec := stripPrimes_spec smallPrimes hps 1 n
  simp only [one_mul] at hspec
  simp only [totientBound]
  rw [hspec]
  apply Nat.mul_le_mul_left
  set m := (stripPrimes smallPrimes 1 n).2
  split_ifs with hm
  · exact Nat.totient_le m
  · have hlt : m.totient < m := Nat.totient_lt m (by omega)
    omega

private def sumPow2 (lo : ℕ) : ℕ → ℕ
  | 0 => totientBound lo
  | d + 1 => sumPow2 lo d + sumPow2 (lo + 2 ^ d) d

private lemma sumPow2_eq (d : ℕ) :
    ∀ lo, ∑ k ∈ Finset.Ico lo (lo + 2 ^ d), totientBound k = sumPow2 lo d := by
  induction d with
  | zero =>
    intro lo
    simp [sumPow2]
  | succ d ih =>
    intro lo
    have hsplit : lo + 2 ^ (d + 1) = (lo + 2 ^ d) + 2 ^ d := by ring
    rw [hsplit, ← Finset.sum_Ico_consecutive totientBound (Nat.le_add_right _ _) (Nat.le_add_right _ _),
      ih lo, ih (lo + 2 ^ d), sumPow2]

private lemma sumTotient_820_le : OMA.S_oeis_a285022.sumTotient 820 ≤ 204376 := by
  have hle : OMA.S_oeis_a285022.sumTotient 820 ≤ ∑ k ∈ Finset.Ico 1 821, totientBound k := by
    have hIcc : Finset.Icc 1 820 = Finset.Ico 1 821 := rfl
    rw [OMA.S_oeis_a285022.sumTotient, hIcc]
    exact Finset.sum_le_sum fun k _ => totient_le_totientBound k
  have hdecomp : ∑ k ∈ Finset.Ico 1 821, totientBound k =
      sumPow2 1 9 + sumPow2 513 8 + sumPow2 769 5 + sumPow2 801 4 + sumPow2 817 2 := by
    have h1 := sumPow2_eq 9 1
    have h2 := sumPow2_eq 8 513
    have h3 := sumPow2_eq 5 769
    have h4 := sumPow2_eq 4 801
    have h5 := sumPow2_eq 2 817
    norm_num at h1 h2 h3 h4 h5
    rw [← h1, ← h2, ← h3, ← h4, ← h5]
    rw [Finset.sum_Ico_consecutive totientBound (by omega : 1 ≤ 513) (by omega : 513 ≤ 769)]
    rw [Finset.sum_Ico_consecutive totientBound (by omega : 1 ≤ 769) (by omega : 769 ≤ 801)]
    rw [Finset.sum_Ico_consecutive totientBound (by omega : 1 ≤ 801) (by omega : 801 ≤ 817)]
    rw [Finset.sum_Ico_consecutive totientBound (by omega : 1 ≤ 817) (by omega : 817 ≤ 821)]
  have hval : sumPow2 1 9 + sumPow2 513 8 + sumPow2 769 5 + sumPow2 801 4 + sumPow2 817 2 =
      204376 := by decide
  omega

end OMA.S_oeis_a285022_Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a285022.main) := by
  intro hmain
  have h820 := hmain 820 (by norm_num)
  have hsum_real : (OMA.S_oeis_a285022.sumTotient 820 : ℝ) ≤ 204376 := by
    exact_mod_cast OMA.S_oeis_a285022_Disproof.sumTotient_820_le
  have hsum_nonneg : (0 : ℝ) ≤ (OMA.S_oeis_a285022.sumTotient 820 : ℝ) := Nat.cast_nonneg _
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hpi_sq_pos : (0 : ℝ) < Real.pi ^ 2 := by positivity
  have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
  have hpi_sq_lt : Real.pi ^ 2 < (3.1416 : ℝ) ^ 2 := by nlinarith
  have hgt : 3 * (820 : ℝ) ^ 2 < (OMA.S_oeis_a285022.sumTotient 820 : ℝ) * Real.pi ^ 2 :=
    (div_lt_iff₀ hpi_sq_pos).mp h820
  nlinarith
