import OMAReductions.R_Erdos396_erdos_396_R45
import Mathlib

/-!
# Step Erdos396.erdos_396.R45.H1

`H1` of reduction `Erdos396.erdos_396.R45` (De Polignac's 1849 floor-sum representation, exact binary
step bounds, and the floor-sum divisibility equivalence) is proved here in one piece.

Structure (all declarations reproduced in full in this file):

* **Binary step bounds** (`OMA.R45A.step_ind`, `OMA.R45A.window_le`): the carry indicator
  `(2n)/q - 2(n/q) = [q ≤ 2(n % q)]` for `q = p^j`, `j ≥ 1`, and the window jump ceiling
  `k+1 < q → n/q - (n-(k+1))/q ≤ 1`.
* **De Polignac central-binomial floor sum** (`OMA.R45B.central_sum`):
  `v_p(C(2n,n)) = ∑_{j∈Ico 1 (log_p(2n)+1)} ((2n)/p^j - 2(n/p^j))`.
* **De Polignac falling-factorial window-jump sum** (`OMA.R_Erdos396_erdos_396_R45.desc_sum`):
  `v_p((n)_{k+1}) = ∑_{j} (n/p^j - (n-(k+1))/p^j)`.
* **Floor-sum divisibility equivalence** (`OMA.R45D.dvd_iff_sums`), consuming the two floor sums.

The final declaration `OMA.solution` has the `H1` type verbatim.
-/

/-
Part A of `Erdos396.erdos_396.R45.H1`: the two elementary division lemmas of the first conjunct
(the part with no factorials).  Self-contained: no imports beyond Mathlib's Nat division API.

  A1 `step_ind`   : (2*n)/p^j - 2*(n/p^j) = if p^j ≤ 2*(n % p^j) then 1 else 0   (j ≥ 1)
  A2 `window_le`  : n/p^j - (n - (k+1))/p^j ≤ 1                                   (k+1 < p^j)
-/


namespace OMA.R45A

/-! ### Auxiliary division lemmas -/

/-- Decomposition of a doubled quotient: `(2n)/q = 2*(n/q) + (2*(n%q))/q`. -/
lemma two_mul_div (q n : ℕ) (hq : 0 < q) :
    2 * n / q = 2 * (n / q) + 2 * (n % q) / q := by
  have hm : 2 * n = 2 * (n % q) + (2 * (n / q)) * q := by
    nlinarith [Nat.div_add_mod n q]
  calc 2 * n / q = (2 * (n % q) + (2 * (n / q)) * q) / q := by rw [hm]
    _ = 2 * (n % q) / q + 2 * (n / q) := by
      rw [mul_comm (2 * (n / q)) q, Nat.add_mul_div_left _ _ hq]
    _ = 2 * (n / q) + 2 * (n % q) / q := by ring

/-- The doubled remainder quotient is the indicator of `q ≤ 2*(n%q)` (binary because
`2*(n%q) < 2*q`). -/
lemma two_mul_mod_div (q n : ℕ) (hq : 0 < q) (hn : n % q < q) :
    2 * (n % q) / q = if q ≤ 2 * (n % q) then 1 else 0 := by
  by_cases h : q ≤ 2 * (n % q)
  · rw [if_pos h]
    have hlt : 2 * (n % q) - q < q := by omega
    have he : 2 * (n % q) = (2 * (n % q) - q) + q * 1 := by omega
    rw [he, Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt hlt]
  · rw [if_neg h]
    exact Nat.div_eq_of_lt (by omega)

/-- Adding `c < q` to a dividend raises its quotient by at most one. -/
lemma div_add_le_succ (q m c : ℕ) (hq : 0 < q) (hc : c < q) :
    (m + c) / q ≤ m / q + 1 := by
  have hm : m + c = q * (m / q) + (m % q + c) := by
    nlinarith [Nat.div_add_mod m q]
  rw [hm, Nat.mul_add_div hq]
  have h1 : (m % q + c) / q ≤ 1 := by
    have h2 : (m % q + c) / q < 2 := by
      rw [Nat.div_lt_iff_lt_mul hq]
      have := Nat.mod_lt m hq
      omega
    omega
  omega

/-- Shrinking the dividend by fewer than `q` decreases the quotient by at most one. -/
lemma div_sub_div_le_one (q n m : ℕ) (hq : 0 < q) (hmn : m ≤ n) (hc : n - m < q) :
    n / q - m / q ≤ 1 := by
  have hn : n = m + (n - m) := by omega
  rw [hn]
  have h := div_add_le_succ q m (n - m) hq hc
  omega

/-! ### Part A lemmas -/

/-- **A1** (De Polignac binary step): the per-scale floor difference of the central binomial
coefficient is the indicator of `p^j ≤ 2*(n % p^j)`. -/
lemma step_ind (p n j : ℕ) (hp : p.Prime) (hj : 1 ≤ j) :
    (2 * n) / p ^ j - 2 * (n / p ^ j) = (if p ^ j ≤ 2 * (n % p ^ j) then 1 else 0) := by
  have hq : 0 < p ^ j := pow_pos hp.pos j
  rw [two_mul_div (p ^ j) n hq, two_mul_mod_div (p ^ j) n hq (Nat.mod_lt n hq)]
  omega

/-- **A2** (window jump ceiling): over a window of length `k+1 < p^j` the quotient of `n`
and of `n - (k+1)` differ by at most one. -/
lemma window_le (p n k j : ℕ) (hp : p.Prime) (hj : 1 ≤ j) (h : k + 1 < p ^ j) :
    n / p ^ j - (n - (k + 1)) / p ^ j ≤ 1 := by
  have hq : 0 < p ^ j := pow_pos hp.pos j
  refine div_sub_div_le_one (p ^ j) n (n - (k + 1)) hq (Nat.sub_le n (k + 1)) ?_
  omega

/-! ### Statement check (A1 and A2 instantiated) -/

example : (2 * 7) / 2 ^ 2 - 2 * (7 / 2 ^ 2) =
    (if 2 ^ 2 ≤ 2 * (7 % 2 ^ 2) then 1 else 0) :=
  step_ind 2 7 2 (by decide) (by norm_num)

example : (2 * 12) / 5 ^ 1 - 2 * (12 / 5 ^ 1) =
    (if 5 ^ 1 ≤ 2 * (12 % 5 ^ 1) then 1 else 0) :=
  step_ind 5 12 1 (by decide) (by norm_num)

example : 10 / 3 - (10 - 2) / 3 ≤ 1 := window_le 3 10 1 1 (by decide) (by norm_num) (by norm_num)

example : 10 / 3 - (10 - 2) / 3 ≤ 1 := by decide

end OMA.R45A


/-!
# R45.H1 part B: the De Polignac central-binomial floor-sum identity

For every prime `p` and `k < n`,

  `(n.centralBinom).factorization p
     = ∑ j ∈ Ico 1 (Nat.log p (2 * n) + 1), ((2 * n) / p ^ j - 2 * (n / p ^ j))`.

This is the classical De Polignac/Kummer floor-difference formula for the exponent of `p` in the
central binomial coefficient: `v_p(C(2n,n)) = ∑_{j≥1} (⌊2n/p^j⌋ - 2⌊n/p^j⌋)`, each summand being
the number of carries (`0` or `1`) when adding `n` and `n` in base `p`.

The proof combines the exact factorial formula (`Nat.factorization_factorial`) with
`Nat.choose_mul_factorial_mul_factorial`, then uses the pointwise inequality
`2 * (n / p ^ j) ≤ (2 * n) / p ^ j` to split the difference sum.
-/

namespace OMA.R45B

open Finset

-- `k < n` is part of H1's binder shape; it is unused in this identity.

/-- Pointwise floor inequality: `2 * ⌊n/d⌋ ≤ ⌊2n/d⌋`. -/
lemma two_mul_div_le (n d : ℕ) : 2 * (n / d) ≤ (2 * n) / d := by
  rcases Nat.eq_zero_or_pos d with hd | hd
  · simp [hd]
  · rw [Nat.le_div_iff_mul_le hd, Nat.mul_assoc]
    exact Nat.mul_le_mul_left 2 (Nat.div_mul_le_self n d)

/-- De Polignac's floor-sum identity for the central binomial coefficient. -/
theorem central_sum (p k n : ℕ) (hp : p.Prime) (hkn : k < n) :
    (n.centralBinom).factorization p =
      ∑ j ∈ Finset.Ico 1 (Nat.log p (2 * n) + 1), ((2 * n) / p ^ j - 2 * (n / p ^ j)) := by
  set b := Nat.log p (2 * n) + 1 with hb
  have hlt2 : Nat.log p (2 * n) < b := by omega
  have hn2 : n ≤ 2 * n := by omega
  have hltn : Nat.log p n < b := lt_of_le_of_lt (Nat.log_mono_right hn2) hlt2
  -- factorization of `(2n)! = C(2n,n) * n! * n!`
  have hkey : (2 * n).choose n * n.factorial * (2 * n - n).factorial = (2 * n).factorial :=
    Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
  have hsub : 2 * n - n = n := by omega
  have hmain : ((2 * n).factorial).factorization p =
      (n.centralBinom).factorization p +
        ((n.factorial).factorization p + (n.factorial).factorization p) := by
    rw [← hkey, hsub, ← Nat.centralBinom_eq_two_mul_choose]
    rw [Nat.factorization_mul
      (Nat.mul_ne_zero (Nat.centralBinom_ne_zero n) (Nat.factorial_ne_zero n)) (Nat.factorial_ne_zero n)]
    rw [Nat.factorization_mul (Nat.centralBinom_ne_zero n) (Nat.factorial_ne_zero n)]
    simp only [Finsupp.coe_add, Pi.add_apply]
    omega
  rw [Nat.factorization_factorial hp hlt2, Nat.factorization_factorial hp hltn] at hmain
  -- split the difference sum
  have hSU : (∑ j ∈ Ico 1 b, (2 * n) / p ^ j) =
      2 * (∑ j ∈ Ico 1 b, n / p ^ j) +
        ∑ j ∈ Ico 1 b, ((2 * n) / p ^ j - 2 * (n / p ^ j)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := two_mul_div_le n (p ^ j)
    omega
  omega

end OMA.R45B

/-
Parts C and D of `Erdos396.erdos_396.R45.H1`.

* **C** (`desc_sum`): De Polignac falling-factorial window-jump sum
  `(n.descFactorial (k + 1)).factorization p
     = ∑ j ∈ Ico 1 (Nat.log p (2n) + 1), (n / p^j - (n - (k+1)) / p^j)`.

* **D** (`dvd_iff_sums`): the exact floor-sum divisibility equivalence, stated relative to the
  part-B identity for `(n.centralBinom).factorization p`, which is supplied here as the hypothesis
  `hB`.  Part B is proved in this file, and `dvd_iff_sums'` is the same statement with that
  hypothesis discharged by `central_sum`.

Kernel-checked with no extra axioms beyond `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace OMA.R_Erdos396_erdos_396_R45

open Finset
open scoped BigOperators

/-- **C. De Polignac falling-factorial window-jump sum.**

`v_p(n.descFactorial (k+1))` equals the number of pairs `(j, m)` with `1 ≤ j`, `p^j ∣ m` and
`n - k ≤ m ≤ n`, computed as the difference of the two Legendre floor sums. -/
theorem desc_sum (p k n : ℕ) (hp : p.Prime) (hkn : k < n) :
    (n.descFactorial (k + 1)).factorization p =
      ∑ j ∈ Finset.Ico 1 (Nat.log p (2 * n) + 1), (n / p ^ j - (n - (k + 1)) / p ^ j) := by
  have hle : k + 1 ≤ n := hkn
  have hdesc : n.descFactorial (k + 1) ≠ 0 := (Nat.descFactorial_pos.mpr hle).ne'
  -- `(n - (k+1))! * n.descFactorial (k+1) = n!`
  have hmul : (n.factorial).factorization
      = ((n - (k + 1)).factorial).factorization
        + (n.descFactorial (k + 1)).factorization := by
    have h := Nat.factorization_mul (a := (n - (k + 1)).factorial)
      (b := n.descFactorial (k + 1)) (Nat.factorial_ne_zero _) hdesc
    rwa [Nat.factorial_mul_descFactorial hle] at h
  have hb1 : Nat.log p n < Nat.log p (2 * n) + 1 :=
    Nat.lt_succ_of_le (Nat.log_mono_right (b := p) (by omega))
  have hb2 : Nat.log p (n - (k + 1)) < Nat.log p (2 * n) + 1 :=
    Nat.lt_succ_of_le (Nat.log_mono_right (b := p) (by omega))
  have hmulp : (n.factorial).factorization p
      = ((n - (k + 1)).factorial).factorization p
        + (n.descFactorial (k + 1)).factorization p := by
    simpa using congrArg (fun f : ℕ →₀ ℕ => f p) hmul
  rw [Nat.factorization_factorial hp hb1, Nat.factorization_factorial hp hb2] at hmulp
  have hkey : (n.descFactorial (k + 1)).factorization p
      = (∑ j ∈ Finset.Ico 1 (Nat.log p (2 * n) + 1), n / p ^ j)
        - ∑ j ∈ Finset.Ico 1 (Nat.log p (2 * n) + 1), (n - (k + 1)) / p ^ j := by
    omega
  rw [hkey, ← Finset.sum_tsub_distrib (s := Finset.Ico 1 (Nat.log p (2 * n) + 1))
    (f := fun j => n / p ^ j) (g := fun j => (n - (k + 1)) / p ^ j)
    (fun x _ => Nat.div_le_div_right (by omega))]

/-- The central-binomial floor sum (part B of `H1`), proved in this file so that part D below is
self-contained. -/
theorem central_sum (p n : ℕ) (hp : p.Prime) :
    (n.centralBinom).factorization p =
      ∑ j ∈ Finset.Ico 1 (Nat.log p (2 * n) + 1), ((2 * n) / p ^ j - 2 * (n / p ^ j)) := by
  rw [Nat.centralBinom_eq_two_mul_choose]
  have hsub : 2 * n - n = n := by omega
  have hfac : (2 * n).choose n * n.factorial * n.factorial = (2 * n).factorial := by
    simpa [hsub] using Nat.choose_mul_factorial_mul_factorial (n := 2 * n) (k := n) (by omega)
  have hch : ((2 * n).choose n) ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hmul : ((2 * n).factorial).factorization
      = ((2 * n).choose n).factorization + (n.factorial).factorization
        + (n.factorial).factorization := by
    have h1 := Nat.factorization_mul (a := (2 * n).choose n * n.factorial) (b := n.factorial)
      (mul_ne_zero hch (Nat.factorial_ne_zero n)) (Nat.factorial_ne_zero n)
    have h2 := Nat.factorization_mul (a := (2 * n).choose n) (b := n.factorial)
      hch (Nat.factorial_ne_zero n)
    rw [← hfac, h1, h2]
  have hb0 : Nat.log p (2 * n) < Nat.log p (2 * n) + 1 := Nat.lt_succ_self _
  have hb2 : Nat.log p n < Nat.log p (2 * n) + 1 :=
    Nat.lt_succ_of_le (Nat.log_mono_right (b := p) (by omega))
  have hmulp : ((2 * n).factorial).factorization p
      = ((2 * n).choose n).factorization p + (n.factorial).factorization p
        + (n.factorial).factorization p := by
    simpa using congrArg (fun f : ℕ →₀ ℕ => f p) hmul
  rw [Nat.factorization_factorial hp hb0, Nat.factorization_factorial hp hb2] at hmulp
  have hkey : ((2 * n).choose n).factorization p
      = (∑ j ∈ Finset.Ico 1 (Nat.log p (2 * n) + 1), (2 * n) / p ^ j)
        - ((∑ j ∈ Finset.Ico 1 (Nat.log p (2 * n) + 1), n / p ^ j)
            + ∑ j ∈ Finset.Ico 1 (Nat.log p (2 * n) + 1), n / p ^ j) := by
    omega
  rw [hkey]
  have h2 : (∑ j ∈ Finset.Ico 1 (Nat.log p (2 * n) + 1), n / p ^ j)
        + ∑ j ∈ Finset.Ico 1 (Nat.log p (2 * n) + 1), n / p ^ j
      = ∑ j ∈ Finset.Ico 1 (Nat.log p (2 * n) + 1), 2 * (n / p ^ j) := by
    rw [← Finset.mul_sum]
    ring
  rw [h2, ← Finset.sum_tsub_distrib (s := Finset.Ico 1 (Nat.log p (2 * n) + 1))
    (f := fun j => (2 * n) / p ^ j) (g := fun j => 2 * (n / p ^ j))
    (fun j _ => by
      rw [Nat.le_div_iff_mul_le (pow_pos hp.pos j)]
      have h := Nat.div_mul_le_self n (p ^ j)
      calc 2 * (n / p ^ j) * p ^ j = 2 * ((n / p ^ j) * p ^ j) := by ring
        _ ≤ 2 * n := by omega)]

/-- **D. Exact floor-sum divisibility equivalence**, relative to the part-B identity `hB`. -/
theorem dvd_iff_sums (k n : ℕ) (hkn : k < n)
    (hB : ∀ p : ℕ, p.Prime → (n.centralBinom).factorization p =
      ∑ j ∈ Finset.Ico 1 (Nat.log p (2 * n) + 1), ((2 * n) / p ^ j - 2 * (n / p ^ j))) :
    (n.descFactorial (k + 1) ∣ n.centralBinom ↔
      ∀ p : ℕ, p.Prime → p ∣ n.descFactorial (k + 1) →
        ∑ j ∈ Finset.Ico 1 (Nat.log p (2 * n) + 1),
            (n / p ^ j - (n - (k + 1)) / p ^ j) ≤
          ∑ j ∈ Finset.Ico 1 (Nat.log p (2 * n) + 1),
            ((2 * n) / p ^ j - 2 * (n / p ^ j))) := by
  have hle : k + 1 ≤ n := hkn
  have hdesc : n.descFactorial (k + 1) ≠ 0 := (Nat.descFactorial_pos.mpr hle).ne'
  constructor
  · intro hdvd p hp _
    have hfac : (n.descFactorial (k + 1)).factorization ≤ (n.centralBinom).factorization :=
      (Nat.factorization_le_iff_dvd hdesc (Nat.centralBinom_ne_zero n)).mpr hdvd
    have hpt := Finsupp.le_def.mp hfac p
    rwa [desc_sum p k n hp hkn, hB p hp] at hpt
  · intro H
    refine (Nat.factorization_le_iff_dvd hdesc (Nat.centralBinom_ne_zero n)).mp ?_
    rw [Finsupp.le_def]
    intro p
    by_cases hp : p.Prime
    · by_cases hpd : p ∣ n.descFactorial (k + 1)
      · have hpt := H p hp hpd
        rwa [desc_sum p k n hp hkn, hB p hp]
      · rw [Nat.factorization_eq_zero_of_not_dvd hpd]
        exact Nat.zero_le _
    · rw [Nat.factorization_eq_zero_of_not_prime (n.descFactorial (k + 1)) hp,
        Nat.factorization_eq_zero_of_not_prime (n.centralBinom) hp]

/-- **D (self-contained).** The same equivalence with the part-B identity discharged. -/
theorem dvd_iff_sums' (k n : ℕ) (hkn : k < n) :
    (n.descFactorial (k + 1) ∣ n.centralBinom ↔
      ∀ p : ℕ, p.Prime → p ∣ n.descFactorial (k + 1) →
        ∑ j ∈ Finset.Ico 1 (Nat.log p (2 * n) + 1),
            (n / p ^ j - (n - (k + 1)) / p ^ j) ≤
          ∑ j ∈ Finset.Ico 1 (Nat.log p (2 * n) + 1),
            ((2 * n) / p ^ j - 2 * (n / p ^ j))) :=
  dvd_iff_sums k n hkn (fun p hp => central_sum p n hp)

end OMA.R_Erdos396_erdos_396_R45


namespace OMA.R45D

open Finset

/-- Part D of `Erdos396.erdos_396.R45.H1`: the floor-sum divisibility equivalence, given the two
De Polignac floor-sum identities `central_sum` (part B) and `desc_sum` (part C). -/
theorem dvd_iff_sums
    (central_sum : ∀ (p k n : ℕ), p.Prime → k < n →
      (n.centralBinom).factorization p =
        ∑ j ∈ Finset.Ico 1 (Nat.log p (2 * n) + 1), ((2 * n) / p ^ j - 2 * (n / p ^ j)))
    (desc_sum : ∀ (p k n : ℕ), p.Prime → k < n →
      (n.descFactorial (k + 1)).factorization p =
        ∑ j ∈ Finset.Ico 1 (Nat.log p (2 * n) + 1), (n / p ^ j - (n - (k + 1)) / p ^ j))
    (k n : ℕ) (hkn : k < n) :
    (n.descFactorial (k + 1) ∣ n.centralBinom ↔
      ∀ p : ℕ, p.Prime → p ∣ n.descFactorial (k + 1) →
        ∑ j ∈ Finset.Ico 1 (Nat.log p (2 * n) + 1), (n / p ^ j - (n - (k + 1)) / p ^ j) ≤
          ∑ j ∈ Finset.Ico 1 (Nat.log p (2 * n) + 1), ((2 * n) / p ^ j - 2 * (n / p ^ j))) := by
  have hD0 : n.descFactorial (k + 1) ≠ 0 := (Nat.descFactorial_pos.mpr (by omega)).ne'
  have hC0 : n.centralBinom ≠ 0 := Nat.centralBinom_ne_zero n
  constructor
  · intro hd p hp hpd
    have hle : (n.descFactorial (k + 1)).factorization p ≤ (n.centralBinom).factorization p :=
      (Nat.factorization_le_iff_dvd hD0 hC0).mpr hd p
    rw [desc_sum p k n hp hkn, central_sum p k n hp hkn] at hle
    exact hle
  · intro h
    refine (Nat.factorization_le_iff_dvd hD0 hC0).mp (fun p => ?_)
    by_cases hp : p.Prime
    · by_cases hpd : p ∣ n.descFactorial (k + 1)
      · rw [desc_sum p k n hp hkn, central_sum p k n hp hkn]
        exact h p hp hpd
      · rw [Nat.factorization_eq_zero_of_not_dvd hpd]
        exact Nat.zero_le _
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
      exact Nat.zero_le _

end OMA.R45D

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R45.H1 := by
  refine ⟨?_, ?_⟩
  · intro p k n hp hkn
    exact ⟨fun j hj => ⟨OMA.R45A.step_ind p n j hp hj, fun h => OMA.R45A.window_le p n k j hp hj h⟩,
      OMA.R45B.central_sum p k n hp hkn,
      OMA.R_Erdos396_erdos_396_R45.desc_sum p k n hp hkn⟩
  · intro k n hkn
    exact OMA.R45D.dvd_iff_sums (fun p k n hp hkn => OMA.R45B.central_sum p k n hp hkn)
      (fun p k n hp hkn => OMA.R_Erdos396_erdos_396_R45.desc_sum p k n hp hkn) k n hkn
