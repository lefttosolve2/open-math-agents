import OMAReductions.R_Erdos396_erdos_396_R45
import Mathlib

/-!
# De Polignac floor sums for the central binomial and a falling factorial

The two factorization formulas are Legendre's formula applied to `(2 n)!` and to
`n! = (n - (k + 1))! · n.descFactorial (k + 1)`.  The only pointwise inputs are the two
floor identities proved below: writing `n = q · (n / q) + n % q` gives
`(2 n) / q = 2 · (n / q) + ε` with `ε ∈ {0,1}` according as `q ≤ 2 · (n % q)`, and a
window shorter than `q` changes the quotient by at most one.
-/

namespace OMA

open Nat

namespace S396R45

theorem floor_indicator (n q : ℕ) (hq : 0 < q) :
    (2 * n) / q - 2 * (n / q) = (if q ≤ 2 * (n % q) then 1 else 0) := by
  have hdiv : q * (n / q) + n % q = n := Nat.div_add_mod n q
  have hmod : n % q < q := Nat.mod_lt n hq
  by_cases h : q ≤ 2 * (n % q)
  · have hquot : (2 * n) / q = 2 * (n / q) + 1 := by
      apply Nat.div_eq_of_lt_le
      · nlinarith
      · nlinarith
    rw [hquot, if_pos h]
    omega
  · have hquot : (2 * n) / q = 2 * (n / q) := by
      apply Nat.div_eq_of_lt_le
      · nlinarith [Nat.mul_div_le n q]
      · nlinarith
    rw [hquot, if_neg h]
    omega

theorem jump_bound (k n q : ℕ) (hkn : k < n) (hq : 0 < q) (hkq : k + 1 < q) :
    n / q - (n - (k + 1)) / q ≤ 1 := by
  have hle : k + 1 ≤ n := by omega
  have hnm : n - (k + 1) + (k + 1) = n := Nat.sub_add_cancel hle
  have hdiv : q * ((n - (k + 1)) / q) + (n - (k + 1)) % q = n - (k + 1) :=
    Nat.div_add_mod (n - (k + 1)) q
  have hmod : (n - (k + 1)) % q < q := Nat.mod_lt _ hq
  have hlt : n / q < (n - (k + 1)) / q + 2 := by
    rw [Nat.div_lt_iff_lt_mul hq]
    nlinarith
  omega

theorem central_sum (n p : ℕ) (hp : p.Prime) :
    (n.centralBinom).factorization p =
      ∑ j ∈ Finset.Ico 1 (Nat.log p (2 * n) + 1), ((2 * n) / p ^ j - 2 * (n / p ^ j)) := by
  rw [Nat.centralBinom, Nat.factorization_choose hp (by omega) (Nat.lt_succ_self _)]
  rw [show 2 * n - n = n by omega]
  rw [Finset.card_filter]
  apply Finset.sum_congr rfl
  intro j _
  have hcond : n % p ^ j + n % p ^ j = 2 * (n % p ^ j) := by ring
  rw [hcond]
  exact (floor_indicator n (p ^ j) (pow_pos hp.pos j)).symm

theorem desc_sum (k n : ℕ) (hkn : k < n) (p : ℕ) (hp : p.Prime) :
    (n.descFactorial (k + 1)).factorization p =
      ∑ j ∈ Finset.Ico 1 (Nat.log p (2 * n) + 1), (n / p ^ j - (n - (k + 1)) / p ^ j) := by
  have hkn1 : k + 1 ≤ n := by omega
  have hcle : n - (k + 1) ≤ n := by omega
  have hsplit : n.descFactorial (k + 1) * ((n - (k + 1))!) = (n)! := by
    rw [mul_comm]
    exact Nat.factorial_mul_descFactorial hkn1
  have hdesc0 : n.descFactorial (k + 1) ≠ 0 := by
    have hpos : 0 < n.descFactorial (k + 1) := Nat.descFactorial_pos.mpr hkn1
    omega
  have hf0 : ((n - (k + 1))!) ≠ 0 := Nat.factorial_ne_zero _
  have hlog : Nat.log p n < Nat.log p (2 * n) + 1 := by
    have := Nat.log_mono_right (b := p) (n := n) (m := 2 * n) (by omega)
    omega
  have hlog2 : Nat.log p (n - (k + 1)) < Nat.log p (2 * n) + 1 := by
    have h1 := Nat.log_mono_right (b := p) (n := n - (k + 1)) (m := n) hcle
    omega
  have hmul : (n.descFactorial (k + 1)).factorization p + ((n - (k + 1))!).factorization p
      = ((n)!).factorization p := by
    have h := Nat.factorization_mul (a := n.descFactorial (k + 1)) (b := ((n - (k + 1))!))
      hdesc0 hf0
    have h2 : (n.descFactorial (k + 1) * ((n - (k + 1))!)).factorization p
        = (n.descFactorial (k + 1)).factorization p + ((n - (k + 1))!).factorization p := by
      rw [h]; rfl
    rw [hsplit] at h2
    omega
  rw [Nat.factorization_factorial hp hlog, Nat.factorization_factorial hp hlog2] at hmul
  have hsum : ∑ j ∈ Finset.Ico 1 (Nat.log p (2 * n) + 1), n / p ^ j
      = (∑ j ∈ Finset.Ico 1 (Nat.log p (2 * n) + 1), (n - (k + 1)) / p ^ j)
        + ∑ j ∈ Finset.Ico 1 (Nat.log p (2 * n) + 1),
            (n / p ^ j - (n - (k + 1)) / p ^ j) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    have hdiv : (n - (k + 1)) / p ^ j ≤ n / p ^ j := Nat.div_le_div_right hcle
    omega
  omega

theorem divisibility (k n : ℕ) (hkn : k < n) :
    (n.descFactorial (k + 1) ∣ n.centralBinom ↔
      ∀ p : ℕ, p.Prime → p ∣ n.descFactorial (k + 1) →
        (∑ j ∈ Finset.Ico 1 (Nat.log p (2 * n) + 1),
            (n / p ^ j - (n - (k + 1)) / p ^ j)) ≤
          ∑ j ∈ Finset.Ico 1 (Nat.log p (2 * n) + 1),
            ((2 * n) / p ^ j - 2 * (n / p ^ j))) := by
  have hkn1 : k + 1 ≤ n := by omega
  have hdesc0 : n.descFactorial (k + 1) ≠ 0 := by
    have hpos : 0 < n.descFactorial (k + 1) := Nat.descFactorial_pos.mpr hkn1
    omega
  have hc0 : n.centralBinom ≠ 0 := by
    have hpos : 0 < n.centralBinom := by
      rw [Nat.centralBinom]
      exact Nat.choose_pos (by omega)
    omega
  rw [← Nat.factorization_le_iff_dvd hdesc0 hc0]
  constructor
  · intro h p hp _
    have hle := Pi.le_def.mp h p
    rw [← desc_sum k n hkn p hp, ← central_sum n p hp]
    exact hle
  · intro h p
    by_cases hp : p.Prime
    · by_cases hpd : p ∣ n.descFactorial (k + 1)
      · have hle := h p hp hpd
        rw [← desc_sum k n hkn p hp, ← central_sum n p hp] at hle
        exact hle
      · rw [Nat.factorization_eq_zero_of_not_dvd hpd]
        exact Nat.zero_le _
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
      exact Nat.zero_le _

end S396R45

end OMA

/-- Step `Erdos396.erdos_396.R45.H1`. -/
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R45.H1 := by
  constructor
  · intro p k n hp hkn
    refine ⟨?_, OMA.S396R45.central_sum n p hp, OMA.S396R45.desc_sum k n hkn p hp⟩
    intro j _
    exact ⟨OMA.S396R45.floor_indicator n (p ^ j) (pow_pos hp.pos j),
      fun hkq => OMA.S396R45.jump_bound k n (p ^ j) hkn (pow_pos hp.pos j) hkq⟩
  · intro k n hkn
    exact OMA.S396R45.divisibility k n hkn