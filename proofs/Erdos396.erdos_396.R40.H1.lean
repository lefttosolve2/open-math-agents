import OMAReductions.R_Erdos396_erdos_396_R40
import Mathlib

/-!
# Remainder-drop carries and doubling carries

Kummer's theorem writes `v_p (n.choose (k+1))` as the number of subtraction borrows
`n % p^j < (k+1) % p^j`, and `v_p (n.centralBinom)` as the number of doubling carries
`p^j ≤ 2 * (n % p^j)`.  The borrow equivalence is the division algorithm applied to
`n = (k+1) + (n - (k+1))`.

For `p ≥ 2 * (k+1)` the two carry sets are disjoint: a borrow gives
`n % p^j < k+1`, while a doubling carry gives `p^j ≤ 2 * (n % p^j)`, impossible since
`2 * (k+1) ≤ p^j`.  Both sets sit in `Ico 1 (log p (2n)+1)`, so their cardinalities add to at
most `log p (2n)`.  Since `v_p (k+1)! = 0` in this range, the falling factorial has the same
valuation as the binomial coefficient, which is the form needed by the step.
-/

namespace OMA

open Nat

namespace S396R40

theorem borrow_iff (n a q : ℕ) (ha : a ≤ n) (hq : 0 < q) :
    q ≤ a % q + (n - a) % q ↔ n % q < a % q := by
  have hna : n - a + a = n := Nat.sub_add_cancel ha
  have hdiva : q * (a / q) + a % q = a := Nat.div_add_mod a q
  have hdivb : q * ((n - a) / q) + (n - a) % q = n - a := Nat.div_add_mod (n - a) q
  have hdivn : q * (n / q) + n % q = n := Nat.div_add_mod n q
  have hmoda : a % q < q := Nat.mod_lt a hq
  have hmodb : (n - a) % q < q := Nat.mod_lt (n - a) hq
  have hmodn : n % q < q := Nat.mod_lt n hq
  by_cases h : q ≤ a % q + (n - a) % q
  · have hquot : n / q = a / q + (n - a) / q + 1 := by
      apply Nat.div_eq_of_lt_le
      · nlinarith
      · nlinarith
    have heq : n % q + q = a % q + (n - a) % q := by
      rw [hquot] at hdivn
      nlinarith
    constructor
    · intro _
      omega
    · intro _
      exact h
  · have hquot : n / q = a / q + (n - a) / q := by
      apply Nat.div_eq_of_lt_le
      · nlinarith [Nat.mul_div_le a q, Nat.mul_div_le (n - a) q]
      · nlinarith
    have heq : n % q = a % q + (n - a) % q := by
      rw [hquot] at hdivn
      nlinarith
    constructor
    · intro hc
      exact (h hc).elim
    · intro hlt
      omega

theorem choose_formula (k n p : ℕ) (hp : p.Prime) (hkn : k < n) :
    (n.choose (k + 1)).factorization p =
      ((Finset.Ico 1 (Nat.log p (2 * n) + 1)).filter
        (fun j => n % p ^ j < (k + 1) % p ^ j)).card := by
  have hkn1 : k + 1 ≤ n := by omega
  have hlog : Nat.log p n < Nat.log p (2 * n) + 1 := by
    have h := Nat.log_mono_right (b := p) (n := n) (m := 2 * n) (by omega)
    omega
  rw [Nat.factorization_choose (b := Nat.log p (2 * n) + 1) hp hkn1 hlog]
  congr 1
  apply Finset.filter_congr
  intro j _
  exact borrow_iff n (k + 1) (p ^ j) hkn1 (pow_pos hp.pos j)

theorem choose_formula_high (k n p : ℕ) (hp : p.Prime) (hkn : k < n)
    (hpge : 2 * (k + 1) ≤ p) :
    (n.choose (k + 1)).factorization p =
      ((Finset.Ico 1 (Nat.log p (2 * n) + 1)).filter
        (fun j => n % p ^ j < k + 1)).card := by
  rw [choose_formula k n p hp hkn]
  congr 1
  apply Finset.filter_congr
  intro j hj
  have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
  have hpj : p ≤ p ^ j := by
    simpa using Nat.pow_le_pow_right hp.pos hj1
  have hklt : k + 1 < p ^ j := by omega
  rw [Nat.mod_eq_of_lt hklt]

theorem central_carries (n p : ℕ) (hp : p.Prime) :
    (n.centralBinom).factorization p =
      ((Finset.Ico 1 (Nat.log p (2 * n) + 1)).filter
        (fun j => p ^ j ≤ 2 * (n % p ^ j))).card := by
  rw [Nat.centralBinom, Nat.factorization_choose hp (by omega) (Nat.lt_succ_self _)]
  congr 1
  apply Finset.filter_congr
  intro j _
  have h2n : 2 * n - n = n := by omega
  rw [h2n]
  omega

theorem desc_eq_choose_fact (k n p : ℕ) (hp : p.Prime) (hkn : k < n)
    (hpge : 2 * (k + 1) ≤ p) :
    (n.descFactorial (k + 1)).factorization p = (n.choose (k + 1)).factorization p := by
  have hkn1 : k + 1 ≤ n := by omega
  have hfact : ((k + 1)!).factorization p = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    have hle : p ≤ k + 1 := (Nat.Prime.dvd_factorial hp).mp hd
    omega
  rw [Nat.descFactorial_eq_factorial_mul_choose,
    Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.choose_ne_zero hkn1)]
  simp only [Finsupp.add_apply, hfact, zero_add]

theorem disjoint_AB (k n p : ℕ) (hp : p.Prime) (hkn : k < n)
    (hpge : 2 * (k + 1) ≤ p) :
    Disjoint
      ((Finset.Ico 1 (Nat.log p (2 * n) + 1)).filter
        (fun j => n % p ^ j < (k + 1) % p ^ j))
      ((Finset.Ico 1 (Nat.log p (2 * n) + 1)).filter
        (fun j => p ^ j ≤ 2 * (n % p ^ j))) := by
  rw [Finset.disjoint_left]
  intro j hjA hjB
  simp only [Finset.mem_filter, Finset.mem_Ico] at hjA hjB
  have hj1 : 1 ≤ j := hjA.1.1
  have hA : n % p ^ j < (k + 1) % p ^ j := hjA.2
  have hB : p ^ j ≤ 2 * (n % p ^ j) := hjB.2
  have hq : 2 * (k + 1) ≤ p ^ j := by
    calc
      2 * (k + 1) ≤ p := hpge
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ j := Nat.pow_le_pow_right hp.pos hj1
  have hklt : k + 1 < p ^ j := by omega
  rw [Nat.mod_eq_of_lt hklt] at hA
  omega

theorem sum_bound (k n p : ℕ) (hp : p.Prime) (hkn : k < n)
    (hpge : 2 * (k + 1) ≤ p) :
    (n.descFactorial (k + 1)).factorization p + (n.centralBinom).factorization p
      ≤ Nat.log p (2 * n) := by
  rw [desc_eq_choose_fact k n p hp hkn hpge, choose_formula k n p hp hkn,
    central_carries n p hp]
  have hdisj := disjoint_AB k n p hp hkn hpge
  have hsub :
      ((Finset.Ico 1 (Nat.log p (2 * n) + 1)).filter
          (fun j => n % p ^ j < (k + 1) % p ^ j)) ∪
        ((Finset.Ico 1 (Nat.log p (2 * n) + 1)).filter
          (fun j => p ^ j ≤ 2 * (n % p ^ j))) ⊆
      Finset.Ico 1 (Nat.log p (2 * n) + 1) :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj] at hc
  simpa using hc

theorem pow_bound (k n p : ℕ) (hp : p.Prime) (hkn : k < n)
    (hpge : 2 * (k + 1) ≤ p)
    (hle : (n.descFactorial (k + 1)).factorization p
      ≤ (n.centralBinom).factorization p) :
    p ^ (2 * (n.descFactorial (k + 1)).factorization p) ≤ 2 * n := by
  have hs := sum_bound k n p hp hkn hpge
  have h2 : 2 * (n.descFactorial (k + 1)).factorization p ≤ Nat.log p (2 * n) := by
    omega
  calc
    p ^ (2 * (n.descFactorial (k + 1)).factorization p)
        ≤ p ^ Nat.log p (2 * n) := Nat.pow_le_pow_right hp.pos h2
    _ ≤ 2 * n := Nat.pow_log_le_self p (by omega)

theorem divisibility (k n : ℕ) (hkn : k < n) :
    (n.descFactorial (k + 1) ∣ n.centralBinom ↔
      ((∀ p : ℕ, p.Prime → p < 2 * (k + 1) →
          (n.descFactorial (k + 1)).factorization p ≤ (n.centralBinom).factorization p) ∧
        (∀ p : ℕ, p.Prime → 2 * (k + 1) ≤ p →
          ((Finset.Ico 1 (Nat.log p (2 * n) + 1)).filter
            (fun j => n % p ^ j < k + 1)).card ≤
          ((Finset.Ico 1 (Nat.log p (2 * n) + 1)).filter
            (fun j => p ^ j ≤ 2 * (n % p ^ j))).card))) := by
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
  · intro h
    constructor
    · intro p _ _
      exact Pi.le_def.mp h p
    · intro p hp hpge
      have hle := Pi.le_def.mp h p
      rw [desc_eq_choose_fact k n p hp hkn hpge, choose_formula_high k n p hp hkn hpge,
        central_carries n p hp] at hle
      exact hle
  · intro h p
    by_cases hp : p.Prime
    · by_cases hplt : p < 2 * (k + 1)
      · exact h.1 p hp hplt
      · have hpge : 2 * (k + 1) ≤ p := by omega
        have hle := h.2 p hp hpge
        rw [desc_eq_choose_fact k n p hp hkn hpge, choose_formula_high k n p hp hkn hpge,
          central_carries n p hp]
        exact hle
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
      exact Nat.zero_le _

end S396R40

end OMA

/-- Step `Erdos396.erdos_396.R40.H1`. -/
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R40.H1 := by
  constructor
  · intro k n p hkn hp
    exact OMA.S396R40.choose_formula k n p hp hkn
  · constructor
    · intro k n p hkn hp hpge
      exact ⟨OMA.S396R40.sum_bound k n p hp hkn hpge,
        fun hle => OMA.S396R40.pow_bound k n p hp hkn hpge hle⟩
    · intro k n hkn
      exact OMA.S396R40.divisibility k n hkn