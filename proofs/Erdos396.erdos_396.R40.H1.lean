import OMAReductions.R_Erdos396_erdos_396_R40
import Mathlib

-- Step Erdos396.erdos_396.R40.H1: Kummer borrow count for n.choose (k + 1), disjointness of the
-- remainder-drop and doubling-carry digit sets for large primes, and the divisibility criterion.
-- Credit: @faddat

/-!
Kummer (`Nat.factorization_choose`): a carry of `(k + 1) + (n - k - 1)` at digit `j` is a borrow
`n % p ^ j < (k + 1) % p ^ j`. For `2 (k + 1) ≤ p` the factor `(k + 1)!` is prime to `p`, so the
valuation of `n.descFactorial (k + 1)` is the number of digits with `n % p ^ j < k + 1`; such a
digit is never a carry of `n + n`, so both counts fit disjointly into `[1, log_p (2 n)]`.
-/

namespace OMA.E396R40H1

open Finset

theorem borrow (m n P : ℕ) (hm : m ≤ n) (hP : 0 < P) :
    P ≤ m % P + (n - m) % P ↔ n % P < m % P := by
  have hx := Nat.mod_lt m hP
  have hy := Nat.mod_lt (n - m) hP
  have hn : n % P = (m % P + (n - m) % P) % P := by
    rw [← Nat.add_mod, Nat.add_sub_cancel' hm]
  generalize m % P = x at *
  generalize (n - m) % P = y at *
  generalize n % P = z at *
  by_cases h : x + y < P
  · have e := Nat.mod_eq_of_lt h
    generalize (x + y) % P = w at *
    omega
  · push_neg at h
    have e := Nat.mod_eq_sub_mod h
    have e2 := Nat.mod_eq_of_lt (show x + y - P < P by omega)
    generalize (x + y - P) % P = w at *
    generalize (x + y) % P = w' at *
    omega

theorem kummer (k n p : ℕ) (hkn : k < n) (hp : p.Prime) :
    (n.choose (k + 1)).factorization p =
      ((Finset.Ico 1 (Nat.log p (2 * n) + 1)).filter
        (fun j => n % p ^ j < (k + 1) % p ^ j)).card := by
  have hb : Nat.log p n < Nat.log p (2 * n) + 1 :=
    Nat.lt_succ_of_le (Nat.log_mono_right (by omega))
  rw [Nat.factorization_choose hp (by omega) hb]
  congr 1
  apply Finset.filter_congr
  intro j _
  exact borrow (k + 1) n (p ^ j) (by omega) (pow_pos hp.pos j)

theorem dfne {k n : ℕ} (hkn : k < n) : n.descFactorial (k + 1) ≠ 0 := by
  rw [Ne, Nat.descFactorial_eq_zero_iff_lt]; omega

theorem vdesc (k n p : ℕ) (hkn : k < n) (hp : p.Prime) (hkp : 2 * (k + 1) ≤ p) :
    (n.descFactorial (k + 1)).factorization p =
      ((Finset.Ico 1 (Nat.log p (2 * n) + 1)).filter (fun j => n % p ^ j < k + 1)).card := by
  rw [Nat.descFactorial_eq_factorial_mul_choose,
    Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.choose_ne_zero_iff.mpr (by omega)),
    Finsupp.add_apply, kummer k n p hkn hp]
  have h0 : (k + 1).factorial.factorization p = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    rw [hp.dvd_factorial]; omega
  rw [h0, zero_add]
  congr 1
  apply Finset.filter_congr
  intro j hj
  have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
  have : p ≤ p ^ j := by
    calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ j := Nat.pow_le_pow_right hp.pos hj1
  rw [Nat.mod_eq_of_lt (by omega : k + 1 < p ^ j)]

theorem vcb (n p : ℕ) (hp : p.Prime) :
    (n.centralBinom).factorization p =
      ((Finset.Ico 1 (Nat.log p (2 * n) + 1)).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card := by
  have hc : n.centralBinom = (n + n).choose n := by
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
  rw [hc, Nat.factorization_choose' (b := Nat.log p (2 * n) + 1) hp (by rw [← two_mul]; omega)]
  congr 1
  apply Finset.filter_congr
  intro j _
  omega

theorem part2 (k n p : ℕ) (hkn : k < n) (hp : p.Prime) (hkp : 2 * (k + 1) ≤ p) :
    (n.descFactorial (k + 1)).factorization p + (n.centralBinom).factorization p ≤
      Nat.log p (2 * n) ∧
    ((n.descFactorial (k + 1)).factorization p ≤ (n.centralBinom).factorization p →
      p ^ (2 * (n.descFactorial (k + 1)).factorization p) ≤ 2 * n) := by
  rw [vdesc k n p hkn hp hkp, vcb n p hp]
  set I := Finset.Ico 1 (Nat.log p (2 * n) + 1)
  have hdisj : Disjoint (I.filter (fun j => n % p ^ j < k + 1))
      (I.filter (fun j => p ^ j ≤ 2 * (n % p ^ j))) := by
    rw [Finset.disjoint_filter]
    intro j hj h1 h2
    have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
    have : p ≤ p ^ j := by
      calc p = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ j := Nat.pow_le_pow_right hp.pos hj1
    omega
  have hsum : (I.filter (fun j => n % p ^ j < k + 1)).card +
      (I.filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card ≤ Nat.log p (2 * n) := by
    rw [← Finset.card_union_of_disjoint hdisj]
    calc _ ≤ I.card := Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
          (Finset.filter_subset _ _))
      _ = Nat.log p (2 * n) := by simp [I]
  refine ⟨hsum, fun hle => ?_⟩
  calc p ^ (2 * (I.filter (fun j => n % p ^ j < k + 1)).card)
      ≤ p ^ Nat.log p (2 * n) := Nat.pow_le_pow_right hp.pos (by omega)
    _ ≤ 2 * n := Nat.pow_log_le_self p (by omega)

end OMA.E396R40H1

open OMA.E396R40H1 in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R40.H1 := by
  refine ⟨kummer, part2, ?_⟩
  intro k n hkn
  rw [← Nat.factorization_le_iff_dvd (dfne hkn) (Nat.centralBinom_ne_zero n), Finsupp.le_def]
  constructor
  · intro h
    refine ⟨fun p _ _ => h p, fun p hp hkp => ?_⟩
    have := h p
    rwa [vdesc k n p hkn hp hkp, vcb n p hp] at this
  · rintro ⟨h1, h2⟩ p
    by_cases hp : p.Prime
    · by_cases hc : p < 2 * (k + 1)
      · exact h1 p hp hc
      · push_neg at hc
        rw [vdesc k n p hkn hp hc, vcb n p hp]
        exact h2 p hp hc
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
