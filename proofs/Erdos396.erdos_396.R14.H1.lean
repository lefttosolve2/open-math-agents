import OMAReductions.R_Erdos396_erdos_396_R14
import Mathlib

-- Step Erdos396.erdos_396.R14.H1: shift-affine Kummer invariance and the (n+1) | centralBinom n carry bound.

namespace OMA_E396R14H1

open Nat

lemma fact_shift {p : ℕ} (hp : p.Prime) (q : ℕ) :
    ∀ r : ℕ, r < p → (p * q + r)!.factorization p = (p * q)!.factorization p
  | 0, _ => by simp
  | r + 1, hr => by
    have ih := fact_shift hp q r (by omega)
    have hnd : ¬ p ∣ p * q + r + 1 := by
      intro hd
      have h1 : p ∣ r + 1 := by
        rw [add_assoc] at hd
        exact (Nat.dvd_add_right (dvd_mul_right p q)).mp hd
      have := Nat.le_of_dvd (by omega) h1
      omega
    rw [show p * q + (r + 1) = (p * q + r) + 1 by omega, Nat.factorial_succ,
      Nat.factorization_mul (by omega) (Nat.factorial_ne_zero _), Finsupp.coe_add, Pi.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnd, ih, zero_add]

lemma cb_eq (n p : ℕ) :
    (Nat.centralBinom n).factorization p + 2 * (n)!.factorization p = (2 * n)!.factorization p := by
  have h := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
  rw [show 2 * n - n = n by omega] at h
  have h2 : (Nat.centralBinom n * (n ! * n !)).factorization p = (2 * n)!.factorization p := by
    rw [← h, Nat.centralBinom, mul_assoc]
  rw [Nat.factorization_mul (Nat.centralBinom_pos n).ne'
      (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)),
    Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)] at h2
  simp only [Finsupp.coe_add, Pi.add_apply] at h2
  omega

end OMA_E396R14H1

open OMA_E396R14H1 in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R14.H1 := by
  refine ⟨?_, ?_⟩
  · intro p q i hp hi
    have e1 := cb_eq (p * q + i) p
    have e2 := cb_eq q p
    have f1 : (Nat.factorial (p * q + i)).factorization p = (Nat.factorial q).factorization p + q := by
      rw [fact_shift hp q i (by omega), Nat.factorization_factorial_mul hp]
    have f2 : (Nat.factorial (2 * (p * q + i))).factorization p = (Nat.factorial (2 * q)).factorization p + 2 * q := by
      rw [show 2 * (p * q + i) = p * (2 * q) + 2 * i by ring, fact_shift hp _ _ hi,
        Nat.factorization_factorial_mul hp]
    omega
  · intro p a n hp hdvd
    exact (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_pos n).ne').mp
      (hdvd.trans (Nat.succ_dvd_centralBinom n))
