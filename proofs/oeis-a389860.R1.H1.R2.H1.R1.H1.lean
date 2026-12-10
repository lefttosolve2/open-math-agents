import OMAReductions.R_oeis_a389860_R1_H1_R2_H1_R1
import Mathlib.Data.Nat.Factorization.Induction

namespace A389860PrimeSwap

private theorem scale (d : ℕ) :
    ∀ m : ℕ, (∀ q : ℕ, q.Prime → q ∣ d → q ∣ m) →
      (d*m).totient = d*m.totient := by
  induction d using induction_on_primes with
  | zero => simp
  | one => simp
  | prime_mul p a hp ih =>
      intro m h
      have hpm := h p hp (dvd_mul_right p a)
      have hpa : p ∣ a*m := dvd_mul_of_dvd_right hpm a
      rw [mul_assoc, Nat.totient_mul_of_prime_of_dvd hp hpa,
        ih m (fun q hq hqa => h q hq (dvd_mul_of_dvd_right hqa p)), ← mul_assoc]

theorem switch (p m : ℕ) (hp : p.Prime) (hpm : ¬ p ∣ m)
    (hs : ∀ q : ℕ, q.Prime → q ∣ p-1 → q ∣ m) :
    ((p-1)*m).totient = (p*m).totient := by
  rw [scale (p-1) m hs, Nat.totient_mul_of_prime_of_not_dvd hp hpm]

end A389860PrimeSwap

theorem OMA.solution : OMA.R_oeis_a389860_R1_H1_R2_H1_R1.H1 :=
  A389860PrimeSwap.switch
