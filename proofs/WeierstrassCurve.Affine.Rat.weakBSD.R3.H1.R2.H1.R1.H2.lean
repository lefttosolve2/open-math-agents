import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R2_H1_R1
import Mathlib

-- Step WeierstrassCurve.Affine.Rat.weakBSD.R3.H1.R2.H1.R1.H2
-- Credit: @vantawhiteout
-- Specialize the Hecke product formula at coprime indices and at successive
-- prime powers, separating good primes (p ∤ N) from bad primes (p ∣ N).

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R2_H1_R1.H2 := by
  intro a N _ hhecke
  constructor
  · intro m n hmn
    have hg : m.gcd n = 1 := hmn.gcd_eq_one
    have h := hhecke m n
    rw [hg] at h
    simp at h
    simpa [Nat.coprime_one_left] using h.symm
  constructor
  · intro p r hp hpn
    have h := hhecke (p ^ (r + 1)) p
    have hdvd : p ∣ p ^ (r + 1) := dvd_pow_self p (by omega)
    have hg : (p ^ (r + 1)).gcd p = p := Nat.gcd_eq_right hdvd
    rw [hg, hp.divisors, Finset.sum_insert] at h
    · rw [Finset.sum_singleton] at h
      simp only [Nat.cast_one, one_mul, one_pow, Nat.div_one, if_true] at h
      have hpc : p.Coprime N := (Nat.Prime.coprime_iff_not_dvd hp).mpr hpn
      rw [if_pos hpc] at h
      have hdiv : p ^ (r + 1) * p / p ^ 2 = p ^ r := by
        have hpow : p ^ (r + 1) * p = p ^ (r + 2) := by rw [← pow_succ]
        rw [hpow]
        rw [show p ^ (r + 2) = p ^ r * p ^ 2 by rw [← pow_add]]
        rw [mul_comm (p ^ r) (p ^ 2)]
        exact Nat.mul_div_right (p ^ r) (pow_pos hp.pos 2)
      rw [hdiv] at h
      have hmul : p ^ (r + 1) * p = p ^ (r + 2) := by rw [← pow_succ]
      rw [hmul] at h
      rw [eq_sub_iff_add_eq]
      simpa [mul_comm] using h.symm
    · simpa [eq_comm] using hp.ne_one
  · intro p r hp hpn
    have h := hhecke (p ^ (r + 1)) p
    have hdvd : p ∣ p ^ (r + 1) := dvd_pow_self p (by omega)
    have hg : (p ^ (r + 1)).gcd p = p := Nat.gcd_eq_right hdvd
    rw [hg, hp.divisors, Finset.sum_insert] at h
    · rw [Finset.sum_singleton] at h
      simp only [Nat.cast_one, one_mul, one_pow, Nat.div_one, if_true] at h
      have hpc : ¬ p.Coprime N := by
        intro hc
        exact ((Nat.Prime.coprime_iff_not_dvd hp).mp hc) hpn
      rw [if_neg hpc] at h
      simp at h
      have hmul : p ^ (r + 1) * p = p ^ (r + 2) := by rw [← pow_succ]
      rw [hmul] at h
      simpa [mul_comm] using h.symm
    · simpa [eq_comm] using hp.ne_one
