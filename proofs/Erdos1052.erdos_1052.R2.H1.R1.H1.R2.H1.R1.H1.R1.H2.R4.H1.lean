import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R1_H1_R1_H2_R4
import Mathlib.NumberTheory.Fermat

/-! Repeated prime factors of Fermat numbers satisfy the Wieferich congruence. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R1_H1_R1_H2_R4.H1 := by
  intro s h
  rw [Nat.squarefree_iff_prime_squarefree] at h
  push Not at h
  obtain ⟨p, hp, hd⟩ := h
  have hsq : p ^ 2 ∣ 2 ^ (2 ^ s) + 1 := by simpa [sq] using hd
  have hdiv := (dvd_mul_right p p).trans hd
  have hodd : p ≠ 2 :=
    (even_two.pow_of_ne_zero (pow_ne_zero s two_ne_zero)).add_one.ne_two_of_dvd_nat hdiv
  obtain ⟨k, hk⟩ := Nat.pow_pow_add_primeFactors_one_lt hp hodd hdiv
  have hexp : p - 1 = 2 ^ (s + 1) * k := by rw [hk, Nat.add_sub_cancel, mul_comm]
  refine ⟨p, hp, hsq, ?_, ⟨k, hexp⟩⟩
  have hneg : (2 : ZMod (p ^ 2)) ^ (2 ^ s) = -1 := by
    rw [eq_neg_iff_add_eq_zero]
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).mpr hsq
  have hone : (2 : ZMod (p ^ 2)) ^ (p - 1) = 1 := by
    rw [hexp, pow_mul, pow_succ (2 : ℕ) s, pow_mul, hneg, neg_one_sq, one_pow]
  have hmod := (ZMod.natCast_eq_natCast_iff' (2 ^ (p - 1)) 1 (p ^ 2)).mp (by
    simpa using hone)
  have hlt : 1 < p ^ 2 := one_lt_pow₀ hp.one_lt (by decide)
  simpa only [Nat.mod_eq_of_lt hlt] using hmod
