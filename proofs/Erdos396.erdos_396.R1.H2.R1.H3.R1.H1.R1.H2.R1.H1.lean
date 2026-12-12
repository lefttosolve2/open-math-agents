import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1_H2_R1
import Mathlib

-- primary_cyclotomic is the reduction's own Cyclotomic.primary_cyclotomic (imported).

theorem OMA.solution :
    OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro d y r u p hd hdp hy hr hp outside ratio divides
  have less : ¬ p ∣ d := fun h => (Nat.not_le_of_lt hdp) (Nat.le_of_dvd hd h)
  have hit := (hp.dvd_mul.mp divides).resolve_left less
  obtain ⟨e, he, whole⟩ := OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1_H2_R1.Cyclotomic.primary_cyclotomic hp hr outside hy hit
  let Q := p ^ ((y ^ r - 1).factorization p)
  have yr : 1 < (y : ℝ) := by exact_mod_cast (show 1 < y by omega)
  have yz : 1 < (y : ℤ) := by exact_mod_cast (show 1 < y by omega)
  have positive := Polynomial.cyclotomic_pos' e yz
  have upper : ((Polynomial.cyclotomic e ℤ).eval (y : ℤ)).natAbs ≤ (y + 1) ^ e.totient := by
    rw [← @Nat.cast_le ℝ, Nat.cast_natAbs, abs_of_pos positive]
    have lift := Polynomial.cyclotomic.eval_apply (y : ℤ) e (algebraMap ℤ ℝ)
    have bound := Polynomial.cyclotomic_eval_le_add_one_pow_totient yr e
    simp only [algebraMap_int_eq, eq_intCast] at lift
    push_cast at lift ⊢
    simpa [← lift] using bound
  have boundQ : Q ≤ (y + 1) ^ e.totient :=
    (Nat.le_of_dvd (Int.natAbs_pos.mpr positive.ne') whole).trans upper
  have ef := Nat.le_of_dvd (Nat.totient_pos.mpr hr)
    (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors he))
  have large : Q ^ (u + 1) ≤ y ^ r := calc
    Q ^ (u + 1) ≤ ((y + 1) ^ e.totient) ^ (u + 1) := Nat.pow_le_pow_left boundQ _
    _ ≤ ((y ^ 2) ^ e.totient) ^ (u + 1) := Nat.pow_le_pow_left
        (Nat.pow_le_pow_left (by nlinarith : y + 1 ≤ y ^ 2) _) _
    _ = y ^ (2 * (u + 1) * e.totient) := by
        rw [← pow_mul, ← pow_mul]
        congr 1
        ring
    _ ≤ y ^ r := Nat.pow_le_pow_right (by omega) (le_trans (Nat.mul_le_mul_left _ ef) ratio)
  have yp : 1 < y ^ r := Nat.one_lt_pow hr.ne' (by omega)
  have nz : y ^ r - 1 ≠ 0 := by omega
  have epos := (hp.dvd_iff_one_le_factorization nz).mp hit
  have qp : 1 < Q := Nat.one_lt_pow (by omega) hp.one_lt
  have streng : Q ^ u < Q ^ (u + 1) := Nat.pow_lt_pow_right qp (Nat.lt_succ_self u)
  have ltY := streng.trans_le large
  have thin : Q ^ u ≤ y ^ r - 1 := by omega
  have fac : (d * (y ^ r - 1)).factorization p = (y ^ r - 1).factorization p := by
    rw [Nat.factorization_mul hd.ne' nz, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd less, Nat.zero_add]
  rw [fac]
  apply Nat.le_log_of_pow_le hp.one_lt
  rw [Nat.mul_comm u, pow_mul]
  exact thin.trans (Nat.le_mul_of_pos_left _ hd)
