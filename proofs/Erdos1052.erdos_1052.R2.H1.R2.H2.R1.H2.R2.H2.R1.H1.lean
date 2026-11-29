import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H2_R2_H2_R1

-- Step Erdos1052.erdos_1052.R2.H1.R2.H2.R1.H2.R2.H2.R1.H1
-- Credit: @dogaozden (Claude Opus 5.5)
-- Order of a unit divides the totient; 2-adic comparison of d | 2r with d not dividing r.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H2_R2_H2_R1.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H2_R2_H2_R1.H1
  intro p k q r hp hp2 hq hqp hk hd0 hd2 hdr
  set d := orderOf (q : ZMod (p ^ k)) with hd
  have hr0 : r ≠ 0 := fun h => hdr (h ▸ dvd_zero d)
  have hsplit_d := Nat.ordProj_mul_ordCompl_eq_self d 2
  have hsplit_r := Nat.ordProj_mul_ordCompl_eq_self r 2
  have hd'odd : Nat.Coprime 2 (ordCompl[2] d) := Nat.coprime_ordCompl Nat.prime_two hd0
  have hd'dvd : ordCompl[2] d ∣ ordCompl[2] r := by
    have h1 : ordCompl[2] d ∣ 2 * r := (Nat.ordCompl_dvd d 2).trans hd2
    have h2 : ordCompl[2] d ∣ r := hd'odd.symm.dvd_of_dvd_mul_left h1
    have h3 : ordCompl[2] d ∣ 2 ^ (r.factorization 2) * ordCompl[2] r := by
      rw [hsplit_r]; exact h2
    exact (Nat.Coprime.pow_right _ hd'odd.symm).dvd_of_dvd_mul_left h3
  have hs_le : d.factorization 2 ≤ r.factorization 2 + 1 := by
    have hle := (Nat.factorization_le_iff_dvd hd0 (by omega : 2 * r ≠ 0)).mpr hd2
    have h2r : (2 * r).factorization 2 = r.factorization 2 + 1 := by
      rw [Nat.factorization_mul (by norm_num) hr0, Finsupp.add_apply,
        Nat.Prime.factorization_self Nat.prime_two]
      omega
    have := hle 2
    omega
  have hs_gt : r.factorization 2 < d.factorization 2 := by
    by_contra hle
    push_neg at hle
    apply hdr
    rw [← hsplit_d, ← hsplit_r]
    exact Nat.mul_dvd_mul (Nat.pow_dvd_pow 2 hle) hd'dvd
  refine ⟨Nat.pos_of_ne_zero hr0, ?_, ?_, hd'dvd⟩
  · haveI : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
    have hcop : Nat.Coprime q (p ^ k) := Nat.Coprime.pow_right k ((Nat.coprime_primes hq hp).mpr hqp)
    have hu : ((ZMod.unitOfCoprime q hcop : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) = q :=
      ZMod.coe_unitOfCoprime q hcop
    rw [hd, ← hu, orderOf_units, ← Nat.totient_prime_pow hp (by omega)]
    exact orderOf_dvd_of_pow_eq_one (ZMod.pow_totient _)
  · rw [← Nat.factorization_def d Nat.prime_two, ← Nat.factorization_def r Nat.prime_two]
    omega
