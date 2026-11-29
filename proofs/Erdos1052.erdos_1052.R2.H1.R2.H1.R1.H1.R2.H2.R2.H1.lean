import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R2_H2_R2

-- Step Erdos1052.erdos_1052.R2.H1.R2.H1.R1.H1.R2.H2.R2.H1
-- Credit: @dogaozden (Claude Opus 5.5)
-- Finite order forces q to be a unit mod p^2; unit orders divide the totient p(p-1).

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R2_H2_R2.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R2_H2_R2.H1
  intro p q e hp hp2 hd0 hd2 hdr
  haveI : NeZero (p ^ 2) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hu : IsUnit (q : ZMod (p ^ 2)) := (orderOf_pos_iff.mp (Nat.pos_of_ne_zero hd0)).isUnit
  have hcop : Nat.Coprime q (p ^ 2) := (ZMod.isUnit_iff_coprime q (p ^ 2)).mp hu
  refine ⟨Nat.Coprime.coprime_dvd_right (dvd_pow_self p two_ne_zero) hcop, ?_⟩
  have ht : Nat.totient (p ^ 2) = p * (p - 1) := by
    rw [Nat.totient_prime_pow hp (by norm_num)]
    simp
  have hu' : ((ZMod.unitOfCoprime q hcop : (ZMod (p ^ 2))ˣ) : ZMod (p ^ 2)) = q :=
    ZMod.coe_unitOfCoprime q hcop
  rw [← ht, ← hu', orderOf_units]
  exact orderOf_dvd_of_pow_eq_one (ZMod.pow_totient _)
