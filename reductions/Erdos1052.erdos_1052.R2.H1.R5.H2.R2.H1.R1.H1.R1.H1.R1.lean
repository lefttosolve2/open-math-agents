import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R2_H1_R1_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R2_H1_R1_H1_R1_H1_R1

-- Bound odd prime divisors common to the exponent and the component sum.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).card →
    ∀ q ∈ n.primeFactors, ∀ p : ℕ, p.Prime → p ≠ 2 →
      p ∣ n.factorization q → p ∣ 1 + q ^ n.factorization q → p ≤ A

-- Bound the base-q Wieferich primes among the odd divisors of the component sum.
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).card →
    ∀ q ∈ n.primeFactors, ∀ p : ℕ, p.Prime → p ≠ 2 →
      p ∣ 1 + q ^ n.factorization q → (q : ZMod (p ^ 2)) ^ (p - 1) = 1 → p ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R2_H1_R1_H1_R1.H1 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, ?_⟩
  intro n hn hf q hq p hp hodd hs
  let a := n.factorization q
  have hd : p ∣ 1 + q ^ a := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hs
  by_cases he : p ∣ a
  · exact (hA n hn hf q hq p hp hodd he hd).trans (le_max_left _ _)
  apply le_trans (hB n hn hf q hq p hp hodd hd ?_) (le_max_right _ _)
  have ha : a ≠ 0 := fun h => he (h ▸ dvd_zero p)
  have hc : q.Coprime p := by
    apply (hp.coprime_iff_not_dvd.mpr ?_).symm
    intro h
    have hpow := h.trans (dvd_pow_self q ha)
    exact hp.not_dvd_one ((Nat.dvd_add_iff_left hpow).mpr hd)
  let x := (q : ZMod (p ^ 2))
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hs
  push_cast at hz
  have hx : x ^ a = -1 := by change (q : ZMod (p ^ 2)) ^ n.factorization q = -1; linear_combination hz
  have horder : orderOf x ∣ a * 2 := orderOf_dvd_iff_pow_eq_one.mpr (by
    rw [pow_mul, hx]; ring)
  have ht := (ZMod.natCast_eq_natCast_iff ..).mpr (Nat.ModEq.pow_totient (hc.pow_right 2))
  rw [Nat.totient_prime_pow_succ hp 1, pow_one] at ht
  push_cast at ht
  have hphi : orderOf x ∣ p * (p - 1) := orderOf_dvd_iff_pow_eq_one.mpr ht
  apply orderOf_dvd_iff_pow_eq_one.mp
  apply Nat.Coprime.dvd_of_dvd_mul_left _ hphi
  apply Nat.Coprime.symm
  apply hp.coprime_iff_not_dvd.mpr
  intro h
  exact ((hp.dvd_mul.mp (h.trans horder)).elim he
    (fun ht => hodd ((Nat.dvd_prime_two_le Nat.prime_two hp.two_le).mp ht)))

end OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R2_H1_R1_H1_R1_H1_R1
