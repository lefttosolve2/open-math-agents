import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H3_R1_H2_R1_H1_R1

/-! Split the odd prime multiplicity in twice a unitary perfect number across two factors. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H3_R1_H2_R1_H1_R1_H2_R1

-- The binary prime-power contribution to the unitary divisor sum divides its total.
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 1 + 2 ^ n.factorization 2 ∣ 2 * n

-- Control the contribution from the binary source when the binary valuation is large.
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).card →
    B < (2*n).factorization 2 →
    ∀ p : ℕ, p.Prime → p % 8 = 5 → (1 + 2 ^ n.factorization 2 : ℕ).factorization p ≤ B

-- Control the multiplicity in the remaining unitary divisor sum factors.
def H3 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).card →
    C < (2*n).factorization 2 →
    ∀ p : ℕ, p.Prime → p % 8 = 5 →
      (2*n / (1 + 2 ^ n.factorization 2)).factorization p ≤ C

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H3_R1_H2_R1_H1_R1.H2 := by
  rintro divides ⟨B, binary⟩ ⟨C, rest⟩
  refine ⟨B+C, ?_⟩
  intro n hn hs p hp hm hd
  let k := B+C+1
  have nz : 2*n ≠ 0 := Nat.mul_ne_zero (by decide) hn.2.ne'
  have powers : 2^k * p^k ∣ 2*n := by simpa [k, mul_pow] using hd
  have ht := (Nat.prime_two.pow_dvd_iff_le_factorization nz).mp
    ((dvd_mul_right (2^k) (p^k)).trans powers)
  have hv := (hp.pow_dvd_iff_le_factorization nz).mp
    ((dvd_mul_left (p^k) (2^k)).trans powers)
  dsimp [k] at ht hv
  have hb := binary n hn hs (by omega) p hp hm
  have hc := rest n hn hs (by omega) p hp hm
  let d := 1 + 2 ^ n.factorization 2
  have eqn : (2*n / d) * d = 2*n := Nat.div_mul_cancel (divides n hn)
  have prodNe : (2*n / d) * d ≠ 0 := fun h => nz (eqn.symm.trans h)
  have vals := congrArg (fun m : ℕ => m.factorization p) eqn
  simp only [Nat.factorization_mul (left_ne_zero_of_mul prodNe)
    (right_ne_zero_of_mul prodNe), Finsupp.add_apply] at vals
  change d.factorization p ≤ B at hb
  change (2*n / d).factorization p ≤ C at hc
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H3_R1_H2_R1_H1_R1_H2_R1
