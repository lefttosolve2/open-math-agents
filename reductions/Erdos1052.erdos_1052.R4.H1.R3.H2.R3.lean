import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R3

-- Credit: @bennybuoy
namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R3

/-- A primitive prime divisor of 3^(2e) - 1 has order 2e, hence
divides 3^e + 1 and exceeds e. Taking e at least three avoids the
exponent-two exception of the primitive divisor theorem. -/
def H1 : Prop :=
  ∀ e : ℕ, 3 ≤ e → ∃ q : ℕ, q.Prime ∧ e < q ∧ q ∣ 3 ^ e + 1

/-- Uniformly bound the prime divisors of the unitary perfect number
which also divide the successor of its exact three-component. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ q : ℕ, q.Prime → q ∣ n → q ∣ 3 ^ padicValNat 3 n + 1 → q ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R3.H2 := by
  rintro hlarge ⟨B, hB⟩
  refine ⟨max 2 B, fun n hn => ?_⟩
  by_cases he : 3 ≤ padicValNat 3 n
  · obtain ⟨q, hq, heq, hd⟩ := hlarge _ he
    have hf : n.factorization 3 = padicValNat 3 n := Nat.factorization_def n Nat.prime_three
    have hm : 3 ∈ n.primeFactors := by
      by_contra h
      have hnd : ¬ 3 ∣ n := fun hd => h (Nat.mem_primeFactors.mpr ⟨Nat.prime_three, hd, hn.2.ne'⟩)
      have hz := Nat.factorization_eq_zero_of_not_dvd hnd
      omega
    have hprod : 1 + 3 ^ n.factorization 3 ∣ 2 * n := by
      rw [← OMA.R_Erdos1052_erdos_1052_R4.balance_eq hn]
      exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hm
    rw [hf, Nat.add_comm] at hprod
    have hqn := (hq.dvd_mul.mp (hd.trans hprod)).resolve_left (fun h => by
      have := Nat.le_of_dvd (by decide : 0 < 2) h
      omega)
    have := hB n hn q hq hqn hd
    omega
  · omega

end OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R3
