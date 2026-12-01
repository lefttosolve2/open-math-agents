import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R4_H2_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R4_H2_R1_H2_R1_H2_R1

/-- A bounded odd base supplies an Euler factor divisible by each exceptional prime. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ p ∈ n.primeFactors, p % 8 = 7 → Odd (n.factorization p) →
      ∃ q ∈ n.primeFactors, Odd q ∧ q ≤ B ∧ p ∣ 1 + q ^ n.factorization q

/-- Each fixed odd prime has bounded multiplicity in unitary perfect numbers. -/
def H2 : Prop :=
  ∀ q : ℕ, q.Prime → Odd q → ∃ E : ℕ, ∀ n : ℕ,
    Erdos1052.IsUnitaryPerfect n → n.factorization q ≤ E

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R4_H2_R1_H2_R1.H2 := by
  rintro ⟨B, hB⟩ hE
  classical
  let bound (q : ℕ) := if h : q.Prime ∧ Odd q then (hE q h.1 h.2).choose else 0
  let M := (Finset.range (B + 1)).sup fun q => 1 + q ^ bound q
  refine ⟨M + 2, ?_⟩
  intro n hn p hp h7 he hd
  obtain ⟨q, hq, ho, hle, hdiv⟩ := hB n hn p hp h7 he
  have hgood := And.intro (Nat.prime_of_mem_primeFactors hq) ho
  have hexp : n.factorization q ≤ bound q := by
    simpa [bound, hgood] using (hE q hgood.1 ho).choose_spec n hn
  have hpow := Nat.pow_le_pow_right hgood.1.pos hexp
  have hsup : 1 + q ^ bound q ≤ M :=
    Finset.le_sup (f := fun r => 1 + r ^ bound r) (Finset.mem_range.mpr (by omega))
  have hpBound := Nat.le_of_dvd (show 0 < 1 + q ^ n.factorization q by omega) hdiv
  have hlow := Nat.le_of_dvd (Nat.succ_pos p) hd
  have hlarge := Nat.lt_two_pow_self (n := M + 2)
  omega

end OMA.R_Erdos1052_erdos_1052_R3_H2_R4_H2_R1_H2_R1_H2_R1
