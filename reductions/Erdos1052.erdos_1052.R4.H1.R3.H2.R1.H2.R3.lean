import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R1_H2_R3

/-- In the unitary divisor product, each relevant odd prime receives a
factor from a prime power whose base is uniformly bounded. -/
def H1 : Prop :=
  ∃ Q : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ p ∈ n.primeFactors, p ≠ 2 → p % 3 = 2 → Odd (n.factorization p) →
      ∃ q ∈ n.primeFactors, q ≤ Q ∧ p ∣ q ^ n.factorization q + 1

/-- For a fixed supplying base, minus one is reached modulo each relevant
recipient prime within a bounded number of powers. -/
def H2 : Prop :=
  ∀ q : ℕ, ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    q ∈ n.primeFactors → ∀ p ∈ n.primeFactors, p ≠ 2 → p % 3 = 2 →
      Odd (n.factorization p) → p ∣ q ^ n.factorization q + 1 →
        ∃ d ≤ D, p ∣ q ^ d + 1

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R1.H2 := by
  rintro ⟨Q, hQ⟩ h
  choose D hD using h
  let M := (Finset.range (Q + 1)).sup fun q =>
    (Finset.range (D q + 1)).sup fun d => q ^ d + 1
  let S := Finset.range (max 2 M + 1)
  refine ⟨S.sup (fun p => padicValNat 3 (p + 1)), fun n hn p hp hr he => ?_⟩
  apply Finset.le_sup (f := fun p => padicValNat 3 (p + 1))
  apply Finset.mem_range.mpr
  by_cases ht : p = 2
  · omega
  obtain ⟨q, hq, hle, hdvd⟩ := hQ n hn p hp ht hr he
  obtain ⟨d, hd, hpd⟩ := hD q n hn hq p hp ht hr he hdvd
  have hpM : p ≤ M := calc
    p ≤ q ^ d + 1 := Nat.le_of_dvd (by positivity) hpd
    _ ≤ (Finset.range (D q + 1)).sup (fun e => q ^ e + 1) :=
      Finset.le_sup (f := fun e => q ^ e + 1) (Finset.mem_range.mpr (by omega))
    _ ≤ M := Finset.le_sup (f := fun r =>
      (Finset.range (D r + 1)).sup fun e => r ^ e + 1) (Finset.mem_range.mpr (by omega))
  omega

end OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R1_H2_R3
