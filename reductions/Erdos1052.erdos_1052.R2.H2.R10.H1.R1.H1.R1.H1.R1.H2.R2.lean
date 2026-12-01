import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R1_H1_R1_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R1_H1_R1_H1_R1_H2_R2

/- A small odd prime meets the doubling orbit of each admissible seed. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ (a : ℕ) (P : Finset ℕ), Odd a → a.Prime → 53 ≤ a →
    a ∉ ({59,73,83} : Finset ℕ) →
    (∀ q ∈ P, q.Prime ∧ q ∉ ({2,3,5,19,23,137,139,151,547,4831,9661} : Finset ℕ)) →
    (2^a+1)*2^21*(∏ q ∈ P, (q+1)) = 2^(a+1)*1565001*(∏ q ∈ P, q) →
    ∀ p ∈ P, ¬ 3 ∣ p+1 → ∃ r ≤ B, r.Prime ∧ Odd r ∧
      ∃ j : ℕ, r ∣ 2^j*(p-1)+1

/- Periodicity gives a proper multiple of the sieve prime within two periods. -/
def H2 : Prop :=
  ∀ p r : ℕ, 2 ≤ p → r.Prime → Odd r →
    (∃ j : ℕ, r ∣ 2^j*(p-1)+1) →
    ∃ i ≤ 2*r, ¬ (2^i*(p-1)+1).Prime

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R1_H1_R1_H1_R1.H2 := by
  rintro ⟨B, sieve⟩ periodic
  refine ⟨2*B, ?_⟩
  intro a P odd prime low avoid good balance F p hp n run
  obtain ⟨hpP, hp3⟩ := Finset.mem_filter.mp hp
  obtain ⟨r, hr, primeR, oddR, hit⟩ :=
    sieve a P odd prime low avoid good balance p hpP hp3
  obtain ⟨i, hi, composite⟩ := periodic p r (good p hpP).1.two_le primeR oddR hit
  by_contra! h
  exact composite (good _ (Finset.mem_filter.mp (run i (by omega))).1).1

end OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R1_H1_R1_H1_R1_H2_R2
