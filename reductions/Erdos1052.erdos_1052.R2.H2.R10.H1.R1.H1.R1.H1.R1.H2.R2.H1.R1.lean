import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R1_H1_R1_H1_R1_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1

/- Sieve only the first member of each chain inside the prime set. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ (a : ℕ) (P : Finset ℕ), Odd a → a.Prime → 53 ≤ a →
    a ∉ ({59,73,83} : Finset ℕ) →
    (∀ q ∈ P, q.Prime ∧ q ∉ ({2,3,5,19,23,137,139,151,547,4831,9661} : Finset ℕ)) →
    (2^a+1)*2^21*(∏ q ∈ P, (q+1)) = 2^(a+1)*1565001*(∏ q ∈ P, q) →
    ∀ p ∈ P, ¬ 3 ∣ p+1 → (p+1)/2 ∉ P → ∃ r ≤ B, r.Prime ∧ Odd r ∧
      ∃ j : ℕ, r ∣ 2^j*(p-1)+1

/- An odd sieve prime that hits an orbit also hits its one-step shift. -/
def H2 : Prop :=
  ∀ q r : ℕ, 2 ≤ q → r.Prime → Odd r →
    (∃ j : ℕ, r ∣ 2^j*(q-1)+1) →
    ∃ i : ℕ, r ∣ 2^i*(2*q-2)+1

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R1_H1_R1_H1_R1_H2_R2.H1 := by
  rintro ⟨B, roots⟩ shift
  refine ⟨B, ?_⟩
  intro a P odd prime low avoid good balance p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro hp hthree
    by_cases hq : (p+1)/2 ∈ P
    · have pp := (good p hp).1
      have pne : p ≠ 2 := by
        intro e
        exact (good p hp).2 (by simp [e])
      have po := pp.odd_of_ne_two pne
      obtain ⟨k, hk⟩ := po
      have qlt : (p+1)/2 < p := by have := pp.two_le; omega
      have hnot : ¬ 3 ∣ p := by
        intro hd
        have e := (Nat.dvd_prime pp).mp hd
        rcases e with e | e
        · omega
        · exact (good p hp).2 (by simp [← e])
      have qthree : ¬ 3 ∣ (p+1)/2+1 := by omega
      obtain ⟨r, bound, pr, ro, hit⟩ := ih _ qlt hq qthree
      have eqn : 2*((p+1)/2)-2 = p-1 := by omega
      exact ⟨r, bound, pr, ro, by
        simpa only [eqn] using shift _ r (good _ hq).1.two_le pr ro hit⟩
    · exact roots a P odd prime low avoid good balance p hp hthree hq

end OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1
