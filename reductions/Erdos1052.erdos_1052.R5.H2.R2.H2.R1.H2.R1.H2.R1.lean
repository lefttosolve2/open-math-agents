import OMAReductions.R_Erdos1052_erdos_1052_R5_H2_R2_H2_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R5_H2_R2_H2_R1_H2_R1_H2_R1

-- Lifting at q gives the square factor. A primitive divisor of
-- (p ^ (e / q)) ^ (2 * q) - 1 gives the distinct prime r.
def H1 : Prop :=
  ∀ p e q : ℕ, 1 < p → 0 < e → q.Prime → 5 ≤ q →
    q ∣ e → q ∣ 1 + p ^ e →
    ∃ r : ℕ, r.Prime ∧ q ^ 2 * r ∣ 1 + p ^ e ∧ q ∣ orderOf (p : ZMod r)

-- For a large even-multiplicity prime q, the cofactor left after
-- removing its square cannot contain a prime with order divisible by q.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → A < padicValNat 2 n →
    ∀ p ∈ n.primeFactors, ∀ q : ℕ, q.Prime → q ∣ n → Even (n.factorization q) →
      2 * padicValNat 2 n < q → ∀ r : ℕ, r.Prime →
        q ^ 2 * r ∣ 1 + p ^ n.factorization p → ¬ q ∣ orderOf (p : ZMod r)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R5_H2_R2_H2_R1_H2_R1.H2 := by
  rintro hlocal ⟨A, hglobal⟩
  refine ⟨max A 2, ?_⟩
  intro n hn ht p hp q hq he hqn hqe hsum
  by_contra! hlarge
  have htA := lt_of_le_of_lt (le_max_left A 2) ht
  have ht2 := lt_of_le_of_lt (le_max_right A 2) ht
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hpos : 0 < n.factorization p := by
    exact hp'.factorization_pos_of_dvd hn.2.ne' (Nat.mem_primeFactors.mp hp).2.1
  obtain ⟨r, hr, hprod, hord⟩ :=
    hlocal p _ q hp'.one_lt hpos hq (by omega) hqe hsum
  exact hglobal n hn htA p hp q hq hqn he hlarge r hr hprod hord

end OMA.R_Erdos1052_erdos_1052_R5_H2_R2_H2_R1_H2_R1_H2_R1
