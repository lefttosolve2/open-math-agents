import OMAReductions.R_Erdos1052_erdos_1052_R5_H2_R3_H2_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R5_H2_R3_H2_R1_H2_R1_H2_R1

-- Separate the binary Euler factor from the product of all odd-base factors.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → A < padicValNat 2 n →
    ∀ q : ℕ, q.Prime → Even (n.factorization q) → 2 * padicValNat 2 n < q →
      q ∣ 1 + 2 ^ padicValNat 2 n →
      ¬ q ∣ ∏ s ∈ n.primeFactors.erase 2, (1 + s ^ n.factorization s)

-- Among odd bases the residue condition selects at most one prime power.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → A < padicValNat 2 n →
    ∀ q : ℕ, q.Prime → Even (n.factorization q) → 2 * padicValNat 2 n < q →
      ((n.primeFactors.erase 2).filter (fun s => q ∣ 1 + s ^ n.factorization s)).card ≤ 1

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R5_H2_R3_H2_R1_H2_R1.H2 := by
  rintro ⟨A, ha⟩ ⟨B, hb⟩
  refine ⟨max A B, ?_⟩
  intro n hn ht p hp r hr hpr q hq he hg
  by_contra! hlarge
  have hleft := hg.trans (Nat.gcd_dvd_left _ _)
  have hright := hg.trans (Nat.gcd_dvd_right _ _)
  have separate := ha n hn (by omega) q hq he hlarge
  have oddFactor (s : ℕ) (hs : s ∈ n.primeFactors) (hs2 : s ≠ 2)
      (hd : q ∣ 1 + s ^ n.factorization s) :
      q ∣ ∏ t ∈ n.primeFactors.erase 2, (1 + t ^ n.factorization t) :=
    (hq.prime.dvd_finsetProd_iff _).2 ⟨s, Finset.mem_erase.mpr ⟨hs2, hs⟩, hd⟩
  by_cases hp2 : p = 2
  · subst p
    rw [Nat.factorization_def n Nat.prime_two] at hleft
    exact separate hleft (oddFactor r hr hpr.symm hright)
  by_cases hr2 : r = 2
  · subst r
    rw [Nat.factorization_def n Nat.prime_two] at hright
    exact separate hright (oddFactor p hp hpr hleft)
  exact hpr ((Finset.card_le_one.mp (hb n hn (by omega) q hq he hlarge)) p
    (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hp2, hp⟩, hleft⟩) r
    (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hr2, hr⟩, hright⟩))

end OMA.R_Erdos1052_erdos_1052_R5_H2_R3_H2_R1_H2_R1_H2_R1
