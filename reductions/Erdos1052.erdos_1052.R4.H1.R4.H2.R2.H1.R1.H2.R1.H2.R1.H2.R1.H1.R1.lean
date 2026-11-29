import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1

open Finset

/-- Count repeated prime factors that occur as the least odd divisor of a shift
in one valuation class. The prime three is handled separately. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ e : ℕ,
    (n.primeFactors.filter (fun q => 3 < q ∧ q ^ 2 ∣ n ∧
      ∃ p ∈ n.primeFactors, n.factorization p = 1 ∧
        (p + 1).factorization 2 = e ∧ q = ((p + 1) / 2 ^ e).minFac)).card ≤ K

/-- An odd divisor selected from a nontrivial odd part must recur in the
ambient integer if the shift avoids its odd prime factors of exponent one. -/
def H2 : Prop :=
  ∀ n m : ℕ, 0 < n → 0 < m → m ∣ 2 * n →
    Nat.Coprime m (∏ q ∈ n.primeFactors.filter
      (fun r => r ≠ 2 ∧ n.factorization r = 1), q) →
    let e := m.factorization 2
    let q := (m / 2 ^ e).minFac
    m ≠ 2 ^ e → q ∈ n.primeFactors ∧ q ≠ 2 ∧ q ^ 2 ∣ n ∧ q ∣ m

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  rintro ⟨K, bound⟩ localize
  refine ⟨K + 1, ?_⟩
  intro n S hn _ _ _ T hT hd hc _ e he
  let Q := n.primeFactors.filter (fun q => 3 < q ∧ q ^ 2 ∣ n ∧
    ∃ p ∈ n.primeFactors, n.factorization p = 1 ∧
      (p + 1).factorization 2 = e ∧ q = ((p + 1) / 2 ^ e).minFac)
  refine ⟨insert 3 Q, (card_insert_le _ _).trans (Nat.add_le_add_right (bound n hn e) 1), ?_, ?_⟩
  · intro q hq
    rcases mem_insert.mp hq with rfl | h
    · decide
    · obtain ⟨hm, hgt, _⟩ := mem_filter.mp h
      exact ⟨Nat.prime_of_mem_primeFactors hm, by omega⟩
  · intro p hp
    by_cases h : p + 1 = 2 ^ e
    · exact Or.inl h
    right
    have hv := he p hp
    have hm := dvd_prod_of_mem (fun t : ℕ => t + 1) hp
    have loc := localize n (p + 1) hn.2 (by omega) (hm.trans hd) (hc.coprime_dvd_left hm)
    dsimp only at loc
    rw [hv] at loc
    obtain ⟨hq, hodd, hsq, hdiv⟩ := loc h
    let q := ((p + 1) / 2 ^ e).minFac
    refine ⟨q, ?_, hdiv⟩
    by_cases h3 : q = 3
    · exact mem_insert.mpr (Or.inl h3)
    have hprime : q.Prime := Nat.prime_of_mem_primeFactors hq
    have htwo := hprime.two_le
    have hne : q ≠ 2 := hodd
    obtain ⟨hpn, _, hexp⟩ := mem_filter.mp (hT hp)
    exact mem_insert_of_mem (mem_filter.mpr
      ⟨hq, by omega, hsq, p, hpn, hexp, hv, rfl⟩)

end OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
