import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1

-- For odd p the unitary divisor product accounts for the full p-adic valuation.
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ p : ℕ, p.Prime → p ≠ 2 →
    ∑ q ∈ n.primeFactors, (1 + q ^ n.factorization q).factorization p = n.factorization p

-- Removing a single exponent and residue class leaves almost all of the valuation.
def H2 : Prop :=
  ∃ K B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).card →
    ∀ p : ℕ, p.Prime → p ≠ 2 → p % 8 = 1 → B < n.factorization p →
      ∀ e : ℕ, K < e → ∀ a : ℕ,
        n.factorization p ≤ B + ∑ q ∈ n.primeFactors.filter
          (fun q => n.factorization q ≠ e ∨ q % p ≠ a),
          (1 + q ^ n.factorization q).factorization p

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  rintro hbalance ⟨K, B, houtside⟩
  refine ⟨K, B, ?_⟩
  intro n hn hfour p hp hodd hmod hlarge e he a
  let S := (n.primeFactors.filter (fun q => q ≠ p ∧ p ∣ 1 + q ^ e ∧
    n.factorization q = e)).filter (fun q => q % p = a)
  let T := n.primeFactors.filter (fun q => n.factorization q ≠ e ∨ q % p ≠ a)
  let w := fun q : ℕ => (1 + q ^ n.factorization q).factorization p
  have hs (q) (hq : q ∈ S) :
      q ∈ n.primeFactors ∧ q ≠ p ∧ p ∣ 1 + q ^ e ∧ n.factorization q = e ∧ q % p = a := by
    simpa [S, and_assoc] using hq
  have hd : Disjoint S T := by
    refine Finset.disjoint_left.mpr ?_
    intro q hq ht
    have hx := hs q hq
    have hy := (Finset.mem_filter.mp ht).2
    exact hy.elim (fun h => h hx.2.2.2.1) (fun h => h hx.2.2.2.2)
  have hsub : S ∪ T ⊆ n.primeFactors := by
    intro q hq
    exact (Finset.mem_union.mp hq).elim (fun h => (hs q h).1) (fun h => (Finset.mem_filter.mp h).1)
  have hcard : S.card ≤ ∑ q ∈ S, w q := by
    calc
      S.card = ∑ _q ∈ S, 1 := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro q hq
        have hx := hs q hq
        change 1 ≤ (1 + q ^ n.factorization q).factorization p
        rw [hx.2.2.2.1]
        exact Nat.Prime.factorization_pos_of_dvd hp (by omega) hx.2.2.1
  have hsum : (∑ q ∈ S, w q) + (∑ q ∈ T, w q) ≤ n.factorization p := by
    rw [← Finset.sum_union hd, ← hbalance n hn p hp hodd]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intros; exact Nat.zero_le _)
  have hout : n.factorization p ≤ B + ∑ q ∈ T, w q :=
    houtside n hn hfour p hp hodd hmod hlarge e he a
  change S.card ≤ B
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
