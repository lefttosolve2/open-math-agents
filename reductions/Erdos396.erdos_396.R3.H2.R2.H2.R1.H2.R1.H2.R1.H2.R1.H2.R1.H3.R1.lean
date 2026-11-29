import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

namespace OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1

open Finset
open scoped Classical

-- Few indices have fewer than t carries in any of the fixed prime bases.
def H1 : Prop :=
  ∀ k t D : ℕ, ∃ L : ℕ, ∀ N ≥ L,
    D * ((range N).filter fun n => ∃ p ≤ k, p.Prime ∧
      n.centralBinom.factorization p < t).card ≤ N

-- Large prime powers divide a shifted factor only on sparse residue classes.
def H2 : Prop :=
  ∀ k D : ℕ, ∃ t L : ℕ, ∀ N ≥ L,
    D * ((range N).filter fun n => ∃ i ≤ k, ∃ p ≤ k, p.Prime ∧
      t < (k.factorial * (n - i)).factorization p).card ≤ N

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
  classical
  intro carries tails k d
  obtain ⟨t, A, ha⟩ := tails k (2 * d)
  obtain ⟨B, hb⟩ := carries k t (2 * d)
  refine ⟨max A B, ?_⟩
  intro N hN
  specialize ha N (by omega)
  specialize hb N (by omega)
  let low := (range N).filter fun n => ∃ p ≤ k, p.Prime ∧
    n.centralBinom.factorization p < t
  let high := (range N).filter fun n => ∃ i ≤ k, ∃ p ≤ k, p.Prime ∧
    t < (k.factorial * (n - i)).factorization p
  change 2 * d * high.card ≤ N at ha
  change 2 * d * low.card ≤ N at hb
  apply le_trans (Nat.mul_le_mul_left d (card_le_card (t := low ∪ high) ?_))
  · apply le_trans (Nat.mul_le_mul_left d (card_union_le _ _))
    rw [Nat.mul_add]
    rw [Nat.mul_assoc] at ha hb
    omega
  · intro n hn
    obtain ⟨hr, i, hi, p, hp, hprime, hbad⟩ := mem_filter.mp hn
    apply mem_union.mpr
    by_cases h : n.centralBinom.factorization p < t
    · exact Or.inl (mem_filter.mpr ⟨hr, p, hp, hprime, h⟩)
    · exact Or.inr (mem_filter.mpr ⟨hr, i, hi, p, hp, hprime, by omega⟩)

end OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
