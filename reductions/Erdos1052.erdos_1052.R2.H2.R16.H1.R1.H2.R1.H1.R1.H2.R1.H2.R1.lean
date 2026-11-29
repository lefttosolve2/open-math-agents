import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R16_H1_R1_H2_R1_H1_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R16_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
open scoped Classical

def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) → c ≠ 3^7 →
    ∃ K : ℕ, ∀ a : ℕ, 5 ≤ a →
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
      ∀ S : Finset ℕ, 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
        (∀ p ∈ S, p.Prime ∧ ¬p∣b) →
        u*(∏ p ∈ S, (1+p)) = (2*b)*∏ p ∈ S, p →
        (S.filter (fun q => ∃ p ∈ S, (∃ k : ℕ, p+1 = 2^k) ∧ p < q ∧ p ∣ 1+q)).card ≤ K

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) → c ≠ 3^7 →
    ∃ K : ℕ, ∀ a : ℕ, 5 ≤ a →
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
      ∀ S : Finset ℕ, 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
        (∀ p ∈ S, p.Prime ∧ ¬p∣b) →
        u*(∏ p ∈ S, (1+p)) = (2*b)*∏ p ∈ S, p →
        ∀ q ∈ S, (S.filter (fun p => (∃ k : ℕ, p+1 = 2^k) ∧ p < q ∧ p ∣ 1+q)).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R16_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  classical
  intro sources fibers c hc hf he
  obtain ⟨L, hL⟩ := sources c hc hf he
  obtain ⟨M, hM⟩ := fibers c hc hf he
  refine ⟨L*M, ?_⟩
  intro a ha
  dsimp only
  intro S hs hsub hp eqn
  let Q := S.filter (fun q => ∃ p ∈ S, (∃ k : ℕ, p+1 = 2^k) ∧ p < q ∧ p ∣ 1+q)
  let F := fun q : ℕ => S.filter (fun p => (∃ k : ℕ, p+1 = 2^k) ∧ p < q ∧ p ∣ 1+q)
  have cover : S.filter (fun p => (∃ k : ℕ, p+1 = 2^k) ∧ ∃ q ∈ S, p < q ∧ p ∣ 1+q) ⊆
      Q.biUnion F := by
    intro p h
    obtain ⟨hS, hm, q, hq, hlt, hd⟩ := Finset.mem_filter.mp h
    exact Finset.mem_biUnion.mpr ⟨q, Finset.mem_filter.mpr ⟨hq, p, hS, hm, hlt, hd⟩,
      Finset.mem_filter.mpr ⟨hS, hm, hlt, hd⟩⟩
  calc
    _ ≤ (Q.biUnion F).card := Finset.card_le_card cover
    _ ≤ ∑ q ∈ Q, (F q).card := Finset.card_biUnion_le
    _ ≤ ∑ _q ∈ Q, M := Finset.sum_le_sum fun q hq =>
      hM a ha S hs hsub hp eqn q (Finset.mem_filter.mp hq).1
    _ = Q.card*M := by simp
    _ ≤ L*M := Nat.mul_le_mul_right M (hL a ha S hs hsub hp eqn)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R16_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
