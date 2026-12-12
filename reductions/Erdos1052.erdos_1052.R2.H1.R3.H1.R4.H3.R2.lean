import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R4

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R4_H3_R2

open Finset
open scoped Classical

-- Deleting all vertices of positive indegree costs at most B contributors
-- in any incoming neighbourhood of a directed graph.
def H1 : Prop :=
  ∀ (V : Finset ℕ) (E : ℕ → ℕ → Prop) (B r : ℕ),
    (V.filter (fun q => ∃ p ∈ V, E p q)).card ≤ B →
    ∃ T ⊆ V, (∀ p ∈ T, E p r ∧ ∀ q ∈ V, ¬ E q p) ∧
      (V.filter (fun p => E p r)).card ≤ T.card + B

-- Bound a family of primitive contributors with no incoming primitive divisor
-- relation from any repeated odd component.
def H2 : Prop :=
  ∀ B : ℕ, ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let E := fun (p r : ℕ) =>
      r ∣ p ^ n.factorization p + 1 ∧ orderOf (p : ZMod r) = 2 * n.factorization p
    4 ≤ S.card → (R.filter (fun q => ∃ p ∈ R, E p q)).card ≤ B →
    ∀ r ∈ R, B < n.factorization r → ∀ T ⊆ R,
      (∀ p ∈ T, E p r ∧ ∀ q ∈ R, ¬ E q p) → T.card ≤ C

set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R4.H3 := by
  classical
  intro extract bound B
  obtain ⟨C, hC⟩ := bound B
  refine ⟨C + B, ?_⟩
  intro n hn
  dsimp only
  intro four hits r hr high
  let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  let E := fun (p r : ℕ) =>
    r ∣ p ^ n.factorization p + 1 ∧ orderOf (p : ZMod r) = 2 * n.factorization p
  have hx : (R.filter (fun q => ∃ p ∈ R, E p q)).card ≤ B := by
    convert hits using 1 <;> congr 2
  obtain ⟨T, sub, sources, count⟩ := extract R E B r (by convert hx using 1 <;> congr 2)
  convert count.trans (Nat.add_le_add_right (hC n hn four hits r hr high T sub sources) B) using 1 <;> congr 2

end OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R4_H3_R2
