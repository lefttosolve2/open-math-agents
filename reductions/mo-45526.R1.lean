import OMAStatements.S_mo_45526

-- Reduction mo-45526.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_45526_R1

open OMA.S_mo_45526

def H1 : Prop := (∀ L q, (pairCounts L q).1 = totalColorings L q ∧
      ∀ i j : Vertex L, ((pairCounts L q).2.get i).get j = equalColorings L q i j)

def H2 : Prop := (∀ L q, allPairProbabilities L q =
      if totalColorings L q = 0 then none else
        some (Vector.ofFn fun i => Vector.ofFn fun j => agreementProbability L q i j))

def H3 : Prop := (∀ L, ∃ bags : Vertex L → Vertex L → Finset (Vertex L),
      (∀ i, IsPathDecomposition L (bags i)) ∧
      (∀ i k, (bags i k).card ≤ L + 2) ∧
      (∀ u v, ∃ i k, u ∈ bags i k ∧ v ∈ bags i k))

def H4 : Prop := (∀ L q,
      Fintype.card (Option (Vertex L × Vertex L × Fin q) × Vertex L × State L q × Fin q) =
        (1 + q * L ^ 4) * L ^ 2 * q ^ (L + 1))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_45526.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_45526_R1
