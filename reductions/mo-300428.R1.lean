import OMAStatements.S_mo_300428

-- Reduction mo-300428.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_300428_R1

open OMA.S_mo_300428

def H1 : Prop := ∀ {K : Type*} [Field K] [Algebra ℝ K] (D : Derivation ℝ K K), (∀ a : K, (D ∘ mult a) - (mult a ∘ D) = mult (D a))

def H2 : Prop := ∀ {K : Type*} [Field K] [Algebra ℝ K] (D : Derivation ℝ K K), (∀ a : K, (D ∘ mult a) 1 = D a ∧ (mult a ∘ D) 1 = 0)

def H3 : Prop := ∀ {K : Type*} [Field K] [Algebra ℝ K] (D : Derivation ℝ K K), (∀ a : K, D a ≠ 0 → mult (D a) ≠ mult a ∘ D)

def H4 : Prop := ∀ {K : Type*} [Field K] [Algebra ℝ K] (D : Derivation ℝ K K), (∀ {n : ℕ}, 0 < n → ∀ (A : Matrix (Fin n) (Fin n) K) (x : Fin n → K),
      act (systemOp D A) x = 0 ↔ (fun i => D (x i)) = A.mulVec x)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_300428.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_300428_R1
