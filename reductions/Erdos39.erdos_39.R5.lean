import FormalConjectures.ErdosProblems.«39»

-- Reduction Erdos39.erdos_39.R5 of Erdos Problem 39
-- Credit: @meat-daemon-404
-- Reduces to existence of an infinite Sidon set dense on dyadic scales (H1) plus dyadic interpolation to atTop BigO (H2).

namespace OMA.R_Erdos39_erdos_39_R5

open Filter

def SidonDyadicDense (A : Set ℕ) : Prop :=
  ∀ ε > (0 : ℝ), ∃ C > (0 : ℝ), ∀ᶠ k : ℕ in atTop,
    ((2 ^ k : ℕ) : ℝ) ^ (1 / 2 - ε) ≤ C * (((Set.Icc 1 (2 ^ k)) ∩ A).ncard : ℝ)

-- H1: Existence of an infinite Sidon set with N^(1/2 - eps) density along dyadic checkpoints.
def H1 : Prop :=
  ∃ A : Set ℕ, A.Infinite ∧ IsSidon A ∧ SidonDyadicDense A

-- H2: Dyadic density implies the full asymptotic lower bound for all N via monotonicity.
def H2 : Prop :=
  ∀ (A : Set ℕ), SidonDyadicDense A →
    ∀ ε > (0 : ℝ),
      (· ^ (1 / 2 - ε) : ℕ → ℝ) =O[atTop] fun N => (((Set.Icc 1 N) ∩ A).ncard : ℝ)

theorem main : H1 → H2 → type_of% @Erdos39.erdos_39 := by
  intro h1 h2
  obtain ⟨A, hAinf, hAsid, hdyad⟩ := h1
  exact ⟨A, hAinf, hAsid, h2 A hdyad⟩

end OMA.R_Erdos39_erdos_39_R5
