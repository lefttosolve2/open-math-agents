import OMAStatements.S_mo_85957

-- Reduction mo-85957.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_85957_R1

open OMA.S_mo_85957

def H1 : Prop := (∀ (G : Type) [Group G] [Fintype G] (B : ℕ),
      CayleyFeasible G B ↔ HasFaithfulAtMost G B)

def H2 : Prop := (∀ (G : Type) [Group G] [Fintype G] [DecidableEq G] (t : ℕ)
      (R : Fin t → Action G) (_hR : Decomposes R)
      (K : Fin t → Finset G) (d : Fin t → ℕ)
      (_hK : ∀ i g, g ∈ K i ↔ (R i).act g = 1)
      (_hd : ∀ i, d i = (R i).degree) (B : ℕ),
      (tableAccept K d (Fintype.card G).log2 Finset.univ B = true ↔
        HasFaithfulAtMost G B) ∧
      (HasFaithfulAtMost G B ↔ ∃ l : List (Fin t), l.length ≤ (Fintype.card G).log2 ∧
        (l.map d).sum ≤ B ∧ ∀ g, (∀ i ∈ l, g ∈ K i) → g = 1))

def H3 : Prop := (∀ (t h : ℕ), Nat.card (Certificate t h) ≤ (t+1)^h)

def H4 : Prop := (∀ (d : ℕ) (U : Matrix (Fin d) (Fin d) ℂ), U.conjTranspose * U = 1 →
      (U.trace = (d:ℂ) ↔ U = 1))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_85957.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_85957_R1
