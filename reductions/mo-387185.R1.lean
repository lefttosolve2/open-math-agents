import OMAStatements.S_mo_387185

-- Reduction mo-387185.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_387185_R1

open OMA.S_mo_387185

def H1 : Prop := ∀ (m : ℕ), (∀ i : Fin m,
      (Finset.univ.filter (fun j : Fin (m+1) => A m i j ≠ 0)).card ≤ 2)

def H2 : Prop := ∀ (m : ℕ), (∀ j : Fin (m+1),
      (Finset.univ.filter (fun i : Fin m => A m i j ≠ 0)).card ≤ 2)

def H3 : Prop := ∀ (m : ℕ), (∀ v : Fin (m+1) → ℤ, (A m).mulVec v = 0 →
      ∃ c : ℤ, v = c • g m)

def H4 : Prop := ∀ (m : ℕ), (∀ v : Fin (m+1) → ℤ, (A m).mulVec v = 0 → v ≠ 0 →
      (∑ i : Fin (m+1), (v i)^2) ≥ (4 : ℤ)^m) ∧ (A m).mulVec (g m) = 0

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_387185.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_387185_R1
