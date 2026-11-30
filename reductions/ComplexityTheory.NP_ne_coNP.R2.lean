import FormalConjectures.Millennium.PvsNP

/-!
# NP ≠ coNP from the intersection characterization

Unlike the Cook–Reckhow / proof-system reduction and the monomial-witness first-order
separation, this split uses the standard structural pair:

* `H1` — every language with both short proofs and short refutations is in `P`
* `H2` — `P` and `NP` differ

If `NP = coNP`, then `NP ∩ coNP = NP`, so `H1` forces `NP = P`, contradicting `H2`.
-/

namespace OMA.R_ComplexityTheory_NP_ne_coNP_R2

open ComplexityTheory

/-- Every language in both `NP` and `coNP` is polynomial-time decidable. -/
def H1 : Prop :=
  NP ∩ coNP = P

/-- The classes `P` and `NP` are unequal. -/
def H2 : Prop :=
  P ≠ NP

theorem main : H1 → H2 → type_of% @ComplexityTheory.NP_ne_coNP := by
  intro hInter hPNP hEq
  apply hPNP
  calc
    P = NP ∩ coNP := hInter.symm
    _ = NP ∩ NP := by rw [hEq]
    _ = NP := by simp

end OMA.R_ComplexityTheory_NP_ne_coNP_R2
