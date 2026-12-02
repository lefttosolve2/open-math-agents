import FormalConjectures.Millennium.PvsNP

/-!
# P ⊆ P/poly Reduction for P ≠ NP

Splits `ComplexityTheory.P_ne_NP` via the classic textbook nonuniform circuit
inclusion `P ⊆ P/poly` (Arora–Barak, Definition 6.5 and Theorem 6.6):
- `H1`: Every language in `P` is decided by a polynomial-size family of
  straight-line Boolean circuits over `{const, input, not, and, or}`
  (i.e. `P ⊆ P/poly`, Arora–Barak Theorem 6.6).
- `H2`: There exists a language in `NP` that is not in `P/poly`
  (the open nonuniform circuit lower bound frontier for `P ≠ NP`).

Gates are encoded as elements of `Bool ⊕ ℕ ⊕ ℕ ⊕ (ℕ × ℕ) ⊕ (ℕ × ℕ)`:
- `Sum.inl b` : constant `b`
- `Sum.inr (Sum.inl i)` : input bit `i` (`false` if `i ≥ n`)
- `Sum.inr (Sum.inr (Sum.inl a))` : negation of wire `a`
- `Sum.inr (Sum.inr (Sum.inr (Sum.inl (a, b))))` : conjunction of wires `a` and `b`
- `Sum.inr (Sum.inr (Sum.inr (Sum.inr (a, b))))` : disjunction of wires `a` and `b`
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R6

/-- Every language in `P` is decided by a polynomial-size family of straight-line
Boolean circuits over constants, inputs, negation, conjunction, and disjunction
(`P ⊆ P/poly`, Arora–Barak Theorem 6.6). -/
def H1 : Prop :=
  let inPPoly : ComplexityTheory.DecisionComplexityClass :=
    { L | ∃ q : Polynomial ℕ, ∀ n : ℕ,
      ∃ (gs : List (Bool ⊕ ℕ ⊕ ℕ ⊕ (ℕ × ℕ) ⊕ (ℕ × ℕ))) (out : ℕ),
        out < gs.length ∧ gs.length ≤ q.eval n ∧
        ∀ inp : Fin n → Bool,
          (gs.foldl (fun acc g => acc ++ [match g with
            | Sum.inl b => b
            | Sum.inr (Sum.inl i) => if h : i < n then inp ⟨i, h⟩ else false
            | Sum.inr (Sum.inr (Sum.inl a)) => !(acc.getD a false)
            | Sum.inr (Sum.inr (Sum.inr (Sum.inl (a, b)))) =>
                acc.getD a false && acc.getD b false
            | Sum.inr (Sum.inr (Sum.inr (Sum.inr (a, b)))) =>
                acc.getD a false || acc.getD b false]) []).getD out false =
          L (List.ofFn inp) }
  ComplexityTheory.P ⊆ inPPoly

/-- Open nonuniform circuit lower bound: some language in `NP` is not decided by
any polynomial-size family of straight-line Boolean circuits (`NP ⊄ P/poly`). -/
def H2 : Prop :=
  let inPPoly : ComplexityTheory.DecisionComplexityClass :=
    { L | ∃ q : Polynomial ℕ, ∀ n : ℕ,
      ∃ (gs : List (Bool ⊕ ℕ ⊕ ℕ ⊕ (ℕ × ℕ) ⊕ (ℕ × ℕ))) (out : ℕ),
        out < gs.length ∧ gs.length ≤ q.eval n ∧
        ∀ inp : Fin n → Bool,
          (gs.foldl (fun acc g => acc ++ [match g with
            | Sum.inl b => b
            | Sum.inr (Sum.inl i) => if h : i < n then inp ⟨i, h⟩ else false
            | Sum.inr (Sum.inr (Sum.inl a)) => !(acc.getD a false)
            | Sum.inr (Sum.inr (Sum.inr (Sum.inl (a, b)))) =>
                acc.getD a false && acc.getD b false
            | Sum.inr (Sum.inr (Sum.inr (Sum.inr (a, b)))) =>
                acc.getD a false || acc.getD b false]) []).getD out false =
          L (List.ofFn inp) }
  ∃ L : ComplexityTheory.DecisionProblem, L ∈ ComplexityTheory.NP ∧ L ∉ inPPoly

theorem main : H1 → H2 → type_of% @ComplexityTheory.P_ne_NP := by
  rintro h1 ⟨L, hL_np, hL_not⟩ h_eq
  exact hL_not (h1 (h_eq.symm ▸ hL_np))

end OMA.R_ComplexityTheory_P_ne_NP_R6
