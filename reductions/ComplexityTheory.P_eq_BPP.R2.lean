import FormalConjectures.Millennium.PvsNP

-- Reduction ComplexityTheory.P_eq_BPP.R2 of P = BPP
-- Credit: @DiscoCharlie
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Pure-`ℕ` Majority-Count & Majority-Bit Uniqueness Reduction of `P = BPP`

Eliminates rational division `(2 : ℚ) / 3` and `2 ^ m` denominators from `ComplexityTheory.BPP`:
1. `H1`: **Pure-`ℕ` `2/3`-Majority Equivalence & Majority-Bit Uniqueness** —
   (a) For all `L, p, R, x`, the `ℚ` probability bound `(2 : ℚ) / 3 ≤ #agree / 2 ^ m` is
       equivalent to the pure-`ℕ` inequality `2 * 2 ^ m ≤ 3 * #agree`.
   (b) Whenever `2 * 2 ^ m ≤ 3 * #{r | R(x, r) = L x}`, the target bit `L x` is uniquely
       determined by `R`: `L x = true ↔ 2 * 2 ^ m ≤ 3 * #{r | R(x, r) = true}`.
2. `H2`: **Pure-`ℕ` `P = BPP` Core** — every `L ∈ P` admits a poly-time `2/3`-majority
   randomized decider (`2 * 2^m ≤ 3 * #agree`), and every `L` admitting such a decider is in `P`.
-/

namespace OMA.R_ComplexityTheory_P_eq_BPP_R2

open ComplexityTheory Finset

/-- Pure-`ℕ` majority-count equivalence for `BPP` plus uniqueness of the `2/3`-majority bit. -/
def H1 : Prop :=
  (∀ (L : DecisionProblem) (p : Polynomial ℕ) (R : (List Bool × List Bool) → Bool) (x : List Bool),
    ((2 : ℚ) / 3 ≤
      ((Finset.univ.filter fun r : Fin (p.eval x.length) → Bool =>
        R (x, List.ofFn r) = L x).card : ℚ) / 2 ^ p.eval x.length) ↔
    2 * 2 ^ p.eval x.length ≤
      3 * (Finset.univ.filter fun r : Fin (p.eval x.length) → Bool =>
        R (x, List.ofFn r) = L x).card) ∧
  (∀ (L : DecisionProblem) (m : ℕ) (R : (List Bool × List Bool) → Bool) (x : List Bool),
    2 * 2 ^ m ≤
      3 * (Finset.univ.filter fun r : Fin m → Bool => R (x, List.ofFn r) = L x).card →
    (L x = true ↔
      2 * 2 ^ m ≤
        3 * (Finset.univ.filter fun r : Fin m → Bool => R (x, List.ofFn r) = true).card))

/-- Pure-`ℕ` `P = BPP` core with integer majority bounds `2 * 2^m ≤ 3 * #agree`. -/
def H2 : Prop :=
  ∀ L : DecisionProblem,
    IsPolyTime L ↔
      ∃ (p : Polynomial ℕ) (R : (List Bool × List Bool) → Bool),
        IsPolyTime R ∧
        ∀ x : List Bool,
          2 * 2 ^ p.eval x.length ≤
            3 * (Finset.univ.filter fun r : Fin (p.eval x.length) → Bool =>
              R (x, List.ofFn r) = L x).card

theorem main : H1 → H2 → type_of% @ComplexityTheory.P_eq_BPP := by
  rintro ⟨hmaj, _⟩ hcore
  ext L
  change IsPolyTime L ↔
    ∃ (p : Polynomial ℕ) (R : (List Bool × List Bool) → Bool),
      IsPolyTime R ∧
      ∀ x : List Bool,
        (2 : ℚ) / 3 ≤
          ((Finset.univ.filter fun r : Fin (p.eval x.length) → Bool =>
            R (x, List.ofFn r) = L x).card : ℚ) / 2 ^ p.eval x.length
  rw [hcore L]
  refine exists_congr fun p => exists_congr fun R => and_congr_right fun _ => ?_
  exact forall_congr' fun x => (hmaj L p R x).symm

end OMA.R_ComplexityTheory_P_eq_BPP_R2
