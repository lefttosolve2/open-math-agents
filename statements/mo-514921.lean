import Mathlib

/-!
# Blind man’s binge

Source: https://mathoverflow.net/questions/514921
Credit: @bufoproover

For each integer N ≥ 2, Kevin prepares N vodka shots and N tequila shots.
Blindfolded Alice and Bob alternate turns, starting with Alice. On each turn
Kevin selects one of the remaining shots uniformly at random. The player
chooses whether to drink or pass without knowing the type of the offered shot.
If the player drinks, only that player learns its type. If the player passes,
Kevin drinks it and announces its type to both players. Both players know
which action was taken.

Scores start at zero. A vodka shot drunk by Alice adds one to her score,
and a tequila shot subtracts one. Bob instead gains one for tequila and
loses one for vodka. A pass changes neither score. After all 2N shots have
been consumed, Alice receives payoff 1 if her score is higher, −1 if Bob’s
is higher, and 0 if the scores are tied. Bob receives the opposite payoff.

What is the value of the game for Alice under behavioural strategies?
Turns are indexed from 0 to 2N − 1, with Alice on even turns and Bob on odd
turns. True denotes vodka for shot types and drink for actions. The shot
order is uniform among orders with exactly N vodka shots. A behavioural
strategy assigns a drink probability in [0, 1] to the current turn and
the ordered record of past actions, public announcements, and the
player’s own privately observed shot types. Pass has the complementary
probability.

The statement evaluates both the lower and upper values for Alice.
The right-hand side is a finite rational formula: add 2 to each entry of
the deterministic-plan payoff matrix, form the inequalities x ≥ 0 and
Σₐ M(a,b)xₐ ≥ 1 for every Bob plan b, and use Cramer’s rule for each square
selection of active constraints. Take the largest reciprocal of Σₐ xₐ
among the feasible nonsingular selections, with 0 included in the
maximum, and subtract 2.
-/

namespace OMA.S_mo_514921

open scoped BigOperators

abbrev Turn (N : ℕ) := Fin (2 * N)

abbrev History (N : ℕ) :=
  Turn N × (Turn N → Option (Bool × Option Bool))

abbrev Strategy (N : ℕ) := History N → Set.Icc (0 : ℝ) 1

abbrev PurePlan (N : ℕ) := History N → Bool

noncomputable def balancedOrders (N : ℕ) : Finset (Turn N → Bool) := by
  classical
  exact Finset.univ.filter fun w =>
    (Finset.univ.filter fun i : Turn N => w i = true).card = N

def observedHistory {N : ℕ} (w d : Turn N → Bool) (i : Turn N) : History N :=
  (i, fun j =>
    if j.val < i.val then
      some (d j, if d j = false ∨ j.val % 2 = i.val % 2 then some (w j) else none)
    else none)

def terminalPayoff {N : ℕ} (w d : Turn N → Bool) : ℤ :=
  let alice : ℤ := ∑ i : Turn N,
    if i.val % 2 = 0 ∧ d i = true then
      if w i = true then 1 else -1
    else 0
  let bob : ℤ := ∑ i : Turn N,
    if i.val % 2 = 1 ∧ d i = true then
      if w i = true then -1 else 1
    else 0
  if bob < alice then 1 else if alice < bob then -1 else 0

noncomputable def expectedPayoff {N : ℕ} (a b : Strategy N) : ℝ := by
  classical
  exact
    (∑ w ∈ balancedOrders N, ∑ d : Turn N → Bool,
      (∏ i : Turn N,
        let h := observedHistory (N := N) w d i
        let p : ℝ := if i.val % 2 = 0 then (a h).val else (b h).val
        if d i = true then p else 1 - p) *
        (terminalPayoff (N := N) w d : ℝ)) / ((balancedOrders N).card : ℝ)

noncomputable def shiftedPayoff {N : ℕ} (a b : PurePlan N) : ℚ := by
  classical
  exact 2 +
    (∑ w ∈ balancedOrders N, ∑ d : Turn N → Bool,
      if ∀ i : Turn N,
          d i = (if i.val % 2 = 0 then a else b) (observedHistory (N := N) w d i)
      then (terminalPayoff (N := N) w d : ℚ)
      else 0) / ((balancedOrders N).card : ℚ)

abbrev ConstraintSelection (N : ℕ) :=
  PurePlan N → Sum (PurePlan N) (PurePlan N)

noncomputable def selectionValue {N : ℕ} (s : ConstraintSelection N) : ℚ := by
  classical
  let A : Matrix (PurePlan N) (PurePlan N) ℚ := Matrix.of fun i j =>
    match s i with
    | Sum.inl k => if j = k then 1 else 0
    | Sum.inr b => shiftedPayoff (N := N) j b
  let rhs : PurePlan N → ℚ := fun i =>
    match s i with
    | Sum.inl _ => 0
    | Sum.inr _ => 1
  let x : PurePlan N → ℚ := fun j => Matrix.cramer A rhs j / A.det
  exact
    if A.det ≠ 0 ∧ (∀ a : PurePlan N, 0 ≤ x a) ∧
        (∀ b : PurePlan N, 1 ≤ ∑ a : PurePlan N, shiftedPayoff (N := N) a b * x a)
    then (∑ a : PurePlan N, x a)⁻¹
    else 0

noncomputable def exactValue (N : ℕ) : ℚ := by
  classical
  letI : Fintype (PurePlan N) := inferInstance
  letI : Fintype (Sum (PurePlan N) (PurePlan N)) :=
    instFintypeSum (PurePlan N) (PurePlan N)
  letI : DecidableEq (PurePlan N) := Classical.decEq _
  let selections : Finset (ConstraintSelection N) :=
    Fintype.piFinset (α := PurePlan N)
      (δ := fun _ => Sum (PurePlan N) (PurePlan N))
      (fun _ => Finset.univ)
  let candidates : Finset ℚ :=
    insert 0 (selections.image (selectionValue (N := N)))
  exact candidates.max' (by simp [candidates]) - 2

theorem main : ∀ (N : ℕ), 2 ≤ N →
    (⨆ a : Strategy N, ⨅ b : Strategy N, expectedPayoff (N := N) a b) =
        (exactValue N : ℝ) ∧
    (⨅ b : Strategy N, ⨆ a : Strategy N, expectedPayoff (N := N) a b) =
        (exactValue N : ℝ) := by
  sorry

end OMA.S_mo_514921
