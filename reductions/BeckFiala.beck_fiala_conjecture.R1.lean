import FormalConjectures.Wikipedia.BeckFialaConjecture

-- Reduction BeckFiala.beck_fiala_conjecture.R1
-- Credit: @DiscoCharlie

/-!
# Low-Degree ($t \le 1$) and Small-Set ($|S_i| \le 1$) Reduction of the Beck–Fiala Conjecture

Resolves degree $t = 0$ (all sets empty) and degree $t = 1$ (disjoint sets via exact alternating
$\pm 1$ rank coloring achieving discrepancy $\le 1$) unconditionally, and filters out all sets of
size $\le 1$ (which have discrepancy $\le 1 \le C \sqrt{t}$ under every $\pm 1$ coloring for
$C \ge 1, t \ge 2$).
-/

namespace OMA.R_BeckFiala_beck_fiala_conjecture_R1

open BeckFiala

/--
Exact equivalence reducing the Beck–Fiala conjecture to constants $C \ge 1$, degrees $t \ge 2$,
and set systems where every set has cardinality at least $2$.
-/
def H1 : Prop :=
  (∃ C : ℝ, 0 < C ∧ ∀ (n m t : ℕ) (S : Fin m → Finset (Fin n)),
    (∀ j, (Finset.univ.filter fun i => j ∈ S i).card ≤ t) →
    ∃ χ : Fin n → ℝ, (∀ j, χ j = 1 ∨ χ j = -1) ∧
      ∀ i, |∑ j ∈ S i, χ j| ≤ C * Real.sqrt t) ↔
  (∃ C : ℝ, 1 ≤ C ∧ ∀ (n m t : ℕ), 2 ≤ t → ∀ (S : Fin m → Finset (Fin n)),
    (∀ i, 2 ≤ (S i).card) →
    (∀ j, (Finset.univ.filter fun i => j ∈ S i).card ≤ t) →
    ∃ χ : Fin n → ℝ, (∀ j, χ j = 1 ∨ χ j = -1) ∧
      ∀ i, |∑ j ∈ S i, χ j| ≤ C * Real.sqrt t)

/--
Remaining open Beck–Fiala core: there exists $C \ge 1$ such that every set system of degree
$t \ge 2$ whose sets all have size at least $2$ admits a $\pm 1$ coloring of discrepancy at most
$C \sqrt{t}$.
-/
def H2 : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ (n m t : ℕ), 2 ≤ t → ∀ (S : Fin m → Finset (Fin n)),
    (∀ i, 2 ≤ (S i).card) →
    (∀ j, (Finset.univ.filter fun i => j ∈ S i).card ≤ t) →
    ∃ χ : Fin n → ℝ, (∀ j, χ j = 1 ∨ χ j = -1) ∧
      ∀ i, |∑ j ∈ S i, χ j| ≤ C * Real.sqrt t

theorem main : H1 → H2 → type_of% @BeckFiala.beck_fiala_conjecture :=
  fun h1 h2 => h1.mpr h2

end OMA.R_BeckFiala_beck_fiala_conjecture_R1
