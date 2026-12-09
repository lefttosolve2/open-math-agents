import OMAReductions.R_mo_75585_R1
import Mathlib

/-!
# Step `mo-75585.R1.H2`: the inequality and the equality characterisation

`H2` of that reduction is the open tail of the union-closed question: for `F` a family of `C(n,k)` many
`k`-sets whose union has **more** than `n` points, both of

* the **inequality** `Σ_{j=k}^{n} C(n,j) ≤ |gen F|`, and
* the **equality characterisation** `|gen F| = Σ_{j=k}^{n} C(n,j) ↔ F = all k-subsets of some n-set`,

hold. The conjunction sits in the **conclusion** (after the quantifiers), so it splits cleanly into those two
claims — which R1's own header already treats as distinct ("the inequality, and that equality never
happens there"):

* `H1` — the inequality: the Kruskal–Katona-type lower bound on `|gen F|`;
* `H2` — the equality characterisation: equality forces `F` to be the complete `k`-layer of an `n`-set.

They are different obligations: the inequality is a counting bound, whereas the characterisation is a rigidity
statement about the extremal families, and in the open range it asserts that equality *never* happens. A proof
of the bound says nothing about rigidity, and a rigidity proof says nothing about the bound.
-/

-- Reduction mo-75585.R1.H2.R1 of step mo-75585.R1.H2
-- Credit: @thread3d

namespace OMA.R_mo_75585_R1_H2_R1

open OMA.S_mo_75585

/-- The inequality half. -/
def H1 : Prop :=
  ∀ n k : ℕ, 1 ≤ k → k ≤ n → ∀ F : Finset (Finset ℕ),
    F.card = n.choose k → (∀ A ∈ F, A.card = k) → n < (F.sup id).card →
    ∑ j ∈ Finset.Icc k n, n.choose j ≤ (gen F).card

/-- The equality-characterisation half. -/
def H2 : Prop :=
  ∀ n k : ℕ, 1 ≤ k → k ≤ n → ∀ F : Finset (Finset ℕ),
    F.card = n.choose k → (∀ A ∈ F, A.card = k) → n < (F.sup id).card →
    ((gen F).card = ∑ j ∈ Finset.Icc k n, n.choose j ↔
      ∃ T : Finset ℕ, T.card = n ∧ F = Finset.powersetCard k T)

theorem main : H1 → H2 → OMA.R_mo_75585_R1.H2 := by
  intro h1 h2 n k hk hkn F hF hA hU
  exact ⟨h1 n k hk hkn F hF hA hU, h2 n k hk hkn F hF hA hU⟩

end OMA.R_mo_75585_R1_H2_R1
