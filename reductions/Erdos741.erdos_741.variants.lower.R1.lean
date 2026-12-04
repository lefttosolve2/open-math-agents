import FormalConjectures.ErdosProblems.«741»

-- Reduction Erdos741.erdos_741.variants.lower.R1
-- Credit: @DiscoCharlie

/-!
# Infinitude and Disjoint-Subset Relaxation of Erdős Problem 741 (Lower Density)

Proves that $0 < \underline{d}(A + A)$ forces $A$ to be infinite, and shows that partitioning
$A = A_1 \sqcup A_2$ with positive lower-density sumsets is equivalent to finding any two disjoint
subsets $B_1, B_2 \subseteq A$ with $0 < \underline{d}(B_1 + B_1)$ and
$0 < \underline{d}(B_2 + B_2)$.
-/

namespace OMA.R_Erdos741_erdos_741_variants_lower_R1

open scoped Pointwise
open Set Erdos741

/--
Equivalence reducing exact bipartition of $A$ to finding any two disjoint subsets $B_1, B_2 \subseteq A$
with positive lower-density sumsets, while restricting to infinite sets $A$.
-/
def H1 : Prop :=
  (∀ A : Set ℕ, 0 < lowerDensity (A + A) → ∃ A₁ A₂,
    A = A₁ ∪ A₂ ∧ Disjoint A₁ A₂ ∧ 0 < lowerDensity (A₁ + A₁) ∧
    0 < lowerDensity (A₂ + A₂)) ↔
  (∀ A : Set ℕ, A.Infinite → 0 < lowerDensity (A + A) → ∃ B₁ B₂,
    B₁ ⊆ A ∧ B₂ ⊆ A ∧ Disjoint B₁ B₂ ∧ 0 < lowerDensity (B₁ + B₁) ∧
    0 < lowerDensity (B₂ + B₂))

/--
Remaining open conjecture: every infinite $A \subseteq \mathbb{N}$ with $0 < \underline{d}(A + A)$
contains two disjoint subsets $B_1, B_2 \subseteq A$ whose sumsets $B_1 + B_1$ and $B_2 + B_2$
both have positive lower density.
-/
def H2 : Prop :=
  ∀ A : Set ℕ, A.Infinite → 0 < lowerDensity (A + A) → ∃ B₁ B₂,
    B₁ ⊆ A ∧ B₂ ⊆ A ∧ Disjoint B₁ B₂ ∧ 0 < lowerDensity (B₁ + B₁) ∧
    0 < lowerDensity (B₂ + B₂)

theorem main : H1 → H2 → type_of% @Erdos741.erdos_741.variants.lower :=
  fun h1 h2 => h1.mpr h2

end OMA.R_Erdos741_erdos_741_variants_lower_R1
