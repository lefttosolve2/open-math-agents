import FormalConjectures.ErdosProblems.«338»

-- Reduction Erdos338.erdos_338.variants.basis_after_finite_removal.R1
-- Credit: @DiscoCharlie

/-!
# Tail-Basis Reduction of Erdős Problem 338 (`basis_after_finite_removal`)

Shows that $A \setminus F$ being an asymptotic basis for every finite set $F$ is equivalent to
every tail $A \cap [N, \infty)$ being a basis, and forces $A$ to be infinite while permitting
zero-stripping ($0 \notin A$).
-/

namespace OMA.R_Erdos338_erdos_338_variants_basis_after_finite_removal_R1

open Erdos338

/--
Equivalence replacing arbitrary finite removals $A \setminus F$ by tail sets $A \cap [N, \infty)$,
together with infinitude of $A$ and zero-stripping ($0 \notin A$).
-/
def H1 : Prop :=
  (∀ A : Set ℕ, (∀ F : Set ℕ, F.Finite → ∃ h, HasOrder (A \ F) h) →
    ∃ t, HasRestrictedOrder A t) ↔
  (∀ A : Set ℕ, A.Infinite → 0 ∉ A → (∀ N : ℕ, ∃ h, HasOrder (A ∩ Set.Ici N) h) →
    ∃ t, HasRestrictedOrder A t)

/--
Remaining open conjecture: every infinite set $A \subseteq \mathbb{N} \setminus \{0\}$ such that
every tail $A \cap [N, \infty)$ is an asymptotic basis admits a restricted order.
-/
def H2 : Prop :=
  ∀ A : Set ℕ, A.Infinite → 0 ∉ A → (∀ N : ℕ, ∃ h, HasOrder (A ∩ Set.Ici N) h) →
    ∃ t, HasRestrictedOrder A t

theorem main : H1 → H2 → type_of% @Erdos338.erdos_338.variants.basis_after_finite_removal :=
  fun h1 h2 => h1.mpr h2

end OMA.R_Erdos338_erdos_338_variants_basis_after_finite_removal_R1
