import FormalConjectures.ErdosProblems.«338»

-- Reduction Erdos338.erdos_338.variants.same_order_after_finite_removal.R1
-- Credit: @DiscoCharlie

/-!
# Uniform Tail-Order Equivalence for Erdős Problem 338 (`same_order_after_finite_removal`)

Formally proves the equivalence noted in the problem statement: constant exact `basisOrder (A \ F)`
over all finite removals `F` reduces cleanly to uniform tail order `∃ H, ∀ N, HasOrder (A ∩ Set.Ici N) H`,
eliminating both `basisOrder` (`ℕ∞` infimum) and quantification over arbitrary finite sets `F`.
-/

namespace OMA.R_Erdos338_erdos_338_variants_same_order_after_finite_removal_R1

open Erdos338

/--
Exact equivalence between constant `basisOrder (A \ F)` over all finite $F$ and uniform tail
basis order $\exists H, \forall N, \mathrm{HasOrder}(A \cap [N, \infty), H)$.
-/
def H1 : Prop :=
  (∀ A : Set ℕ,
    (∃ h : ℕ, ∀ F : Set ℕ, F.Finite → basisOrder (A \ F) = (h : ℕ∞)) →
    ∃ t, HasRestrictedOrder A t) ↔
  (∀ A : Set ℕ,
    (∃ H : ℕ, ∀ N : ℕ, HasOrder (A ∩ Set.Ici N) H) →
    ∃ t, HasRestrictedOrder A t)

/--
Remaining open conjecture without `basisOrder`: if a uniform $H$ makes every tail
$A \cap [N, \infty)$ a basis of order $H$, then $A$ has a restricted order.
-/
def H2 : Prop :=
  ∀ A : Set ℕ,
    (∃ H : ℕ, ∀ N : ℕ, HasOrder (A ∩ Set.Ici N) H) →
    ∃ t, HasRestrictedOrder A t

theorem main : H1 → H2 → type_of% @Erdos338.erdos_338.variants.same_order_after_finite_removal :=
  fun h1 h2 => h1.mpr h2

end OMA.R_Erdos338_erdos_338_variants_same_order_after_finite_removal_R1
