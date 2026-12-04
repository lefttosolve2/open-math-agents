import FormalConjectures.ErdosProblems.«338»

-- Reduction Erdos338.erdos_338.variants.bounded_by_order.R1
-- Credit: @DiscoCharlie

/-!
# Monotone Positive-Set Reduction of Erdős Problem 338 (Restricted Order Bound)

Resolves the degenerate orders $h = 0, 1$, strips $0$ from $A$ via zero-invariance of `HasOrder`
and `HasRestrictedOrder`, and replaces $f$ with a monotone bounding function.
-/

namespace OMA.R_Erdos338_erdos_338_variants_bounded_by_order_R1

open Erdos338

/--
Equivalence reducing the existence of a uniform restricted-order bound $f(h)$ to a monotone
function $f$ on orders $h \ge 2$ and sets $A \subseteq \mathbb{N}$ with $0 \notin A$.
-/
def H1 : Prop :=
  (∃ f : ℕ → ℕ, ∀ (A : Set ℕ) (h : ℕ), HasOrder A h →
    (∃ t, HasRestrictedOrder A t) → HasRestrictedOrder A (f h)) ↔
  (∃ f : ℕ → ℕ, Monotone f ∧ ∀ (A : Set ℕ) (h : ℕ), 2 ≤ h → 0 ∉ A → HasOrder A h →
    (∃ t, HasRestrictedOrder A t) → HasRestrictedOrder A (f h))

/--
Remaining open conjecture: there exists a monotone function $f : \mathbb{N} \to \mathbb{N}$
bounding the restricted order of every positive-element basis $A$ of order $h \ge 2$ that admits
a restricted order.
-/
def H2 : Prop :=
  ∃ f : ℕ → ℕ, Monotone f ∧ ∀ (A : Set ℕ) (h : ℕ), 2 ≤ h → 0 ∉ A → HasOrder A h →
    (∃ t, HasRestrictedOrder A t) → HasRestrictedOrder A (f h)

theorem main : H1 → H2 → type_of% @Erdos338.erdos_338.variants.bounded_by_order :=
  fun h1 h2 => h1.mpr h2

end OMA.R_Erdos338_erdos_338_variants_bounded_by_order_R1
