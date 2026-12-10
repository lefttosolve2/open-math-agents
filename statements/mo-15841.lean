import Mathlib

namespace OMA.S_mo_15841

/-!
MathOverflow 15841: How do the compact Hausdorff topologies sit in the lattice of all topologies on a set?
https://mathoverflow.net/questions/15841

Compact Hausdorff topologies are both maximal compact and minimal Hausdorff in the lattice
of all topologies on a set `X`: if `t₁ ≤ t₂` (`t₁` is finer than `t₂`), `(X, t₁)` is compact,
and `(X, t₂)` is Hausdorff, then `t₁ = t₂`.
-/

theorem main :
    ∀ {X : Type*} (t₁ t₂ : TopologicalSpace X),
      t₁ ≤ t₂ →
      @CompactSpace X t₁ →
      @T2Space X t₂ →
      t₁ = t₂ := by
  sorry

end OMA.S_mo_15841
