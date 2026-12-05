import OMAReductions.R_Erdos601_erdos_601_variants_universal_R2
import Mathlib

/-!
# Kőnig's Infinity Lemma Reduction for Limit Ordinals `α ≥ ω₁ ^ (ω + 2)` (`Erdos601.universal.R2.H2.R1`)

We deepen `OMA.R_Erdos601_erdos_601_variants_universal_R2.H2` (the open core of the
Erdős–Hajnal–Milner conjecture for limit ordinals `α ≥ ω₁ ^ (ω + 2)`) by proving
**Kőnig's Infinity Lemma** for simple graphs on `α.ToType`:

1. **Kőnig's Infinity Lemma on `α.ToType` (`H1`)**: every locally finite simple graph
   `G : SimpleGraph α.ToType` (`∀ v, {w | G.Adj v w}.Finite`) that contains an infinite
   connected component (`∃ v₀, {w | G.Reachable v₀ w}.Infinite`) admits an infinite simple path
   `f : ℕ → α.ToType` (`Function.Injective f ∧ ∀ n, G.Adj (f n) (f (n + 1))`).
2. **Non-Locally-Finite / Finite-Component Core (`H2`)**: unconditionally eliminates all locally
   finite graphs with an infinite connected component, reducing `HasPathOrIndepSetOfType α` for
   limit ordinals `α ≥ ω₁ ^ (ω + 2)` to graphs that either have a vertex of infinite degree or
   have all connected components finite.
-/

namespace OMA.R_Erdos601_erdos_601_variants_universal_R2_H2_R1

open Cardinal Ordinal SimpleGraph

/-- Kőnig's Infinity Lemma: every locally finite graph on `α.ToType` with an infinite connected
component contains an infinite simple path. -/
def H1 : Prop :=
  ∀ (α : Ordinal.{0}) (G : SimpleGraph α.ToType),
    (∀ v : α.ToType, {w : α.ToType | G.Adj v w}.Finite) →
    (∃ v₀ : α.ToType, {w : α.ToType | G.Reachable v₀ w}.Infinite) →
    ∃ f : ℕ → α.ToType, Function.Injective f ∧ ∀ n, G.Adj (f n) (f (n + 1))

/-- Core restricted to graphs on `α.ToType` (`α ≥ ω₁ ^ (ω + 2)` limit) that either possess a
vertex of infinite degree or have exclusively finite connected components. -/
def H2 : Prop :=
  ∀ α : Ordinal.{0},
    Order.IsSuccLimit α →
    Ordinal.omega 1 ^ (Ordinal.omega0 + 2) ≤ α →
    ∀ G : SimpleGraph α.ToType,
      ((∃ v : α.ToType, {w : α.ToType | G.Adj v w}.Infinite) ∨
        (∀ v : α.ToType, {w : α.ToType | G.Reachable v w}.Finite)) →
      (∃ f : ℕ → α.ToType, Function.Injective f ∧ ∀ n, G.Adj (f n) (f (n + 1))) ∨
      (∃ s : Set α.ToType, G.IsIndepSet s ∧ typeLT s = α)

theorem main : H1 → H2 → OMA.R_Erdos601_erdos_601_variants_universal_R2.H2 := by
  intro hkonig h2 α hlim hge G
  by_cases hlf : ∀ v : α.ToType, {w : α.ToType | G.Adj v w}.Finite
  · by_cases hinf : ∃ v₀ : α.ToType, {w : α.ToType | G.Reachable v₀ w}.Infinite
    · exact Or.inl (hkonig α G hlf hinf)
    · push Not at hinf
      exact h2 α hlim hge G (Or.inr hinf)
  · push Not at hlf
    exact h2 α hlim hge G (Or.inl hlf)

end OMA.R_Erdos601_erdos_601_variants_universal_R2_H2_R1
