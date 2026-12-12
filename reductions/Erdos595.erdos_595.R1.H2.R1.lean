import OMAReductions.R_Erdos595_erdos_595_R1
import Mathlib

/-!
# Automatic Infinitude & Cardinality-Threshold Reduction (`Erdos595.R1.H2.R1`)

We deepen `OMA.R_Erdos595_erdos_595_R1.H2` (the continuum-codegree-bounded layer-cover formulation
of Erdős–Hajnal Problem 595) by eliminating the explicit `Infinite V` requirement and translating
the common-neighborhood embedding condition into a cardinal bound `≤ Cardinal.continuum`:

1. **Ramsey-Forced Infinitude & Continuum-Embedding Criterion (`H1`)**:
   - **(Automatic Infinitude)**: any graph `X : SimpleGraph V` with the countable triangle-Ramsey
     property (`∀ c : X.EdgeLabeling ℕ, ∃ n, ¬ (c.labelGraph n).CliqueFree 3`) must have
     `Infinite V` (otherwise `Sym2 V` injects into `ℕ`, yielding an injective edge coloring whose
     monochromatic classes each have at most one edge and hence are triangle-free);
   - **(Continuum Cardinal Criterion)**: for any type `α : Type`, `Cardinal.mk α ≤ Cardinal.continuum`
     implies `Nonempty (α ↪ (ℕ → Bool))`.
2. **Cardinal-Bounded Ramsey Core (`H2`)**: removes the `Infinite V` obligation and expresses
   the layer codegree constraint directly as `Cardinal.mk {w | (F n).Adj a w ∧ (F n).Adj b w} ≤ Cardinal.continuum`.
-/

namespace OMA.R_Erdos595_erdos_595_R1_H2_R1

open SimpleGraph Cardinal

/-- Any countably triangle-Ramsey graph is automatically infinite, and any type of cardinality
at most `continuum` embeds into `ℕ → Bool`. -/
def H1 : Prop :=
  (∀ (V : Type) (X : SimpleGraph V),
    (∀ c : X.EdgeLabeling ℕ, ∃ n, ¬ (c.labelGraph n).CliqueFree 3) → Infinite V) ∧
  (∀ (α : Type), Cardinal.mk α ≤ Cardinal.continuum → Nonempty (α ↪ (ℕ → Bool)))

/-- Core without `Infinite V`, with layer codegrees bounded by `Cardinal.continuum`. -/
def H2 : Prop :=
  ∃ (V : Type) (X : SimpleGraph V),
    (∀ c : X.EdgeLabeling ℕ, ∃ n, ¬ (c.labelGraph n).CliqueFree 3) ∧
    ∃ F : ℕ → SimpleGraph V,
      (∀ n a b, (F n).Adj a b →
        Cardinal.mk {w : V | (F n).Adj a w ∧ (F n).Adj b w} ≤ Cardinal.continuum) ∧
      ∀ s : Finset V, X.IsNClique 4 s → ∃ n, ∃ a ∈ s, ∃ b ∈ s, (F n).Adj a b

theorem main : H1 → H2 → OMA.R_Erdos595_erdos_595_R1.H2 := by
  rintro ⟨hinf, hcard⟩ ⟨V, X, hram, F, hcodeg, hhit⟩
  exact ⟨V, hinf V X hram, X, hram, F, fun n a b hab => hcard _ (hcodeg n a b hab), hhit⟩

end OMA.R_Erdos595_erdos_595_R1_H2_R1
