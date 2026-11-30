import OMAReductions.R_Erdos64_erdos_64_R1_H2_R2_H2_R1
import Mathlib

/-!
# Order floor for the 4-regular C4-free C8-free step with a triangle (Erdos Problem 64)

Step Erdos64.erdos_64.R1.H2.R2.H2.R1.H2 concerns connected bridgeless 4-regular C4-free C8-free graphs with a triangle
and further local structure, on at least 18 vertices. An exhaustive nauty-geng enumeration of connected 4-regular
C4-free graphs (geng -c -f -d4 -D4) finds none on 5 to 14 vertices and 2, 1, 5, 64, 833, 15156 on 15 to 20 vertices,
and every one of them contains an 8-cycle. So the step has no instance on at most 20 vertices.

1. H1 (small orders): every connected 4-regular C4-free graph on at most 20 vertices contains an 8-cycle.
2. H2 (the core): the step with its order floor raised from 18 to 21.
-/

namespace OMA.R_Erdos64_erdos_64_R1_H2_R2_H2_R1_H2_R1

open SimpleGraph Finset

/-- Connected 4-regular C4-free graphs on at most 20 vertices contain an 8-cycle. -/
def H1 : Prop :=
  ∀ (W : Type) (H : SimpleGraph W) [Fintype W] [DecidableRel H.Adj],
    H.Connected → (∀ v, H.degree v = 4) →
    (∀ a x b y, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y) →
    Fintype.card W ≤ 20 → cycleGraph 8 ⊑ H

/-- The step on at least 21 vertices. -/
def H2 : Prop :=
  ∀ (W : Type) (H : SimpleGraph W) [Fintype W] [DecidableRel H.Adj],
    H.Connected → (∀ v, H.degree v = 4) →
    (∀ ⦃a b⦄, H.Adj a b → ¬ H.IsBridge s(a, b)) →
    (∃ a b c, H.Adj a b ∧ H.Adj b c ∧ H.Adj c a) →
    (∀ a x b y, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y) →
    ¬ cycleGraph 8 ⊑ H →
    (∃ u v : W, H.Adj u v ∧ ∀ w, ¬ (H.Adj u w ∧ H.Adj v w)) →
    (∃ v a b c : W, H.Adj v a ∧ H.Adj v b ∧ H.Adj v c ∧
      a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ ¬ H.Adj a b ∧ ¬ H.Adj b c ∧ ¬ H.Adj a c) →
    (∃ u v : W, u ≠ v ∧ ¬ H.Adj u v ∧ (∀ w, ¬ (H.Adj u w ∧ H.Adj w v)) ∧
      (∀ w z, ¬ (H.Adj u w ∧ H.Adj w z ∧ H.Adj z v))) →
    21 ≤ Fintype.card W →
    (¬ ∃ σ : H ≃g H, (∀ x, σ (σ x) = x) ∧ (∀ x, σ x ≠ x) ∧ (∀ x, ¬ H.Adj x (σ x))) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ H

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R1_H2_R2_H2_R1.H2 := by
  intro h1 h2 W H _ _ hc hd hb ht h4 h8 he hv hd4 h18 hs
  by_cases hsmall : Fintype.card W ≤ 20
  · exact absurd (h1 W H hc hd h4 hsmall) h8
  · exact h2 W H hc hd hb ht h4 h8 he hv hd4 (by omega) hs

end OMA.R_Erdos64_erdos_64_R1_H2_R2_H2_R1_H2_R1
