import OMAReductions.R_arxiv_2610_17884_R1
import Mathlib

/-!
# A bounded obstruction for the stable Kneser colouring conjecture

Credit: @tyagishubham177
Source: https://arxiv.org/abs/2610.17884, Conjecture 1.3
Related decomposition: Kiselev and Kupavskii, https://arxiv.org/abs/2012.14528

Remove colours with a common point, then put at most max(k,r^2) pairs
per colour in an auxiliary graph. Keep small random local minima.
For residual classes the conditional probability of hitting every
witness can be bounded by exposing at most k fresh bits per round.
-/

namespace OMA.R_arxiv_2610_17884_R1_H2_R1

open Finset
open scoped Classical

/-- A conditional hitting probability after forcing S in and T out.
With one point forced, r more successful rounds are necessary. -/
def H1 : Prop :=
  ∀ (m k r : ℕ) (p : ℝ), 0 ≤ p → p ≤ 1 →
    ∀ (w : Finset (Fin m) → Finset (Fin m) → ℝ) (x : Fin m),
    ((∀ S T, 0 ≤ w S T ∧ w S T ≤ 1) ∧
    (∀ (S T : Finset (Fin m)) (x : Fin m), x ∉ S → x ∉ T →
      w S T = p * w (insert x S) T + (1-p) * w S (insert x T)) ∧
    (∀ S : Finset (Fin m), S.card ≤ r → ∃ E : Finset (Fin m), E.card ≤ k ∧ Disjoint E S ∧
      ∀ T : Finset (Fin m), E ⊆ T → w S T = 0)) →
    w {x} ∅ ≤ (1 - (1-p)^k)^r

/-- Local minima and deletion. Charge the expected loss to the worst
conditional hitting probability at a member of a fixed witness. -/
def H2 : Prop :=
  ∀ (k m : ℕ), 2 ≤ k → 4*k-2 ≤ m →
    ∀ (H : SimpleGraph (Fin m)) (F : Fin (m-2*k+1) → Finset (Finset (Fin m))),
    (¬ H.Connected ∧
    (∃ C : H.ConnectedComponent, ∃ l : ℕ, 4*k-3 ≤ l ∧
      Nonempty (C.toSimpleGraph ≃g SimpleGraph.cycleGraph l)) ∧
    (∀ C : H.ConnectedComponent,
      (∃ l : ℕ, 0 < l ∧ Nonempty (C.toSimpleGraph ≃g SimpleGraph.pathGraph l)) ∨
      (∃ l : ℕ, 4*k-3 ≤ l ∧ Nonempty (C.toSimpleGraph ≃g SimpleGraph.cycleGraph l))) ∧
    (∀ i, ∀ A ∈ F i, A.card = k ∧ H.IsIndepSet (A : Set (Fin m))) ∧
    (∀ i, ∀ A ∈ F i, ∀ B ∈ F i, ¬ Disjoint A B) ∧
    (∀ i, ∀ x : Fin m, ∃ A ∈ F i, x ∉ A) ∧
    (∀ A : Finset (Fin m), A.card = k → H.IsIndepSet (A : Set (Fin m)) → ∃ i, A ∈ F i)) →
    ∀ (r : ℕ) (p : ℝ), 0 ≤ p → p ≤ 1 →
    ∀ D : ℕ, D = 2 * max k (r^2) + 3 →
    ∃ (w : Finset (Fin m) → Finset (Fin m) → ℝ) (x : Fin m),
    ((∀ S T, 0 ≤ w S T ∧ w S T ≤ 1) ∧
    (∀ (S T : Finset (Fin m)) (x : Fin m), x ∉ S → x ∉ T →
      w S T = p * w (insert x S) T + (1-p) * w S (insert x T)) ∧
    (∀ S : Finset (Fin m), S.card ≤ r → ∃ E : Finset (Fin m), E.card ≤ k ∧ Disjoint E S ∧
      ∀ T : Finset (Fin m), E ⊆ T → w S T = 0)) ∧
    (m : ℝ) * (1 - (1-p)^D) / (D : ℝ) ≤
      ((k-1 : ℕ) : ℝ) + (m : ℝ) * k * p * w {x} ∅

/-- Pass to a smallest obstruction. A colour with a common point
disappears on deleting that point. A union of paths or a single cycle
is ruled out by the ordinary Schrijver lower bound. -/
def H3 : Prop :=
  ∀ (k n : ℕ) (hk : 2 ≤ k), 2 * k + 1 ≤ n → ∀ G : SimpleGraph (Fin n),
    ¬ G.Connected →
    (∃ C : G.ConnectedComponent, ∃ m : ℕ, 4 * k - 3 ≤ m ∧ Nonempty (C.toSimpleGraph ≃g SimpleGraph.cycleGraph m)) →
    (∀ C : G.ConnectedComponent,
      (∃ m : ℕ, 0 < m ∧ Nonempty (C.toSimpleGraph ≃g SimpleGraph.pathGraph m)) ∨
      (∃ m : ℕ, 4 * k - 3 ≤ m ∧ Nonempty (C.toSimpleGraph ≃g SimpleGraph.cycleGraph m))) →
    (OMA.S_arxiv_2610_17884.stableKneser G k (by omega)).Colorable (n - 2 * k + 1) →
    ∃ (m : ℕ) (H : SimpleGraph (Fin m)) (F : Fin (m-2*k+1) → Finset (Finset (Fin m))),
    4*k-2 ≤ m ∧ m ≤ n ∧ ¬ H.Connected ∧
    (∃ C : H.ConnectedComponent, ∃ l : ℕ, 4*k-3 ≤ l ∧
      Nonempty (C.toSimpleGraph ≃g SimpleGraph.cycleGraph l)) ∧
    (∀ C : H.ConnectedComponent,
      (∃ l : ℕ, 0 < l ∧ Nonempty (C.toSimpleGraph ≃g SimpleGraph.pathGraph l)) ∨
      (∃ l : ℕ, 4*k-3 ≤ l ∧ Nonempty (C.toSimpleGraph ≃g SimpleGraph.cycleGraph l))) ∧
    (∀ i, ∀ A ∈ F i, A.card = k ∧ H.IsIndepSet (A : Set (Fin m))) ∧
    (∀ i, ∀ A ∈ F i, ∀ B ∈ F i, ¬ Disjoint A B) ∧
    (∀ i, ∀ x : Fin m, ∃ A ∈ F i, x ∉ A) ∧
    (∀ A : Finset (Fin m), A.card = k → H.IsIndepSet (A : Set (Fin m)) → ∃ i, A ∈ F i)

/-- Residual finite cases for each k. All sampling inequalities must
hold simultaneously, and no class can have a common point. -/
def H4 : Prop :=
  ∀ (k m : ℕ), 2 ≤ k → 4*k-2 ≤ m →
    ∀ (H : SimpleGraph (Fin m)) (F : Fin (m-2*k+1) → Finset (Finset (Fin m))),
    (¬ H.Connected ∧
    (∃ C : H.ConnectedComponent, ∃ l : ℕ, 4*k-3 ≤ l ∧
      Nonempty (C.toSimpleGraph ≃g SimpleGraph.cycleGraph l)) ∧
    (∀ C : H.ConnectedComponent,
      (∃ l : ℕ, 0 < l ∧ Nonempty (C.toSimpleGraph ≃g SimpleGraph.pathGraph l)) ∨
      (∃ l : ℕ, 4*k-3 ≤ l ∧ Nonempty (C.toSimpleGraph ≃g SimpleGraph.cycleGraph l))) ∧
    (∀ i, ∀ A ∈ F i, A.card = k ∧ H.IsIndepSet (A : Set (Fin m))) ∧
    (∀ i, ∀ A ∈ F i, ∀ B ∈ F i, ¬ Disjoint A B) ∧
    (∀ i, ∀ x : Fin m, ∃ A ∈ F i, x ∉ A) ∧
    (∀ A : Finset (Fin m), A.card = k → H.IsIndepSet (A : Set (Fin m)) → ∃ i, A ∈ F i)) →
    (∀ (r : ℕ) (p : ℝ), 0 ≤ p → p ≤ 1 →
    ∀ D : ℕ, D = 2 * max k (r^2) + 3 →
    (m : ℝ) * (1 - (1-p)^D) / (D : ℝ) ≤
      ((k-1 : ℕ) : ℝ) + (m : ℝ) * k * p * (1 - (1-p)^k)^r) → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2610_17884_R1.H2 := by
  intro expose sample reduceSize residual k n hk hn G hdisc hcyc hcomp col
  obtain ⟨m, H, F, hm, _, core⟩ := reduceSize k n hk hn G hdisc hcyc hcomp col
  apply residual k m hk hm H F core
  intro r p hp hle D hD
  obtain ⟨w, x, hw, bound⟩ := sample k m hk hm H F core r p hp hle D hD
  refine bound.trans ?_
  have hit := expose m k r p hp hle w x hw
  have fac : 0 ≤ (m : ℝ) * k * p := by positivity
  linarith only [mul_le_mul_of_nonneg_left hit fac]

end OMA.R_arxiv_2610_17884_R1_H2_R1
