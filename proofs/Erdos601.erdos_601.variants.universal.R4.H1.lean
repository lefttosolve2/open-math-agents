import OMAReductions.R_Erdos601_erdos_601_variants_universal_R4

-- Proof of Erdos601.erdos_601.variants.universal.R4.H1
-- Credit: @DiscoCharlie

/-!
# Proof of `Erdos601.erdos_601.variants.universal.R4.H1`

Proves:
1. `Erdos601.HasPathOrIndepSetOfType Ordinal.omega0` (via `Erdos601.erdos_601.variants.at_omega`).
2. Every infinite clique yields an infinite path via `Infinite.natEmbedding`.
3. Every disjoint pair of infinite sets `A, B` forming a complete bipartite subgraph `K_{ℵ₀, ℵ₀}`
   yields an explicit alternating infinite path `a₀, b₀, a₁, b₁, ...`.
-/

namespace OMA.P_Erdos601_erdos_601_variants_universal_R4_H1

open Ordinal SimpleGraph

lemma no_infinite_clique {α : Ordinal.{0}} (G : SimpleGraph α.ToType)
    (hno : ∀ f : ℕ → α.ToType, Function.Injective f → ∃ n, ¬ G.Adj (f n) (f (n + 1)))
    (s : Set α.ToType) (hs : s.Infinite) : ¬ G.IsClique s := by
  intro hcl
  haveI : Infinite s := hs.to_subtype
  let e : ℕ ↪ s := Infinite.natEmbedding s
  let f : ℕ → α.ToType := fun n => (e n).1
  have hf_inj : Function.Injective f := Subtype.val_injective.comp e.injective
  obtain ⟨n, hn⟩ := hno f hf_inj
  apply hn
  have hne : f n ≠ f (n + 1) := fun h => (Nat.ne_of_lt (Nat.lt_succ_self n)) (hf_inj h)
  exact hcl (e n).2 (e (n + 1)).2 hne

lemma no_infinite_biclique {α : Ordinal.{0}} (G : SimpleGraph α.ToType)
    (hno : ∀ f : ℕ → α.ToType, Function.Injective f → ∃ n, ¬ G.Adj (f n) (f (n + 1)))
    (A B : Set α.ToType) (hA : A.Infinite) (hB : B.Infinite) (hdisj : Disjoint A B) :
    ¬ (∀ a ∈ A, ∀ b ∈ B, G.Adj a b) := by
  intro hbic
  haveI : Infinite A := hA.to_subtype
  haveI : Infinite B := hB.to_subtype
  let eA : ℕ ↪ A := Infinite.natEmbedding A
  let eB : ℕ ↪ B := Infinite.natEmbedding B
  let f : ℕ → α.ToType := fun n => if n % 2 = 0 then (eA (n / 2)).1 else (eB (n / 2)).1
  have hf_inj : Function.Injective f := by
    intro i j hij
    dsimp only [f] at hij
    by_cases hi : i % 2 = 0 <;> by_cases hj : j % 2 = 0
    · rw [if_pos hi, if_pos hj] at hij
      have hdiv : i / 2 = j / 2 := eA.injective (Subtype.ext hij)
      omega
    · rw [if_pos hi, if_neg hj] at hij
      exfalso
      exact Set.disjoint_left.mp hdisj (eA (i / 2)).2 (hij ▸ (eB (j / 2)).2)
    · rw [if_neg hi, if_pos hj] at hij
      exfalso
      exact Set.disjoint_left.mp hdisj (eA (j / 2)).2 (hij.symm ▸ (eB (i / 2)).2)
    · rw [if_neg hi, if_neg hj] at hij
      have hdiv : i / 2 = j / 2 := eB.injective (Subtype.ext hij)
      omega
  obtain ⟨n, hn⟩ := hno f hf_inj
  apply hn
  dsimp only [f]
  by_cases hne : n % 2 = 0
  · have hsucc : ¬ (n + 1) % 2 = 0 := by omega
    rw [if_pos hne, if_neg hsucc]
    exact hbic (eA (n / 2)).1 (eA (n / 2)).2 (eB ((n + 1) / 2)).1 (eB ((n + 1) / 2)).2
  · have hsucc : (n + 1) % 2 = 0 := by omega
    rw [if_neg hne, if_pos hsucc]
    exact (hbic (eA ((n + 1) / 2)).1 (eA ((n + 1) / 2)).2 (eB (n / 2)).1 (eB (n / 2)).2).symm

end OMA.P_Erdos601_erdos_601_variants_universal_R4_H1

theorem OMA.solution : OMA.R_Erdos601_erdos_601_variants_universal_R4.H1 :=
  ⟨Erdos601.erdos_601.variants.at_omega, fun _ G hno =>
    ⟨OMA.P_Erdos601_erdos_601_variants_universal_R4_H1.no_infinite_clique G hno,
     OMA.P_Erdos601_erdos_601_variants_universal_R4_H1.no_infinite_biclique G hno⟩⟩
