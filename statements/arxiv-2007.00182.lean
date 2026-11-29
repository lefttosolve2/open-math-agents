import Mathlib

/-!
# Odd-cycle colorability under edge replacement

Xiaolan Hu and Jiaao Li, *Circular Coloring and Fractional Coloring in
Planar Graphs*, Proposition 2.2. https://arxiv.org/abs/2007.00182

Replace each edge xy by a fresh k-cycle whose vertices 0 and d are
identified with x and y. A coloring of the replacement consists of a
common assignment on original vertices and one cyclic assignment for each
edge extending its prescribed endpoint colors. The target cycle uses
residues modulo k and steps ±1. For odd k and d coprime to k, this
replacement preserves the existence of a homomorphism to the k-cycle.
-/

namespace OMA.S_arxiv_2007_00182

def step {k : ℕ} (x y : ZMod k) : Prop :=
  y = x + 1 ∨ y = x - 1

def colorable {V : Type} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ c : V → ZMod k, ∀ x y, G.Adj x y → step (c x) (c y)

def replacementColorable {V : Type} (G : SimpleGraph V) (d k : ℕ) : Prop :=
  ∃ c : V → ZMod k, ∀ x y, G.Adj x y → ∃ f : ℕ → ZMod k,
    f 0 = c x ∧ f d = c y ∧ f k = f 0 ∧ ∀ i < k, step (f i) (f (i+1))

theorem main : ∀ (V : Type) (G : SimpleGraph V) (d k : ℕ),
    3 ≤ k → Odd k → 0 < d → d < k → Nat.Coprime d k →
    (colorable G k ↔ replacementColorable G d k) := by
  sorry

end OMA.S_arxiv_2007_00182
