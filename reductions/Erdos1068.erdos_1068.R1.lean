import FormalConjectures.ErdosProblems.«1068»

-- Reduction Erdos1068.erdos_1068.R1
-- Credit: @DiscoCharlie

/-!
# Uncountability and Non-Countable-Colorability Reduction of Erdős Problem 1068

Proves that any graph `G : SimpleGraph V` with `G.chromaticCardinal = ℵ_ 1` has uncountable
vertex set (`ℵ₀ < #V`), admits no countable coloring (`IsEmpty (G.Coloring ℕ)`), and admits no
finite coloring (`∀ n, IsEmpty (G.Coloring (Fin n))`).
-/

namespace OMA.R_Erdos1068_erdos_1068_R1

open Cardinal SimpleGraph Erdos1068

/--
Structural consequences of `G.chromaticCardinal = ℵ_ 1`: the vertex set is uncountable
(`ℵ₀ < #V`), and `G` admits neither a countable coloring nor any finite `n`-coloring.
-/
def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V), G.chromaticCardinal = ℵ_ 1 →
    ℵ₀ < #V ∧ IsEmpty (G.Coloring ℕ) ∧ ∀ n : ℕ, IsEmpty (G.Coloring (Fin n))

/--
Remaining open Erdős–Hajnal problem 1068 supplied with uncountability of `V` and nonexistence of
countable or finite colorings of `G`.
-/
def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V), G.chromaticCardinal = ℵ_ 1 →
    ℵ₀ < #V → IsEmpty (G.Coloring ℕ) → (∀ n : ℕ, IsEmpty (G.Coloring (Fin n))) →
    ∃ s : Set V, s.Countable ∧ InfinitelyConnected (G.induce s)

theorem main : H1 → H2 → type_of% @Erdos1068.erdos_1068 := by
  intro h1 h2 V G hG
  obtain ⟨hV, hN, hfin⟩ := h1 V G hG
  exact h2 V G hG hV hN hfin

end OMA.R_Erdos1068_erdos_1068_R1
