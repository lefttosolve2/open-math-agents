import Mathlib

/-!
# Schnyder woods and the chromatic polynomial

Source: https://arxiv.org/abs/2611.32684, Lemma 2.3.
Authors: Aatman Supkar and Upamanyu Yaddanapudi.

The alternating sum over the interval of finite sets between S₀ and S is zero unless the endpoints coincide, in which case it is (-1)^|S|.
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_arxiv_2611_32684

open Finset

theorem main : ∀ (α : Type) [DecidableEq α] (s₀ s : Finset α), s₀ ⊆ s →
    (∑ t ∈ Icc s₀ s, (-1 : ℤ) ^ t.card) =
      if s₀ = s then (-1 : ℤ) ^ s.card else 0 := by
  sorry

end OMA.S_arxiv_2611_32684