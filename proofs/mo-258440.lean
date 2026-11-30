import OMAStatements.S_mo_258440
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

-- Count the pairs (T, B) with |T| = t, B ∈ 𝓑, T ⊆ B: by T, λ for each of the C(v, t) sets T;
-- by B, the C(k, t) subsets of size t of each block.

namespace OMA.P258440

open Finset

theorem count (V : Type) [Fintype V] [DecidableEq V] (𝓑 : Finset (Finset V)) (t k l : ℕ)
    (hk : ∀ B ∈ 𝓑, B.card = k)
    (hl : ∀ T : Finset V, T.card = t → (𝓑.filter (fun B => T ⊆ B)).card = l) :
    l * (Fintype.card V).choose t = 𝓑.card * k.choose t := by
  have h1 : ∑ T ∈ (univ : Finset V).powersetCard t, (𝓑.filter (fun B => T ⊆ B)).card =
      l * (Fintype.card V).choose t := by
    rw [sum_congr rfl (fun T hT => hl T (mem_powersetCard.1 hT).2), sum_const,
      card_powersetCard, card_univ, nsmul_eq_mul, mul_comm, Nat.cast_id]
  have h2 : ∑ B ∈ 𝓑, (((univ : Finset V).powersetCard t).filter (fun T => T ⊆ B)).card =
      𝓑.card * k.choose t := by
    rw [sum_congr rfl (fun B hB => by
      rw [show ((univ : Finset V).powersetCard t).filter (fun T => T ⊆ B) = B.powersetCard t by
        ext T; simp only [mem_filter, mem_powersetCard, subset_univ, true_and]; tauto,
        card_powersetCard, hk B hB]), sum_const, nsmul_eq_mul, Nat.cast_id]
  rw [← h1, ← h2]
  simp only [card_eq_sum_ones, sum_filter]
  exact sum_comm

end OMA.P258440

theorem OMA.solution : type_of% @OMA.S_mo_258440.main := OMA.P258440.count
