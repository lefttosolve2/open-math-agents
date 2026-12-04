import OMAStatements.S_arxiv_2611_18946
import Mathlib

open BigOperators

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_18946.main := by
  intro ι charge flow start n h i
  have hs : (∑ k ∈ Finset.range n, flow i (start + k + 1)) =
      charge i start - charge i (start + n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih (fun j k hk => h j k (by omega))]
      have hn := h i n (by omega)
      have hn' : charge i (start + (n + 1)) =
          charge i (start + n) - flow i (start + n + 1) := by
        simpa [Nat.add_assoc] using hn
      rw [hn']
      ring
  exact ⟨hs, fun ht => by rw [hs, ht, sub_self]⟩
