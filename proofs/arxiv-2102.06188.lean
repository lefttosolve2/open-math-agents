import OMAStatements.S_arxiv_2102_06188
import Mathlib

/-!
Let `i < j < k` with `X i j` and `X j k`. If `i` and `k` lie in the same block, the first
hypothesis applies. If the three blocks are distinct, root closedness of the cross-block part
applies. If `i` and `j` share a block, the transposition `(i j)` preserves blocks and carries the
cross-block pair `(j, k)` to `(i, k)`. If `j` and `k` share a block, the transposition `(j k)`
carries the cross-block pair `(i, j)` to `(i, k)`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2102_06188.main := by
  intro n block _ X h1 h2 h3 i j k hij hjk hXij hXjk
  by_cases hik : block i = block k
  · exact h1 (hij.trans hjk) hik
  · by_cases hbij : block i = block j
    · have hw : ∀ t, block (Equiv.swap i j t) = block t := by
        intro t
        rcases eq_or_ne t i with rfl | hti
        · rw [Equiv.swap_apply_left]
          exact hbij.symm
        · rcases eq_or_ne t j with rfl | htj
          · rw [Equiv.swap_apply_right]
            exact hbij
          · rw [Equiv.swap_apply_of_ne_of_ne hti htj]
      have hbjk : block j ≠ block k := fun h => hik (hbij.trans h)
      have h4 := h3 (Equiv.swap i j) hw hjk hXjk hbjk
      rwa [Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne (hij.trans hjk).ne' hjk.ne'] at h4
    · by_cases hbjk : block j = block k
      · have hw : ∀ t, block (Equiv.swap j k t) = block t := by
          intro t
          rcases eq_or_ne t j with rfl | htj
          · rw [Equiv.swap_apply_left]
            exact hbjk.symm
          · rcases eq_or_ne t k with rfl | htk
            · rw [Equiv.swap_apply_right]
              exact hbjk
            · rw [Equiv.swap_apply_of_ne_of_ne htj htk]
        have h4 := h3 (Equiv.swap j k) hw hij hXij hbij
        rwa [Equiv.swap_apply_of_ne_of_ne hij.ne (hij.trans hjk).ne,
          Equiv.swap_apply_left] at h4
      · exact (h2 hij hjk ⟨hXij, hbij⟩ ⟨hXjk, hbjk⟩).1
