import OMAReductions.R_Erdos340_erdos_340_variants_cofinite_sub_R1
import Mathlib

-- Step Erdos340.erdos_340.variants.cofinite_sub.R1.H1: hypothesis H1 of reduction Erdos340.erdos_340.variants.cofinite_sub.R1

/-!
# Erdos340.erdos_340.variants.cofinite_sub.R1.H1

Bridge: every `n ≥ N₀` is `A (i + d) - A i`, so the exceptional set lies in `{n | n < N₀}`,
which is finite.
-/

open scoped Pointwise in
theorem OMA.solution : OMA.R_Erdos340_erdos_340_variants_cofinite_sub_R1.H1 := by
  rintro ⟨N₀, h⟩
  rw [Filter.eventually_cofinite]
  apply (Set.finite_lt_nat N₀).subset
  intro n hn
  simp only [Set.mem_setOf_eq] at hn ⊢
  by_contra hlt
  push_neg at hlt
  apply hn
  obtain ⟨i, d, -, he⟩ := h n hlt
  exact Set.mem_sub.mpr ⟨_, ⟨i + d, rfl⟩, _, ⟨i, rfl⟩, by rw [he]; omega⟩
