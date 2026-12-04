import OMAStatements.S_mo_318863
import Mathlib

open Finset AhlswedeZhang OMA.S_mo_318863

theorem OMA.solution : type_of% @OMA.S_mo_318863.main := by
  classical
  intro n A hA
  by_cases hA0 : ∅ ∈ A
  · have he : A = {∅} := by
      ext t
      rw [mem_singleton]
      exact ⟨fun ht => (hA.eq hA0 ht (empty_subset _)).symm, fun ht => ht.symm ▸ hA0⟩
    subst A
    have h (s : Finset (Fin n)) : weight {∅} s = if s = ∅ then 1 else 0 := by
      by_cases hs : s = ∅
      · simp [hs, weight]
      · rw [if_neg hs]
        unfold weight
        simp only [mem_singleton, if_neg hs]
        split_ifs with h
        · obtain ⟨_, t, ht, _, hc, _⟩ := h
          have he : t = ∅ := mem_singleton.mp ht
          have hcc : s.card = 1 := by simpa [he] using hc.symm
          simp [hcc]
        · rfl
    simp [h]
  · by_cases hA1 : A.Nonempty
    · haveI : Nonempty (Fin n) := by
        obtain ⟨s, hs⟩ := hA1
        obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.mpr (ne_of_mem_of_not_mem hs hA0)
        exact ⟨i⟩
      rw [← infSum_eq_one hA1 hA0]
      unfold infSum
      apply sum_le_sum
      intro s _
      simp only [Fintype.card_fin]
      unfold weight
      by_cases hs : s ∈ A
      · rw [if_pos hs, truncatedInf_of_isAntichain hA hs, div_mul_cancel_left₀]
        exact_mod_cast (nonempty_iff_ne_empty.mpr (ne_of_mem_of_not_mem hs hA0)).card_ne_zero
      · rw [if_neg hs]
        by_cases hf : Free A s
        · rw [if_pos hf]
          obtain ⟨_, t, ht, hts, hcard, hunique⟩ := hf
          have hsUp : s ∈ upperClosure (A : Set (Finset (Fin n))) := ⟨t, ht, hts⟩
          have htr : truncatedInf A s = t := by
            rw [truncatedInf_of_mem hsUp]
            apply le_antisymm
            · exact inf'_le _ (mem_filter.mpr ⟨ht, hts⟩)
            · apply le_inf'
              intro u hu
              have he := hunique u (mem_filter.mp hu).1 (mem_filter.mp hu).2
              exact he.ge
          rw [htr, show s.card - 1 = t.card by omega]
        · rw [if_neg hf]
          positivity
    · have hEmpty : A = ∅ := not_nonempty_iff_eq_empty.mp hA1
      subst A
      simp [weight, Free]
