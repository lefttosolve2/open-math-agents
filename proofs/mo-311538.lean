import OMAStatements.S_mo_311538
import Mathlib

open MeasureTheory Set OMA.S_mo_311538

theorem OMA.solution : type_of% @OMA.S_mo_311538.main := by
  intro n U A μ hU hA hmin B ν hB ⟨K, hK, hKU, hab⟩
  have hV := hU.sdiff hK.isClosed
  have I (φ : Space n → Space n) : ∫ x in U \ K, A.indicator (divergence φ) x = ∫ x in U \ K, B.indicator (divergence φ) x := setIntegral_congr_fun hV.measurableSet fun x hx => by
    have : x ∈ A ↔ x ∈ B := by
      by_contra h
      exact hx.2 (hab (by simp only [mem_union, mem_sdiff]; tauto))
    simp only [indicator]
    split_ifs <;> tauto
  have hout : μ (U \ K) = ν (U \ K) := by
    rw [hA.2.2 _ hV sdiff_subset, hB.2.2 _ hV sdiff_subset]
    simp only [openPerimeter, I]
  rw [← measure_inter_add_sdiff U hK.isClosed.measurableSet (μ := μ), ← measure_inter_add_sdiff U hK.isClosed.measurableSet (μ := ν), inter_eq_right.2 hKU, hout]
  exact add_le_add (hmin K B ν hK hKU hB hab) le_rfl
