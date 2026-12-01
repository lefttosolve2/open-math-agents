import OMAReductions.R_Erdos142_erdos_142_variants_lower_R42_H2_R3_H1_R1
import Mathlib

open Finset

namespace Go2

lemma inter_succ_mem (S : Finset ℕ) (M : ℕ) (h : M + 1 ∈ S) :
    S ∩ Icc 1 (M + 1) = insert (M + 1) (S ∩ Icc 1 M) := by
  ext x
  simp only [mem_inter, mem_Icc, mem_insert]
  constructor
  · rintro ⟨hx, h1, h2⟩
    by_cases hxe : x = M + 1
    · exact Or.inl hxe
    · exact Or.inr ⟨hx, h1, by omega⟩
  · rintro (rfl | ⟨hx, h1, h2⟩)
    · exact ⟨h, by omega, le_refl _⟩
    · exact ⟨hx, h1, by omega⟩

lemma inter_succ_notMem (S : Finset ℕ) (M : ℕ) (h : M + 1 ∉ S) :
    S ∩ Icc 1 (M + 1) = S ∩ Icc 1 M := by
  ext x
  simp only [mem_inter, mem_Icc]
  constructor
  · rintro ⟨hx, h1, h2⟩
    have : x ≠ M + 1 := fun hxe => h (hxe ▸ hx)
    exact ⟨hx, h1, by omega⟩
  · rintro ⟨hx, h1, h2⟩
    exact ⟨hx, h1, by omega⟩

lemma key (S : Finset ℕ) (M : ℕ) :
    ∑ x ∈ S ∩ Icc 1 M, (x : ℝ)⁻¹ = ((S ∩ Icc 1 M).card : ℝ) / (M + 1) +
      ∑ n ∈ range M, ((S ∩ Icc 1 (n + 1)).card : ℝ) / ((n + 1 : ℝ) * (n + 2)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_range_succ]
    have hM1 : (M : ℝ) + 1 ≠ 0 := by positivity
    have hM2 : (M : ℝ) + 2 ≠ 0 := by positivity
    by_cases h : M + 1 ∈ S
    · have hni : M + 1 ∉ S ∩ Icc 1 M := by simp
      rw [inter_succ_mem S M h, sum_insert hni, card_insert_of_notMem hni, ih]
      push_cast
      field_simp
      ring
    · rw [inter_succ_notMem S M h, ih]
      push_cast
      field_simp
      ring

end Go2

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R42_H2_R3_H1_R1.H2 := by
  intro S b hb
  refine ⟨S.sup id, ?_⟩
  set M := S.sup id with hMdef
  have hsum : ∑ x ∈ S, (x : ℝ)⁻¹ = ∑ x ∈ S ∩ Icc 1 M, (x : ℝ)⁻¹ := by
    symm
    apply sum_subset inter_subset_left
    intro x hx hx'
    have hxM : x ≤ M := Finset.le_sup (f := id) hx
    have : x = 0 := by
      by_contra h0
      exact hx' (mem_inter.mpr ⟨hx, mem_Icc.mpr ⟨by omega, hxM⟩⟩)
    simp [this]
  rw [hsum, Go2.key S M]
  have h1 : ((S ∩ Icc 1 M).card : ℝ) / (M + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (S ∩ Icc 1 M).card ≤ M := by
      calc (S ∩ Icc 1 M).card ≤ (Icc 1 M).card := card_le_card inter_subset_right
        _ = M := by simp
    have : ((S ∩ Icc 1 M).card : ℝ) ≤ M := by exact_mod_cast this
    linarith
  have h2 : ∑ n ∈ range M, ((S ∩ Icc 1 (n + 1)).card : ℝ) / ((n + 1 : ℝ) * (n + 2)) ≤
      ∑ n ∈ range M, (b (n + 1) : ℝ) / ((n + 1 : ℝ) * (n + 2)) := by
    apply sum_le_sum
    intro n _
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast hb (n + 1)
  linarith

