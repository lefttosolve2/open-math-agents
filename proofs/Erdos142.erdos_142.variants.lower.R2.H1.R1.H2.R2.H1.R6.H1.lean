import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R6
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R6.H1: hypothesis H1 of reduction
-- Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R6
-- Credit: @cristian-frunze
--
-- Statement: a subset S of [1, M] with at most card S / 2 three-term progressions of positive step has
-- card S <= 2 r_3(M).
--
-- Proof (deletion). Let P be the set of pairs (a, d) counted in the hypothesis and remove from S the first term of
-- every pair of P. The rest S' has no three-term progression of positive step: such a progression (a, a+d, a+2d)
-- lies in S, so (a, d) is in P and a was removed. Hence card S' <= r_3(M) (card_le_r of the reduction file, after
-- free_of_noAP of the ancestor reduction R2.H1.R1). At most card P points were removed and 2 card P <= card S, so
-- card S <= card S' + card P gives card S <= 2 r_3(M).

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R6.H1 := by
  intro M S hS hT
  classical
  set P := ((Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter
    (fun p => p.1 ∈ S ∧ p.1 + p.2 ∈ S ∧ p.1 + 2 * p.2 ∈ S)) with hP
  set S' := S \ P.image Prod.fst with hS'
  have hsub : S' ⊆ Finset.Icc 1 M := Finset.sdiff_subset.trans hS
  have hfree : (S' : Set ℕ).IsAPOfLengthFree 3 := by
    apply OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1.free_of_noAP (by norm_num)
    rintro ⟨a, d, hd, hmem⟩
    have h0 := hmem 0 (by norm_num)
    have h1 := hmem 1 (by norm_num)
    have h2 := hmem 2 (by norm_num)
    simp only [zero_mul, add_zero, one_mul] at h0 h1 h2
    have a0 := Finset.mem_sdiff.mp h0
    have a1 := (Finset.mem_sdiff.mp h1).1
    have a2 := (Finset.mem_sdiff.mp h2).1
    have b0 := Finset.mem_Icc.mp (hS a0.1)
    have b2 := Finset.mem_Icc.mp (hS a2)
    apply a0.2
    refine Finset.mem_image.mpr ⟨(a, d), ?_, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨b0.1, b0.2⟩, Finset.mem_Icc.mpr ⟨hd, by omega⟩⟩, a0.1, a1, a2⟩
  have hr := OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R6.card_le_r hsub hfree
  have h1 : S.card ≤ S'.card + (P.image Prod.fst).card := Finset.card_le_card_sdiff_add_card
  have h2 : (P.image Prod.fst).card ≤ P.card := Finset.card_image_le
  have key : ∀ x : ℕ, S'.card ≤ x → S.card ≤ 2 * x := by
    intro x hx
    omega
  exact key _ hr
