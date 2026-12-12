import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R2_H2_R1
import Mathlib

/-!
# Proof of Erdos101.erdos_101.R3.H2.R2.H2.R3.H2.R2.H2.R2.H2.R1.H1

Credit: @DPS0340
-/

namespace W29P_Erdos101_R3H2R2H2R3H2R2H2R2H2R1H1

open EuclideanGeometry
open scoped Classical

private lemma affineSpan_pair_eq_of_mem {a b p q : ℝ²} (hab : a ≠ b) (hpq : p ≠ q)
    (hp : p ∈ affineSpan ℝ {a, b}) (hq : q ∈ affineSpan ℝ {a, b}) :
    affineSpan ℝ {p, q} = affineSpan ℝ {a, b} := by
  obtain ⟨t₁, ht₁⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hp
  obtain ⟨t₂, ht₂⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hq
  have ht12 : t₁ ≠ t₂ := by rintro rfl; exact hpq (ht₁.symm.trans ht₂)
  have htne : t₂ - t₁ ≠ 0 := sub_ne_zero.mpr ht12.symm
  apply SetLike.coe_injective
  ext u
  simp only [SetLike.mem_coe, mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨s, rfl⟩
    refine ⟨t₁ + s * (t₂ - t₁), ?_⟩
    rw [← ht₁, ← ht₂]
    simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
    ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  · rintro ⟨t, rfl⟩
    refine ⟨(t - t₁) / (t₂ - t₁), ?_⟩
    rw [← ht₁, ← ht₂]
    simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
    ext i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    have hdiv : (t - t₁) / (t₂ - t₁) * (t₂ - t₁) = t - t₁ := div_mul_cancel₀ _ htne
    linear_combination (b i - a i) * hdiv

theorem sol : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R2_H2_R1.H1 := by
  intro T B hgen
  have hchoice : ∀ p ∈ T \ B, ∃ x : ((ℝ² × ℝ²) × (ℝ² × ℝ²)),
      x ∈ (B ×ˢ B) ×ˢ (B ×ˢ B) ∧
      x.1.1 ≠ x.1.2 ∧ x.2.1 ≠ x.2.2 ∧
      line[ℝ, x.1.1, x.1.2] ≠ line[ℝ, x.2.1, x.2.2] ∧
      p ∈ line[ℝ, x.1.1, x.1.2] ∧ p ∈ line[ℝ, x.2.1, x.2.2] := by
    intro p hp
    obtain ⟨a, ha, b, hb, c, hc, d, hd, hab, hcd, hne, hp1, hp2⟩ := hgen p hp
    exact ⟨((a, b), (c, d)),
      Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, Finset.mem_product.mpr ⟨hc, hd⟩⟩,
      hab, hcd, hne, hp1, hp2⟩
  choose g hg_mem hg_ab hg_cd hg_ne hg_p1 hg_p2 using hchoice
  have hle : (T \ B).card ≤ ((B ×ˢ B) ×ˢ (B ×ˢ B)).card :=
    Finset.card_le_card_of_injOn (fun p => if h : p ∈ T \ B then g p h else ((0, 0), (0, 0)))
      (fun p hp => by
        have hp' : p ∈ T \ B := Finset.mem_coe.mp hp
        simp only [Finset.mem_coe, dif_pos hp']
        exact hg_mem p hp')
      (fun p₁ hp₁ p₂ hp₂ heq => by
        have h₁ : p₁ ∈ T \ B := Finset.mem_coe.mp hp₁
        have h₂ : p₂ ∈ T \ B := Finset.mem_coe.mp hp₂
        dsimp only at heq
        rw [dif_pos h₁, dif_pos h₂] at heq
        by_contra hne
        have hp₂_1 : p₂ ∈ line[ℝ, (g p₁ h₁).1.1, (g p₁ h₁).1.2] := by
          rw [heq]; exact hg_p1 p₂ h₂
        have hp₂_2 : p₂ ∈ line[ℝ, (g p₁ h₁).2.1, (g p₁ h₁).2.2] := by
          rw [heq]; exact hg_p2 p₂ h₂
        have hl1 := affineSpan_pair_eq_of_mem (hg_ab p₁ h₁) hne (hg_p1 p₁ h₁) hp₂_1
        have hl2 := affineSpan_pair_eq_of_mem (hg_cd p₁ h₁) hne (hg_p2 p₁ h₁) hp₂_2
        exact hg_ne p₁ h₁ (hl1.symm.trans hl2))
  have hcard : ((B ×ˢ B) ×ˢ (B ×ˢ B)).card = B.card ^ 4 := by
    simp only [Finset.card_product]; ring
  omega

end W29P_Erdos101_R3H2R2H2R3H2R2H2R2H2R1H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R2_H2_R1.H1 :=
  W29P_Erdos101_R3H2R2H2R3H2R2H2R2H2R1H1.sol
