import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R3_H3_R3
import Mathlib

/-!
# Proof of `Erdos101.erdos_101.R1.H2.R1.H2.R1.H1.R3.H3.R3.H1`

Line-injectivity of a collinear triple family `T` supported on `V1 × V2 × V3` implies that
both `t ↦ (t.1, t.2.1)` and `t ↦ (t.1, t.2.2)` are injective on `T`, yielding
`|T| ≤ |V1| * |V2|` and `|T| ≤ |V1| * |V3|`. Since `|V1|, |V2|, |V3| ≤ |S| ≤ n`,
density `ρ * n^2 ≤ |T|` forces `ρ * n ≤ |V1|, |V2|, |V3|`.
-/

open EuclideanGeometry Finset
open scoped BigOperators Classical EuclideanGeometry

private lemma line_eq_of_collinear_triple {a b c : ℝ²} (hab : a ≠ b) (hac : a ≠ c)
    (hcol : Collinear ℝ ({a, b, c} : Set ℝ²)) :
    line[ℝ, a, b] = line[ℝ, a, c] := by
  obtain ⟨p₀, v, hp⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).mp hcol
  obtain ⟨ta, hta⟩ := hp a (by simp)
  obtain ⟨tb, htb⟩ := hp b (by simp)
  obtain ⟨tc, htc⟩ := hp c (by simp)
  have htab : tb - ta ≠ 0 := by
    intro h; apply hab; rw [hta, htb, sub_eq_zero.mp h]
  have htac : tc - ta ≠ 0 := by
    intro h; apply hac; rw [hta, htc, sub_eq_zero.mp h]
  have hc_mem : c ∈ line[ℝ, a, b] := by
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    refine ⟨(tc - ta) / (tb - ta), ?_⟩
    rw [AffineMap.lineMap_apply_module, hta, htb, htc]
    simp only [vadd_eq_add]
    have hcoeff : (1 - (tc - ta) / (tb - ta)) * ta + (tc - ta) / (tb - ta) * tb = tc := by
      field_simp [htab]; ring
    have h1 : (1 - (tc - ta) / (tb - ta)) • (ta • v + p₀) +
        ((tc - ta) / (tb - ta)) • (tb • v + p₀) =
        ((1 - (tc - ta) / (tb - ta)) * ta + (tc - ta) / (tb - ta) * tb) • v +
        ((1 - (tc - ta) / (tb - ta)) + (tc - ta) / (tb - ta)) • p₀ := by
      module
    rw [h1, hcoeff]
    simp
  have hb_mem : b ∈ line[ℝ, a, c] := by
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    refine ⟨(tb - ta) / (tc - ta), ?_⟩
    rw [AffineMap.lineMap_apply_module, hta, htb, htc]
    simp only [vadd_eq_add]
    have hcoeff : (1 - (tb - ta) / (tc - ta)) * ta + (tb - ta) / (tc - ta) * tc = tb := by
      field_simp [htac]; ring
    have h1 : (1 - (tb - ta) / (tc - ta)) • (ta • v + p₀) +
        ((tb - ta) / (tc - ta)) • (tc • v + p₀) =
        ((1 - (tb - ta) / (tc - ta)) * ta + (tb - ta) / (tc - ta) * tc) • v +
        ((1 - (tb - ta) / (tc - ta)) + (tb - ta) / (tc - ta)) • p₀ := by
      module
    rw [h1, hcoeff]
    simp
  apply le_antisymm
  · rw [affineSpan_le]
    intro x hx
    rcases hx with hx | hx
    · rw [hx]; exact left_mem_affineSpan_pair ℝ a c
    · rw [hx]; exact hb_mem
  · rw [affineSpan_le]
    intro x hx
    rcases hx with hx | hx
    · rw [hx]; exact left_mem_affineSpan_pair ℝ a b
    · rw [hx]; exact hc_mem

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R3_H3_R3.H1 := by
  intro ρ hρ n S V1 V2 V3 hSn hV1 hV2 hV3 T hT_card hT_inj hT_prop
  by_cases hn0 : n = 0
  · subst hn0; simp
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h12 : T.card ≤ V1.card * V2.card := by
    have hinj : (T : Set (S × S × S)).InjOn (fun t => ((t.1 : ℝ²), (t.2.1 : ℝ²))) := by
      intro t₁ ht₁ t₂ ht₂ hEq
      have h1 := (Prod.mk.inj hEq).1
      have h2 := (Prod.mk.inj hEq).2
      apply hT_inj ht₁ ht₂
      dsimp only
      rw [h1, h2]
    have himg : T.image (fun t => ((t.1 : ℝ²), (t.2.1 : ℝ²))) ⊆ V1 ×ˢ V2 := by
      intro p hp
      rcases mem_image.mp hp with ⟨t, ht, rfl⟩
      exact mem_product.mpr ⟨(hT_prop t ht).1, (hT_prop t ht).2.1⟩
    calc T.card = (T.image (fun t => ((t.1 : ℝ²), (t.2.1 : ℝ²)))).card :=
          (card_image_of_injOn hinj).symm
      _ ≤ (V1 ×ˢ V2).card := card_le_card himg
      _ = V1.card * V2.card := card_product V1 V2
  have h13 : T.card ≤ V1.card * V3.card := by
    have hinj : (T : Set (S × S × S)).InjOn (fun t => ((t.1 : ℝ²), (t.2.2 : ℝ²))) := by
      intro t₁ ht₁ t₂ ht₂ hEq
      have h1 := (Prod.mk.inj hEq).1
      have h3 := (Prod.mk.inj hEq).2
      have hp1 := hT_prop t₁ ht₁
      have hp2 := hT_prop t₂ ht₂
      apply hT_inj ht₁ ht₂
      dsimp only
      rw [line_eq_of_collinear_triple hp1.2.2.2.1 hp1.2.2.2.2.1 hp1.2.2.2.2.2.2,
          line_eq_of_collinear_triple hp2.2.2.2.1 hp2.2.2.2.2.1 hp2.2.2.2.2.2, h1, h3]
    have himg : T.image (fun t => ((t.1 : ℝ²), (t.2.2 : ℝ²))) ⊆ V1 ×ˢ V3 := by
      intro p hp
      rcases mem_image.mp hp with ⟨t, ht, rfl⟩
      exact mem_product.mpr ⟨(hT_prop t ht).1, (hT_prop t ht).2.2.1⟩
    calc T.card = (T.image (fun t => ((t.1 : ℝ²), (t.2.2 : ℝ²)))).card :=
          (card_image_of_injOn hinj).symm
      _ ≤ (V1 ×ˢ V3).card := card_le_card himg
      _ = V1.card * V3.card := card_product V1 V3
  have hV1n : (V1.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (card_le_card hV1) hSn
  have hV2n : (V2.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (card_le_card hV2) hSn
  have hV3n : (V3.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (card_le_card hV3) hSn
  have h12R : (T.card : ℝ) ≤ (V1.card : ℝ) * (V2.card : ℝ) := by exact_mod_cast h12
  have h13R : (T.card : ℝ) ≤ (V1.card : ℝ) * (V3.card : ℝ) := by exact_mod_cast h13
  refine ⟨?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · nlinarith
