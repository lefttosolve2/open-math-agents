import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R3_H3_R3
import Mathlib

open EuclideanGeometry
open scoped Classical

namespace SlopeCap101

private lemma mem_slope_line_iff {m : ℝ} {p q z : ℝ²}
    (hpq : p ≠ q) (hmq : p 1 - m * p 0 = q 1 - m * q 0) :
    z ∈ line[ℝ, p, q] ↔ z 1 - m * z 0 = p 1 - m * p 0 := by
  have hpq0 : p 0 ≠ q 0 := by
    intro h0
    apply hpq
    apply PiLp.ext
    intro i
    fin_cases i
    · exact h0
    · change p 1 = q 1
      rw [h0] at hmq
      linarith
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t, ht⟩
    have hz0 : z 0 = (1 - t) * p 0 + t * q 0 := by
      rw [← ht, AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply,
        PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
    have hz1 : z 1 = (1 - t) * p 1 + t * q 1 := by
      rw [← ht, AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply,
        PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
    rw [hz0, hz1]
    linear_combination -t * hmq
  · intro hz
    have hne0 : q 0 - p 0 ≠ 0 := sub_ne_zero.mpr hpq0.symm
    let t : ℝ := (z 0 - p 0) / (q 0 - p 0)
    have htq : t * (q 0 - p 0) = z 0 - p 0 := div_mul_cancel₀ (z 0 - p 0) hne0
    refine ⟨t, ?_⟩
    apply PiLp.ext
    intro i
    fin_cases i
    · change (AffineMap.lineMap p q t) 0 = z 0
      rw [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
        smul_eq_mul, smul_eq_mul]
      linear_combination htq
    · change (AffineMap.lineMap p q t) 1 = z 1
      rw [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
        smul_eq_mul, smul_eq_mul]
      linear_combination m * htq - t * hmq - hz

private lemma slope_line_eq {m : ℝ} {p q r : ℝ²}
    (hpq : p ≠ q) (hpr : p ≠ r)
    (hq : p 1 - m * p 0 = q 1 - m * q 0)
    (hr : p 1 - m * p 0 = r 1 - m * r 0) :
    line[ℝ, p, q] = line[ℝ, p, r] :=
  SetLike.ext fun z =>
    (mem_slope_line_iff hpq hq (z := z)).trans (mem_slope_line_iff hpr hr (z := z)).symm

end SlopeCap101

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R3_H3_R3.H2 := by
  intro m S T hinj hnonvert
  let F := T.filter (fun t =>
    (t.1 : ℝ²) 1 - m * (t.1 : ℝ²) 0 = (t.2.1 : ℝ²) 1 - m * (t.2.1 : ℝ²) 0)
  change F.card ≤ S.card
  calc F.card = (F.image (fun t => (t.1 : ℝ²))).card :=
        (Finset.card_image_of_injOn fun a ha b hb hab => by
          obtain ⟨haT, haI⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp ha)
          obtain ⟨hbT, hbI⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hb)
          have hfirst : (a.1 : ℝ²) = (b.1 : ℝ²) := hab
          have hanex : (a.1 : ℝ²) 0 ≠ (a.2.1 : ℝ²) 0 := hnonvert a haT
          have hbnex : (b.1 : ℝ²) 0 ≠ (b.2.1 : ℝ²) 0 := hnonvert b hbT
          have hane : (a.1 : ℝ²) ≠ (a.2.1 : ℝ²) :=
            fun h => hanex (congrArg (fun v : ℝ² => v 0) h)
          have hbne : (b.1 : ℝ²) ≠ (b.2.1 : ℝ²) :=
            fun h => hbnex (congrArg (fun v : ℝ² => v 0) h)
          have hbne' : (a.1 : ℝ²) ≠ (b.2.1 : ℝ²) := by
            rw [hfirst]
            exact hbne
          have hbI' : (a.1 : ℝ²) 1 - m * (a.1 : ℝ²) 0 =
              (b.2.1 : ℝ²) 1 - m * (b.2.1 : ℝ²) 0 := by
            rw [hfirst]
            exact hbI
          refine hinj haT hbT ?_
          dsimp only
          rw [← hfirst]
          exact SlopeCap101.slope_line_eq hane hbne' haI hbI').symm
    _ ≤ S.card := Finset.card_le_card fun x hx => by
        obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hx
        exact t.1.2
