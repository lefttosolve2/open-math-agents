import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R2_H2_R2
import Mathlib

/-!
# Proof of Erdos142.erdos_142.variants.lower.R4.H1.R7.H2.R2.H2.R2.H1

Affine normalization in `ZMod p` placing `0` and `1` inside a `k`-AP-free set.
-/

namespace OMA.Proof_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R2_H2_R2_H1

private lemma main_proof : OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R2_H2_R2.H1 := by
  classical
  intro k p hp E hEcard hEfree
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < E.card)
  have hvu : v - u ≠ 0 := sub_ne_zero.mpr huv.symm
  let c : ZMod p := (v - u)⁻¹
  have hc0 : c ≠ 0 := inv_ne_zero hvu
  let f : ZMod p → ZMod p := fun x => (x - u) * c
  have hf_inj : Function.Injective f := by
    intro x y hxy
    have h1 : x - u = y - u := mul_right_cancel₀ hc0 hxy
    exact sub_left_inj.mp h1
  let E' : Finset (ZMod p) := E.image f
  refine ⟨E', Finset.card_image_of_injective E hf_inj, ?_, ?_, ?_⟩
  · exact Finset.mem_image.mpr ⟨u, hu, by simp [f]⟩
  · exact Finset.mem_image.mpr ⟨v, hv, by simp [f, c, mul_inv_cancel₀ hvu]⟩
  · rintro ⟨a, d, hd0, hap⟩
    apply hEfree
    refine ⟨u + a * (v - u), d * (v - u), mul_ne_zero hd0 hvu, fun i hi => ?_⟩
    rcases Finset.mem_image.mp (hap i hi) with ⟨x, hxE, hxeq⟩
    have hsolve : u + (a + (i : ZMod p) * d) * (v - u) = x := by
      have hmul := congr_arg (· * (v - u)) hxeq
      simp only [f, c, mul_assoc, inv_mul_cancel₀ hvu, mul_one] at hmul
      linear_combination -hmul
    have heq : u + a * (v - u) + (i : ZMod p) * (d * (v - u)) = x := by
      linear_combination hsolve
    rwa [heq]

end OMA.Proof_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R2_H2_R2_H1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R2_H2_R2.H1 :=
  OMA.Proof_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R2_H2_R2_H1.main_proof
