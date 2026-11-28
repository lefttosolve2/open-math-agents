import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-!
# Proof of `Erdos101.erdos_101.R1.H2.R1.H2.R1.H1.R1.H1`

Any horizontal line through `p, q` with `p 0 ≠ q 0` equals `{u : ℝ² | u 1 = p 1}`.
By line-injectivity of `T`, the map `t ↦ (t.1 : ℝ²)` is injective on the horizontal
subfamily `Th` and lands in `S`, so `Th.card ≤ S.card`.
-/

namespace Erdos101R1H2R1H2R1H1R1H1

open EuclideanGeometry
open scoped Classical

private lemma horizontal_line_eq {p q : ℝ²} (h0 : p 0 ≠ q 0) (h1 : p 1 = q 1) :
    (line[ℝ, p, q] : Set ℝ²) = {u : ℝ² | u 1 = p 1} := by
  have hd : q 0 - p 0 ≠ 0 := sub_ne_zero.mpr h0.symm
  ext u
  rw [SetLike.mem_coe, mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t, rfl⟩
    change (AffineMap.lineMap p q t) 1 = p 1
    simp [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, h1]
  · intro hu1
    refine ⟨(u 0 - p 0) / (q 0 - p 0), ?_⟩
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add,
        PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      change (u 0 - p 0) / (q 0 - p 0) * (q 0 - p 0) + p 0 = u 0
      rw [div_mul_cancel₀ _ hd]; ring
    · simp only [Fin.mk_one, Fin.isValue, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add,
        PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      have h1' : q 1 = p 1 := h1.symm
      change (u 0 - p 0) / (q 0 - p 0) * (q 1 - p 1) + p 1 = u 1
      rw [h1', sub_self, mul_zero, zero_add]; exact hu1.symm

end Erdos101R1H2R1H2R1H1R1H1

open EuclideanGeometry
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro S T hTinj hnv
  let Th := T.filter (fun t => (t.1 : ℝ²) 1 = (t.2.1 : ℝ²) 1)
  have hinj : (Th : Set (S × S × S)).InjOn (fun t => (t.1 : ℝ²)) := by
    intro t₁ ht₁ t₂ ht₂ heq
    obtain ⟨ht₁T, hh₁⟩ := Finset.mem_filter.mp ht₁
    obtain ⟨ht₂T, hh₂⟩ := Finset.mem_filter.mp ht₂
    have hL₁ : (line[ℝ, (t₁.1 : ℝ²), (t₁.2.1 : ℝ²)] : Set ℝ²) = {u : ℝ² | u 1 = (t₁.1 : ℝ²) 1} :=
      Erdos101R1H2R1H2R1H1R1H1.horizontal_line_eq (hnv t₁ ht₁T) hh₁
    have hL₂ : (line[ℝ, (t₂.1 : ℝ²), (t₂.2.1 : ℝ²)] : Set ℝ²) = {u : ℝ² | u 1 = (t₂.1 : ℝ²) 1} :=
      Erdos101R1H2R1H2R1H1R1H1.horizontal_line_eq (hnv t₂ ht₂T) hh₂
    have hLeq : line[ℝ, (t₁.1 : ℝ²), (t₁.2.1 : ℝ²)] = line[ℝ, (t₂.1 : ℝ²), (t₂.2.1 : ℝ²)] := by
      apply SetLike.coe_injective
      dsimp only at heq
      rw [hL₁, hL₂, heq]
    exact hTinj ht₁T ht₂T hLeq
  have hsub : Th.image (fun t => (t.1 : ℝ²)) ⊆ S := by
    intro p hp
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hp
    exact t.1.2
  calc Th.card = (Th.image (fun t => (t.1 : ℝ²))).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ S.card := Finset.card_le_card hsub
