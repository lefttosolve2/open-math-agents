import OMAReductions.R_Borsuk_borsuk_conjecture_four_R1

-- Proof of Borsuk.borsuk_conjecture.four.R1.H1
-- Credit: @DiscoCharlie

/-!
# Proof of `Borsuk.borsuk_conjecture.four.R1.H1`

Proves affine similarity invariance (translation by `-x₀` for `x₀ ∈ s` followed by positive scaling
by `(Metric.diam s)⁻¹`) of `HasBorsukCover 5` in `ℝ⁴`, normalizing every bounded nontrivial `s`
to a set `t` with `0 ∈ t` and `ediam t = 1`.
-/

namespace OMA.P_Borsuk_borsuk_conjecture_four_R1_H1

open Borsuk Bornology Metric ENNReal
open scoped EuclideanGeometry

lemma edist_smul_eq {r : ℝ} (hr : 0 < r) (x y : ℝ^4) :
    edist (r • x) (r • y) = ENNReal.ofReal r * edist x y := by
  rw [edist_dist, edist_dist, dist_smul₀, Real.norm_of_nonneg (le_of_lt hr),
    ENNReal.ofReal_mul (le_of_lt hr)]

lemma ediam_smul_image {r : ℝ} (hr : 0 < r) (u : Set (ℝ^4)) :
    ediam ((fun x : ℝ^4 => r • x) '' u) = ENNReal.ofReal r * ediam u := by
  refine le_antisymm ?_ ?_
  · refine Metric.ediam_le fun a ha b hb => ?_
    obtain ⟨x, hx, rfl⟩ := ha
    obtain ⟨y, hy, rfl⟩ := hb
    rw [edist_smul_eq hr x y]
    exact mul_le_mul' le_rfl (Metric.edist_le_ediam_of_mem hx hy)
  · unfold Metric.ediam
    rw [ENNReal.mul_iSup]
    refine iSup_le fun x => ?_
    rw [ENNReal.mul_iSup]
    refine iSup_le fun hx => ?_
    rw [ENNReal.mul_iSup]
    refine iSup_le fun y => ?_
    rw [ENNReal.mul_iSup]
    refine iSup_le fun hy => ?_
    rw [← edist_smul_eq hr x y]
    exact Metric.edist_le_ediam_of_mem ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩

lemma hasBorsukCover_smul_inv {r : ℝ} (hr : 0 < r) {s : Set (ℝ^4)}
    (h : HasBorsukCover 5 ((fun x : ℝ^4 => r • x) '' s)) : HasBorsukCover 5 s := by
  obtain ⟨c, hcov, hsmall⟩ := h
  refine ⟨fun i => (fun x : ℝ^4 => r • x) ⁻¹' c i, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov ⟨x, hx, rfl⟩)
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  · intro i
    have hlt := hsmall i
    rw [ediam_smul_image hr s] at hlt
    have hmono : ENNReal.ofReal r * ediam ((fun x : ℝ^4 => r • x) ⁻¹' c i) ≤ ediam (c i) := by
      rw [← ediam_smul_image hr]
      exact ediam_mono (Set.image_preimage_subset _ _)
    have hlt' : ENNReal.ofReal r * ediam ((fun x : ℝ^4 => r • x) ⁻¹' c i) <
        ENNReal.ofReal r * ediam s := lt_of_le_of_lt hmono hlt
    by_contra hge
    push Not at hge
    exact not_le_of_gt hlt' (mul_le_mul' le_rfl hge)

end OMA.P_Borsuk_borsuk_conjecture_four_R1_H1

open Borsuk Bornology Metric in
open scoped EuclideanGeometry in
theorem OMA.solution : OMA.R_Borsuk_borsuk_conjecture_four_R1.H1 := by
  intro s hbd hnt
  obtain ⟨x₀, hx₀, x₁, hx₁, hne⟩ := hnt
  let s₁ : Set (ℝ^4) := (fun x : ℝ^4 => x - x₀) '' s
  have htr_iso : Isometry (fun x : ℝ^4 => x - x₀) :=
    Isometry.of_dist_eq fun x y => dist_sub_right x y x₀
  have h0_s1 : (0 : ℝ^4) ∈ s₁ := ⟨x₀, hx₀, sub_self x₀⟩
  have hbd_s1 : IsBounded s₁ := htr_iso.lipschitz.isBounded_image hbd
  have hd_pos : 0 < Metric.diam s₁ := by
    have hdist_pos : 0 < dist (x₁ - x₀) (x₀ - x₀) :=
      dist_pos.mpr (by simpa [sub_self] using sub_ne_zero.mpr hne.symm)
    exact lt_of_lt_of_le hdist_pos (Metric.dist_le_diam_of_mem hbd_s1 ⟨x₁, hx₁, rfl⟩ ⟨x₀, hx₀, rfl⟩)
  let r : ℝ := (Metric.diam s₁)⁻¹
  have hr : 0 < r := inv_pos.mpr hd_pos
  let t : Set (ℝ^4) := (fun x : ℝ^4 => r • x) '' s₁
  refine ⟨t, ⟨0, h0_s1, smul_zero r⟩, ?_, ?_⟩
  · have hed_eq : ediam s₁ = ENNReal.ofReal (Metric.diam s₁) := by
      rw [Metric.diam, ENNReal.ofReal_toReal hbd_s1.ediam_ne_top]
    rw [OMA.P_Borsuk_borsuk_conjecture_four_R1_H1.ediam_smul_image hr s₁,
      hed_eq, ← ENNReal.ofReal_mul (le_of_lt hr)]
    have hmul : r * Metric.diam s₁ = 1 := inv_mul_cancel₀ (ne_of_gt hd_pos)
    rw [hmul, ENNReal.ofReal_one]
  · intro ht
    have hs1 : HasBorsukCover 5 s₁ :=
      OMA.P_Borsuk_borsuk_conjecture_four_R1_H1.hasBorsukCover_smul_inv hr ht
    exact (HasBorsukCover.isometry_image_iff htr_iso).mp hs1
