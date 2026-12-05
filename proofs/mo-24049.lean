import OMAStatements.S_mo_24049
import Mathlib.Tactic

open MeasureTheory

namespace OMA.Proof_mo_24049

private lemma u_add_u_neg (β z : ℝ) :
    (if 0 < z then z ^ 2 else -β * z ^ 2) +
      (if 0 < -z then (-z) ^ 2 else -β * (-z) ^ 2) = -(β - 1) * z ^ 2 := by
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · have h1 : ¬ 0 < z := not_lt.mpr hz.le
    have h2 : 0 < -z := neg_pos.mpr hz
    simp only [h1, ↓reduceIte, h2]
    ring
  · simp
  · have h1 : 0 < z := hz
    have h2 : ¬ 0 < -z := not_lt.mpr (neg_nonpos.mpr hz.le)
    simp only [h1, ↓reduceIte, h2]
    ring

end OMA.Proof_mo_24049

theorem OMA.solution : type_of% @OMA.S_mo_24049.main := by
  intro Ω _ μ _ X Y swap neg β hswap hneg hswap_xy hneg_xy hβ u hu_int a
  have hu_pair : ∀ (c : ℝ),
      2 * ∫ w, u (c * X w + (1 - c) * Y w) ∂μ =
        ∫ w, -(β - 1) * (c * X w + (1 - c) * Y w) ^ 2 ∂μ := by
    intro c
    let Z : Ω → ℝ := fun w => c * X w + (1 - c) * Y w
    have hZ_neg : ∀ w, Z (neg w) = -Z w := fun w => by
      simp only [Z, (hneg_xy w).1, (hneg_xy w).2]
      ring
    have hIntZ : Integrable (fun w => u (Z w)) μ := hu_int c
    have hIntZ_neg : Integrable (fun w => u (-Z w)) μ := by
      have hcomp := (hneg.integrable_comp_emb neg.measurableEmbedding).mpr hIntZ
      simpa only [Function.comp_def, hZ_neg] using hcomp
    have hint_neg : ∫ w, u (-Z w) ∂μ = ∫ w, u (Z w) ∂μ := by
      have hc := hneg.integral_comp' (fun w => u (Z w))
      simpa only [hZ_neg] using hc
    have hsum : ∫ w, u (Z w) ∂μ + ∫ w, u (-Z w) ∂μ =
        ∫ w, (u (Z w) + u (-Z w)) ∂μ :=
      (MeasureTheory.integral_add hIntZ hIntZ_neg).symm
    rw [hint_neg, ← two_mul] at hsum
    rw [hsum]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    exact OMA.Proof_mo_24049.u_add_u_neg β (Z w)
  rcases eq_or_lt_of_le hβ with rfl | hβ_gt
  · have ha0 : ∫ w, u (a * X w + (1 - a) * Y w) ∂μ = 0 := by
      have h := hu_pair a
      simp at h
      exact h
    have hm0 : ∫ w, u ((1 / 2 : ℝ) * X w + (1 - 1 / 2 : ℝ) * Y w) ∂μ = 0 := by
      have h := hu_pair (1 / 2)
      simp at h
      simpa using h
    rw [ha0, hm0]
  · have hβ_sub : β - 1 ≠ 0 := by linarith
    have hIntSq : ∀ c : ℝ, Integrable (fun w => (c * X w + (1 - c) * Y w) ^ 2) μ := by
      intro c
      let Z : Ω → ℝ := fun w => c * X w + (1 - c) * Y w
      have hZ_neg : ∀ w, Z (neg w) = -Z w := fun w => by
        simp only [Z, (hneg_xy w).1, (hneg_xy w).2]
        ring
      have hIntZ : Integrable (fun w => u (Z w)) μ := hu_int c
      have hIntZ_neg : Integrable (fun w => u (-Z w)) μ := by
        have hcomp := (hneg.integrable_comp_emb neg.measurableEmbedding).mpr hIntZ
        simpa only [Function.comp_def, hZ_neg] using hcomp
      have hsum_int : Integrable (fun w => -(β - 1)⁻¹ * (u (Z w) + u (-Z w))) μ :=
        (hIntZ.add hIntZ_neg).const_mul (-(β - 1)⁻¹)
      have heq_sq : (fun w => -(β - 1)⁻¹ * (u (Z w) + u (-Z w))) = fun w => (Z w) ^ 2 := by
        ext w
        rw [show u (Z w) + u (-Z w) = -(β - 1) * (Z w) ^ 2 from OMA.Proof_mo_24049.u_add_u_neg β (Z w)]
        field_simp
      rwa [heq_sq] at hsum_int
    let Z : Ω → ℝ := fun w => a * X w + (1 - a) * Y w
    let Z' : Ω → ℝ := fun w => Z (swap w)
    let M : Ω → ℝ := fun w => (1 / 2 : ℝ) * X w + (1 - 1 / 2 : ℝ) * Y w
    have hIntZ : Integrable (fun w => (Z w) ^ 2) μ := hIntSq a
    have hIntZ' : Integrable (fun w => (Z' w) ^ 2) μ :=
      (hswap.integrable_comp_emb swap.measurableEmbedding).mpr hIntZ
    have hIntM : Integrable (fun w => (M w) ^ 2) μ := hIntSq (1 / 2)
    have hswap_eq : ∫ w, (Z' w) ^ 2 ∂μ = ∫ w, (Z w) ^ 2 ∂μ :=
      hswap.integral_comp' (fun w => (Z w) ^ 2)
    have hpt : ∀ w, 2 * (M w) ^ 2 ≤ (Z w) ^ 2 + (Z' w) ^ 2 := by
      intro w
      have hid : (Z w) ^ 2 + (Z' w) ^ 2 - 2 * (M w) ^ 2 =
          2 * ((a - 1 / 2) * (X w - Y w)) ^ 2 := by
        simp only [Z, Z', M, (hswap_xy w).1, (hswap_xy w).2]
        ring
      have hsq : 0 ≤ ((a - 1 / 2) * (X w - Y w)) ^ 2 := sq_nonneg _
      linarith
    have hint_le : ∫ w, 2 * (M w) ^ 2 ∂μ ≤ ∫ w, ((Z w) ^ 2 + (Z' w) ^ 2) ∂μ :=
      MeasureTheory.integral_mono (hIntM.const_mul 2) (hIntZ.add hIntZ') hpt
    rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_add hIntZ hIntZ', hswap_eq] at hint_le
    have hsq_le : ∫ w, (M w) ^ 2 ∂μ ≤ ∫ w, (Z w) ^ 2 ∂μ := by linarith
    have ha_pair := hu_pair a
    have hm_pair := hu_pair (1 / 2)
    rw [MeasureTheory.integral_const_mul] at ha_pair hm_pair
    change 2 * ∫ w, u (Z w) ∂μ = -(β - 1) * ∫ w, (Z w) ^ 2 ∂μ at ha_pair
    change 2 * ∫ w, u (M w) ∂μ = -(β - 1) * ∫ w, (M w) ^ 2 ∂μ at hm_pair
    change ∫ w, u (Z w) ∂μ ≤ ∫ w, u (M w) ∂μ
    nlinarith
