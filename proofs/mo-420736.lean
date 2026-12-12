import OMAStatements.S_mo_420736
import Mathlib
-- Credit: @pankajarm

namespace OMA.X171w3A

open OMA.S_mo_420736

lemma phi_pos (r : Rat) : 0 < phiFn (r * r) := by
  unfold phiFn; apply div_pos <;> nlinarith [mul_self_nonneg r]

lemma part1 : ∀ f f' f'' : Rat, 0 < f →
      (warpedKRad f f'' ≤ 0 ↔ 0 ≤ f'') ∧
      (1 ≤ f' → warpedKTan f f' ≤ 0) := by
  intro f f' f'' hf
  refine ⟨?_, ?_⟩
  · unfold warpedKRad
    rw [neg_nonpos]
    exact ⟨fun h => by simpa using (div_nonneg_iff.mp h).elim (fun h => h.1) (fun h => absurd h.2 (not_le.mpr hf)),
      fun h => div_nonneg h hf.le⟩
  · intro h; unfold warpedKTan
    apply div_nonpos_of_nonpos_of_nonneg
    · nlinarith
    · positivity

lemma part2 : ∀ r s : Rat,
      metricB r s * metricB r s - (r * s) * (r * s) = cartesianPerturb r s ∧
      0 ≤ cartesianPerturb r s := by
  intro r s
  refine ⟨?_, ?_⟩
  · unfold metricB cartesianPerturb psiFn; ring
  · unfold cartesianPerturb
    have := phi_pos r
    have h0 := (phi_pos r).le
    apply mul_nonneg
    · have : 0 ≤ r * r * s * s := by nlinarith [mul_nonneg (mul_self_nonneg r) (mul_self_nonneg s)]
      have := mul_nonneg this (mul_nonneg h0 h0)
      linarith
    · nlinarith [mul_nonneg (mul_self_nonneg r) (mul_self_nonneg s), mul_self_nonneg (r * r * s * s)]

lemma part3 : ∀ r s u v : Rat, 0 < r → 0 < s →
      0 < u * u * (metricA r * metricA r) + v * v * (metricB r s * metricB r s) →
      0 < metricB r s ∧ 0 ≤ metricB_rr r s ∧ radialK r s u v ≤ 0 := by
  intro r s u v hr hs hd
  have hB : 0 < metricB r s := by
    unfold metricB psiFn; have := phi_pos r; positivity
  have hBrr : 0 ≤ metricB_rr r s := by
    unfold metricB_rr psiDeriv2; positivity
  refine ⟨hB, hBrr, ?_⟩
  unfold radialK
  rw [neg_div]
  rw [neg_nonpos]
  apply div_nonneg _ hd.le
  have := mul_self_nonneg v
  have := mul_nonneg hB.le hBrr
  nlinarith [mul_nonneg (mul_self_nonneg v) (mul_nonneg hB.le hBrr)]

lemma tk (r : Rat) (hr : 0 < r) : tangentialK r 1 0 =
        (2 * r * r) / ((r * r + 1) * (r * r * r * r + 3 * r * r + 1)) := by
  unfold tangentialK metricA metricB_tt metricB_r metricB psiFn psiDeriv phiFn
  have h1 : r * r + 1 ≠ 0 := by positivity
  have h1' : 1 + r * r ≠ 0 := by positivity
  have h2 : r * r * r * r + 3 * r * r + 1 ≠ 0 := by positivity
  have h3 : r ≠ 0 := hr.ne'
  have h4 : r * 1 + r * r * r * ((2 + r * r) / (1 + r * r)) * (1 * 1 * 1) ≠ 0 := by positivity
  field_simp
  ring

lemma part4 : (∀ r : Rat, 0 < r →
      tangentialK r 1 0 =
        (2 * r * r) / ((r * r + 1) * (r * r * r * r + 3 * r * r + 1)) ∧
      0 < tangentialK r 1 0) ∧
      tangentialK 1 1 0 = 1 / 5 := by
  refine ⟨fun r hr => ⟨tk r hr, ?_⟩, ?_⟩
  · rw [tk r hr]; positivity
  · rw [tk 1 one_pos]; norm_num

end OMA.X171w3A

theorem OMA.solution : type_of% @OMA.S_mo_420736.main :=
  ⟨OMA.X171w3A.part1, OMA.X171w3A.part2, OMA.X171w3A.part3, OMA.X171w3A.part4⟩
