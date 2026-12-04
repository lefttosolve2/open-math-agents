import OMAStatements.S_mo_179991

namespace OMA.X_mo_179991

open OMA.S_mo_179991

lemma scaledPower (q d a : ℝ) (hd : 0 < d) (ha : 0 ≤ a) :
    d ^ q * (a / d) ^ q = a ^ q := by
  rw [← Real.mul_rpow hd.le (div_nonneg ha hd.le)]
  exact congrArg (fun t : ℝ => t ^ q) (by field_simp)

lemma powerGrouping (q x y : ℝ) (hx : x < 1) (hy : 0 ≤ y) (hxy : x + y ≤ 1) :
    powerSum q x + (1 - x) ^ q * (powerSum q (y / (1 - x)) - 1) =
      x ^ q + y ^ q + (1 - x - y) ^ q := by
  have hd : 0 < 1 - x := sub_pos.mpr hx
  have hdiff : 1 - y / (1 - x) = (1 - x - y) / (1 - x) := by
    field_simp <;> ring
  unfold powerSum
  rw [hdiff]
  linear_combination scaledPower q (1 - x) y hd hy +
    scaledPower q (1 - x) (1 - x - y) hd (by linarith)

lemma exponentiatedRenyi (q t : ℝ) (hq : q ≠ 1) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    Real.exp ((1 - q) * renyi q t) = powerSum q t := by
  have hq' : 1 - q ≠ 0 := sub_ne_zero.mpr hq.symm
  have hp : 0 < powerSum q t := by
    unfold powerSum
    by_cases h : 0 < t
    · exact add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos h _) (Real.rpow_nonneg (sub_nonneg.mpr ht') _)
    · exact add_pos_of_nonneg_of_pos (Real.rpow_nonneg ht _) (Real.rpow_pos_of_pos (by linarith) _)
  have he : (1 - q) * renyi q t = Real.log (powerSum q t) := by
    unfold renyi
    field_simp
  rw [he, Real.exp_log hp]

end OMA.X_mo_179991

open OMA.S_mo_179991 OMA.X_mo_179991 in
theorem OMA.solution : type_of% @OMA.S_mo_179991.main := by
  intro q hq
  have hq' : 1 - q ≠ 0 := sub_ne_zero.mpr hq.symm
  refine ⟨?_, ?_, ?_⟩
  · intro p r hp hr
    unfold qInformation
    rw [Real.mul_rpow hp.le hr.le]
    field_simp <;> ring
  · intro x hx hx'
    have hd : 0 < 1 - x := sub_pos.mpr hx'
    unfold tsallis powerSum qInformation
    rw [Real.rpow_sub_one hx.ne', Real.rpow_sub_one hd.ne']
    field_simp <;> ring
  · intro x y hx hx' hy hy' hxy _
    have hpg : powerSum q x + (1 - x) ^ q * (powerSum q (y / (1 - x)) - 1) =
        powerSum q y + (1 - y) ^ q * (powerSum q (x / (1 - y)) - 1) := by
      rw [powerGrouping q x y hx' hy hxy, powerGrouping q y x hy' hx (by linarith)]
      rw [show 1 - x - y = 1 - y - x by ring]
      ring
    constructor
    · unfold tsallis
      simp_rw [← mul_div_assoc, ← add_div]
      congr 1
      linear_combination hpg
    · have hd : 0 < 1 - x := sub_pos.mpr hx'
      have he : 0 < 1 - y := sub_pos.mpr hy'
      rw [exponentiatedRenyi q x hq hx hx'.le, exponentiatedRenyi q y hq hy hy'.le,
        exponentiatedRenyi q (y / (1 - x)) hq (div_nonneg hy hd.le) ((div_le_one hd).mpr (by linarith)),
        exponentiatedRenyi q (x / (1 - y)) hq (div_nonneg hx he.le) ((div_le_one he).mpr (by linarith))]
      exact hpg
