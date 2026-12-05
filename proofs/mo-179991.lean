import OMAStatements.S_mo_179991

open OMA.S_mo_179991

namespace OMA.P_mo_179991

lemma cancelAdd (a b c : ℝ) (hc : c ≠ 0) : c * (a / c + b / c) = a + b := by
  field_simp

lemma cancelOne (a c : ℝ) (hc : c ≠ 0) : c * (a / c) = a := by
  field_simp

lemma prodRule (u v c : ℝ) (hc : c ≠ 0) :
    (u * v - 1) / c = (u - 1) / c + (v - 1) / c + c * ((u - 1) / c) * ((v - 1) / c) := by
  field_simp
  ring

lemma mulPow (x q : ℝ) (hx : 0 < x) : x * x ^ (q - 1) = x ^ q := by
  rw [Real.rpow_sub_one hx.ne']
  field_simp

lemma psPos (q t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : 0 < powerSum q t := by
  unfold powerSum
  by_cases h : 0 < t
  · have h1 := Real.rpow_pos_of_pos h q
    have h2 := Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ 1 - t) q
    linarith
  · have h0 : (0 : ℝ) < 1 - t := by linarith [not_lt.mp h]
    have h1 := Real.rpow_pos_of_pos h0 q
    have h2 := Real.rpow_nonneg ht0 q
    linarith

lemma expRenyi (q t : ℝ) (hq : q ≠ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.exp ((1 - q) * renyi q t) = powerSum q t := by
  have hq' : (1 : ℝ) - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hq)
  have e : (1 - q) * renyi q t = Real.log (powerSum q t) := by
    unfold renyi
    exact cancelOne _ _ hq'
  rw [e, Real.exp_log (psPos q t ht0 ht1)]

lemma group (q x y : ℝ) (hx1 : x < 1) (hy0 : 0 ≤ y) (hxy : x + y ≤ 1) :
    (1 - x) ^ q * powerSum q (y / (1 - x)) = y ^ q + (1 - x - y) ^ q := by
  have h1 : 0 < 1 - x := by linarith
  have h2 : 0 ≤ 1 - x - y := by linarith
  have h1' : (1 : ℝ) - x ≠ 0 := h1.ne'
  have h3 : 1 - y / (1 - x) = (1 - x - y) / (1 - x) := by
    rw [eq_div_iff h1']
    field_simp
  have h5 : (1 - x) ^ q ≠ 0 := (Real.rpow_pos_of_pos h1 q).ne'
  unfold powerSum
  rw [h3, Real.div_rpow hy0 h1.le, Real.div_rpow h2 h1.le]
  exact cancelAdd _ _ _ h5

lemma tsSide (q x y : ℝ) (hx1 : x < 1) (hy0 : 0 ≤ y) (hxy : x + y ≤ 1) :
    tsallis q x + (1 - x) ^ q * tsallis q (y / (1 - x)) =
      (x ^ q + y ^ q + (1 - x - y) ^ q - 1) / (1 - q) := by
  have hB := group q x y hx1 hy0 hxy
  have e : tsallis q x + (1 - x) ^ q * tsallis q (y / (1 - x)) =
      (powerSum q x - 1 + ((1 - x) ^ q * powerSum q (y / (1 - x)) - (1 - x) ^ q)) / (1 - q) := by
    unfold tsallis
    ring
  rw [e, hB]
  unfold powerSum
  ring

lemma reSide (q x y : ℝ) (hq : q ≠ 1) (hx0 : 0 ≤ x) (hx1 : x < 1) (hy0 : 0 ≤ y)
    (hxy : x + y ≤ 1) :
    Real.exp ((1 - q) * renyi q x) +
        (1 - x) ^ q * (Real.exp ((1 - q) * renyi q (y / (1 - x))) - 1) =
      x ^ q + y ^ q + (1 - x - y) ^ q := by
  have hB := group q x y hx1 hy0 hxy
  have h1 : 0 < 1 - x := by linarith
  have hd0 : 0 ≤ y / (1 - x) := div_nonneg hy0 h1.le
  have hd1 : y / (1 - x) ≤ 1 := by
    rw [div_le_one h1]
    linarith
  rw [expRenyi q x hq hx0 hx1.le, expRenyi q (y / (1 - x)) hq hd0 hd1]
  have e : powerSum q x + (1 - x) ^ q * (powerSum q (y / (1 - x)) - 1) =
      powerSum q x + ((1 - x) ^ q * powerSum q (y / (1 - x)) - (1 - x) ^ q) := by
    ring
  rw [e, hB]
  unfold powerSum
  ring

end OMA.P_mo_179991

open OMA.P_mo_179991

theorem OMA.solution : type_of% @OMA.S_mo_179991.main := by
  intro q hq
  have hq' : (1 : ℝ) - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hq)
  refine ⟨?_, ?_, ?_⟩
  · intro p r hp hr
    unfold qInformation
    rw [Real.mul_rpow hp.le hr.le]
    exact prodRule _ _ _ hq'
  · intro x hx0 hx1
    have h1 : 0 < 1 - x := by linarith
    unfold tsallis powerSum qInformation
    rw [← mulPow x q hx0, ← mulPow (1 - x) q h1]
    ring
  · intro x y hx0 hx1 hy0 hy1 hxy _
    have hsw : (1 : ℝ) - y - x = 1 - x - y := by ring
    have hyx : y + x ≤ 1 := by linarith
    refine ⟨?_, ?_⟩
    · rw [tsSide q x y hx1 hy0 hxy, tsSide q y x hy1 hx0 hyx, hsw]
      ring
    · rw [reSide q x y hq hx0 hx1 hy0 hxy, reSide q y x hq hy0 hy1 hx0 hyx, hsw]
      ring
