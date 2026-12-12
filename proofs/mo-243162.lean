import OMAStatements.S_mo_243162
import Mathlib
open Real OMA.S_mo_243162
noncomputable abbrev L (t : ℝ) : ℝ := leg (1/2) t t
private lemma legOne (t : ℝ) : leg 1 t t = 0 := by
  simp [leg, ← sq, cosh_sq_sub_sinh_sq, arcosh_zero]
private lemma hL (t : ℝ) (ht : 0 ≤ t) : 0 ≤ L t ∧ L t ≤ 2*t := by
  have harg : (1:ℝ) ≤ cosh t * cosh t - sinh t * sinh t * (1/2) := by
    nlinarith [sinh_sq t, sq_nonneg (sinh t)]
  refine ⟨arcosh_nonneg harg, ?_⟩
  unfold L leg
  rw [← arcosh_cosh (show 0 ≤ 2*t by positivity)]
  refine (arcosh_le_arcosh (zero_lt_one.trans_le harg) (cosh_pos _)).mpr ?_
  rw [cosh_two_mul]
  nlinarith [sinh_sq t, sq_nonneg (sinh t)]
private lemma legPos : 0 < L 1 :=
  arcosh_pos (by nlinarith [sinh_sq 1,
    sq_pos_of_pos (sinh_pos_iff.mpr (show (0:ℝ)<1 by norm_num))])
private lemma distEq (t : ℝ) (ht : 0 ≤ t) : crossDist 1 (1/2) t t = L t := by
  simp only [crossDist, legOne, zero_pow (by decide : 2 ≠ 0), zero_add, sqrt_sq ((hL t ht).1)]
private lemma identityC (x y : ℝ) (hx : 0 < x) :
    (cosh x * cosh x - cosh (2*y)) / (sinh x * sinh x) = 1-2*(sinh y/sinh x)^2 := by
  have hs : sinh x ≠ 0 := ne_of_gt (sinh_pos_iff.mpr hx)
  rw [cosh_two_mul, cosh_sq, ← sq, ← sq, cosh_sq]
  field_simp
  ring
private lemma eqCos (b t : ℝ) (hb : 0 < b) (ht : 0 < t) :
    cmpCos b 1 (1/2) t t = 1 - 2*(sinh (b*L t/2)/sinh (b*(sqrt 2*t)))^2 := by
  unfold cmpCos
  rw [distEq t ht.le]
  convert identityC (b*(sqrt 2*t)) (b*L t/2) (by positivity) using 1 <;> ring_nf
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_243162.main) := by
  rintro ⟨b, hb, h⟩
  set A := sinh (b*L 1/2)/sinh (b*(sqrt 2*1)) with hA
  have hApos : 0 < A :=
    div_pos (sinh_pos_iff.mpr (by have := legPos; positivity))
      (sinh_pos_iff.mpr (by positivity))
  set T := 1 + (1/A)/((sqrt 2-1)*b) with hT
  have hd : 0 < (sqrt 2-1)*b :=
    mul_pos (by nlinarith [sq_sqrt (show (0:ℝ) ≤ 2 by norm_num), sqrt_nonneg 2]) hb
  have hT1 : 1 ≤ T := by
    rw [hT]; linarith [div_pos (one_div_pos.mpr hApos) hd]
  have hTp : 0 < T := by linarith
  have hz : 1/A < (sqrt 2-1)*b*T := by
    rw [hT, mul_add, mul_one, mul_div_cancel₀ _ hd.ne']; linarith
  have hcz : 1/A < cosh ((sqrt 2-1)*b*T) :=
    lt_trans hz (lt_trans (self_lt_sinh_iff.mpr (lt_trans (one_div_pos.mpr hApos) hz))
      (sinh_lt_cosh _))
  have hB : sinh (b*L T/2)/sinh (b*(sqrt 2*T)) < A := by
    have hn : sinh (b*L T/2) ≤ sinh (b*T) :=
      sinh_le_sinh.mpr (by linarith [mul_le_mul_of_nonneg_left (hL T hTp.le).2 hb.le])
    have hden : sinh (b*T) * cosh ((sqrt 2-1)*b*T) ≤ sinh (b*(sqrt 2*T)) := by
      rw [show b*(sqrt 2*T) = b*T + (sqrt 2-1)*b*T by ring, sinh_add]
      exact le_add_of_nonneg_right (mul_nonneg (cosh_pos _).le
        (sinh_nonneg_iff.mpr (lt_trans (one_div_pos.mpr hApos) hz).le))
    rw [div_lt_iff₀ (sinh_pos_iff.mpr (by positivity))]
    nlinarith [mul_le_mul_of_nonneg_left hden hApos.le,
      mul_lt_mul_of_pos_right ((div_lt_iff₀ hApos).mp hcz) (sinh_pos_iff.mpr (mul_pos hb hTp))]
  have hr0 : 0 ≤ sinh (b*L T/2)/sinh (b*(sqrt 2*T)) := by
    have hl := (hL T hTp.le).1
    exact div_nonneg (sinh_nonneg_iff.mpr (by positivity))
      (sinh_pos_iff.mpr (by positivity)).le
  have hc := h 1 (by constructor <;> norm_num) (1/2) (by constructor <;> norm_num)
    (by rw [cos_pi_div_four]; nlinarith [sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)])
    1 1 T T one_pos one_pos hT1 hT1
  rw [eqCos b T hb hTp, eqCos b 1 hb one_pos, ← hA] at hc
  nlinarith [mul_pos (sub_pos.mpr hB) (add_pos_of_pos_of_nonneg hApos hr0)]
