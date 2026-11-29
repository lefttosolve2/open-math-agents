import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace InfoTheory.Solutions.MrsGerberGeneral

open Set

/-- A positive interval version of Rolle's theorem, allowing its left endpoint to be zero. -/
private lemma rolle_zero {f f' : ℝ → ℝ} {u v : ℝ} (hu : 0 ≤ u) (huv : u < v)
    (hcont : ContinuousOn f (Icc u v)) (hderiv : ∀ z, 0 < z → HasDerivAt f (f' z) z)
    (hfu : f u = 0) (hfv : f v = 0) : ∃ z, u < z ∧ z < v ∧ f' z = 0 := by
  obtain ⟨z, hz, hzero⟩ := exists_hasDerivAt_eq_zero huv hcont (hfu.trans hfv.symm)
    (fun z hz => hderiv z (hu.trans_lt hz.1))
  exact ⟨z, hz.1, hz.2, hzero⟩

/-- The quadratic interpolating the value and slope at 1/2 and the value at 2. -/
private noncomputable def entropyQuadratic (x : ℝ) : ℝ :=
  -(Real.log 2) / 2 + (1 - Real.log 2) * (x - 1/2) +
    ((16 * Real.log 2 - 6) / 9) * (x - 1/2)^2

private lemma entropyQuadratic_le (x : ℝ) (hx : 0 ≤ x) (htwo : x ≤ 2) :
    entropyQuadratic x ≤ x * Real.log x := by
  have hlog : Real.log (1/2 : ℝ) = -Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub]
  rcases eq_or_ne x (1/2) with rfl | hhalf
  · rw [hlog]
    unfold entropyQuadratic
    ring_nf
    exact le_rfl
  rcases eq_or_lt_of_le htwo with rfl | htwo
  · unfold entropyQuadratic
    ring_nf
    exact le_rfl
  by_contra! hneg
  let t : ℝ := (x * Real.log x - entropyQuadratic x) / ((x - 1/2)^2 * (x - 2))
  have ht : 0 < t := by
    apply div_pos_of_neg_of_neg (sub_neg.mpr hneg)
    exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero (sub_ne_zero.mpr hhalf))
      (sub_neg.mpr htwo)
  let A : ℝ := (16 * Real.log 2 - 6) / 9
  let F : ℝ → ℝ := fun z =>
    z * Real.log z - entropyQuadratic z - t * ((z - 1/2)^2 * (z - 2))
  let F' : ℝ → ℝ := fun z =>
    Real.log z + 1 - (1 - Real.log 2 + 2 * A * (z - 1/2)) -
      t * (3 * z^2 - 6 * z + 9/4)
  let F'' : ℝ → ℝ := fun z => z⁻¹ - 2 * A - t * (6 * z - 6)
  have hF (z : ℝ) (hz : 0 < z) : HasDerivAt F (F' z) z := by
    have hid := (hasDerivAt_id z).sub_const (1/2 : ℝ)
    have hquad := (((hid.pow 2).const_mul A).const_add
      (-(Real.log 2) / 2)).add (hid.const_mul (1 - Real.log 2))
    have hcubic := ((hid.pow 2).mul ((hasDerivAt_id z).sub_const 2)).const_mul t
    convert ((Real.hasDerivAt_mul_log hz.ne').sub hquad).sub hcubic using 1
    · ext w
      dsimp [F, entropyQuadratic, A, id]
      ring
    · dsimp [F', id]
      ring
  have hF' (z : ℝ) (hz : 0 < z) : HasDerivAt F' (F'' z) z := by
    have hid := hasDerivAt_id z
    have hlinear := ((hid.sub_const (1/2 : ℝ)).const_mul (2 * A)).const_add
      (1 - Real.log 2)
    have hquad := ((((hid.pow 2).const_mul (3 : ℝ)).sub (hid.const_mul 6)).add_const
      (9/4)).const_mul t
    convert (((Real.hasDerivAt_log hz.ne').add_const 1).sub hlinear).sub hquad using 1
    · rfl
    · dsimp [F'', id]
      ring
  have hF_cont : Continuous F := by
    unfold F entropyQuadratic
    fun_prop
  have hF'_cont {u v : ℝ} (hu : 0 < u) : ContinuousOn F' (Icc u v) :=
    fun z hz => (hF' z (hu.trans_le hz.1)).continuousAt.continuousWithinAt
  have hFa : F (1/2) = 0 := by
    dsimp [F, entropyQuadratic]
    rw [hlog]
    ring
  have hFb : F 2 = 0 := by
    dsimp [F, entropyQuadratic]
    ring
  have hFx : F x = 0 := by
    dsimp only [F, t]
    rw [div_mul_cancel₀ _ (mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr hhalf))
      (sub_ne_zero.mpr htwo.ne))]
    exact sub_self _
  have hF'a : F' (1/2) = 0 := by
    dsimp [F']
    rw [hlog]
    ring
  have firstRolle {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hFu : F u = 0)
      (hFv : F v = 0) : ∃ z, u < z ∧ z < v ∧ F' z = 0 :=
    rolle_zero hu huv hF_cont.continuousOn hF hFu hFv
  have secondRolle {u v : ℝ} (hu : 0 < u) (huv : u < v) (hF'u : F' u = 0)
      (hF'v : F' v = 0) : ∃ z, u < z ∧ z < v ∧ F'' z = 0 :=
    rolle_zero hu.le huv (hF'_cont hu) hF' hF'u hF'v
  obtain ⟨u, v, w, hu, huv, hvw, hFu, hFv, hFw⟩ :
      ∃ u v w, 0 < u ∧ u < v ∧ v < w ∧ F' u = 0 ∧ F' v = 0 ∧ F' w = 0 := by
    rcases lt_or_gt_of_ne hhalf with hsmall | hlarge
    · obtain ⟨u, hxu, hua, hFu⟩ := firstRolle hx hsmall hFx hFa
      obtain ⟨w, haw, _, hFw⟩ :=
        firstRolle (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (1/2 : ℝ) < 2) hFa hFb
      exact ⟨u, 1/2, w, hx.trans_lt hxu, hua, haw, hFu, hF'a, hFw⟩
    · obtain ⟨v, hav, hvx, hFv⟩ :=
        firstRolle (by norm_num : (0 : ℝ) ≤ 1/2) hlarge hFa hFx
      obtain ⟨w, hxw, _, hFw⟩ := firstRolle hx htwo hFx hFb
      exact ⟨1/2, v, w, by norm_num, hav, hvx.trans hxw, hF'a, hFv, hFw⟩
  obtain ⟨p, hup, hpv, hp⟩ := secondRolle hu huv hFu hFv
  obtain ⟨q, hvq, _, hq⟩ := secondRolle (hu.trans huv) hvw hFv hFw
  have hpq := hpv.trans hvq
  have hinv := (inv_lt_inv₀ ((hu.trans hup).trans hpq) (hu.trans hup)).2 hpq
  have hterm := mul_lt_mul_of_pos_left (show (6 * p - 6) < 6 * q - 6 by linarith) ht
  dsimp [F''] at hp hq
  linarith

private lemma scaled_balance_bound (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hs : x + y + z = 3) (hsq : x^2 + y^2 + z^2 = 9/2) :
    Real.log 2 ≤ x * Real.log x + y * Real.log y + z * Real.log z := by
  have hle (a b c : ℝ) (hs : a + b + c = 3) (hsq : a^2 + b^2 + c^2 = 9/2) : a ≤ 2 := by
    by_contra! ha
    have heq : a^2 + (3-a)^2 / 2 + (b-c)^2 / 2 = 9/2 := by
      rw [show 3-a = b+c by linarith]
      nlinarith
    nlinarith [sq_nonneg (b-c), mul_pos (sub_pos.mpr ha) (show 0 < a by linarith)]
  have h₁ := entropyQuadratic_le x hx (hle x y z hs hsq)
  have h₂ := entropyQuadratic_le y hy (hle y z x (by linarith) (by linarith))
  have h₃ := entropyQuadratic_le z hz (hle z x y (by linarith) (by linarith))
  have hq : entropyQuadratic x + entropyQuadratic y + entropyQuadratic z = Real.log 2 := by
    unfold entropyQuadratic
    have hlin : (x - 1/2) + (y - 1/2) + (z - 1/2) = 3/2 := by linarith
    have hquad : (x - 1/2)^2 + (y - 1/2)^2 + (z - 1/2)^2 = 9/4 := by nlinarith
    rw [show
      -(Real.log 2) / 2 + (1 - Real.log 2) * (x - 1/2) +
        ((16 * Real.log 2 - 6) / 9) * (x - 1/2)^2 +
      (-(Real.log 2) / 2 + (1 - Real.log 2) * (y - 1/2) +
        ((16 * Real.log 2 - 6) / 9) * (y - 1/2)^2) +
      (-(Real.log 2) / 2 + (1 - Real.log 2) * (z - 1/2) +
        ((16 * Real.log 2 - 6) / 9) * (z - 1/2)^2) =
      -3 * Real.log 2 / 2 + (1 - Real.log 2) * ((x - 1/2) + (y - 1/2) + (z - 1/2)) +
        ((16 * Real.log 2 - 6) / 9) *
          ((x - 1/2)^2 + (y - 1/2)^2 + (z - 1/2)^2) by ring, hlin, hquad]
    ring
  linarith

/-- Above the threshold log₂(3) − 1/3, ternary collision probability is at most 1/2. -/
theorem collision_of_entropy (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hs : a + b + c = 1)
    (h : a * Real.log (3*a) + b * Real.log (3*b) + c * Real.log (3*c) ≤ Real.log 2 / 3) :
    a^2 + b^2 + c^2 ≤ 1/2 := by
  by_contra! hsq
  let x : ℝ := 3*a
  let y : ℝ := 3*b
  let z : ℝ := 3*c
  have hsum : x + y + z = 3 := by dsimp [x, y, z]; linarith
  have hnorm : 3/2 < (x-1)^2 + (y-1)^2 + (z-1)^2 := by
    dsimp [x, y, z]
    nlinarith
  let s : ℝ := (x-1)^2 + (y-1)^2 + (z-1)^2
  let t : ℝ := Real.sqrt ((3/2) / s)
  have hp : 0 < (3/2) / s := div_pos (by norm_num) (by dsimp [s]; linarith)
  have hu : (3/2) / s < 1 := (div_lt_one (show 0 < s by dsimp [s]; linarith)).2 hnorm
  have ht0 : 0 < t := Real.sqrt_pos.2 hp
  have ht1 : t < 1 := by simpa [t] using Real.sqrt_lt_sqrt hp.le hu
  have hnorm' : t^2 * s = 3/2 := by
    dsimp only [t]
    rw [Real.sq_sqrt hp.le, div_mul_cancel₀ _ (show s ≠ 0 by dsimp [s]; linarith)]
  let mix : ℝ → ℝ := fun r => t*r + (1-t)
  have hmix_sum : mix x + mix y + mix z = 3 := by
    dsimp [mix]
    nlinarith [congrArg (fun r : ℝ => t*r) hsum]
  have hmix_norm : (mix x)^2 + (mix y)^2 + (mix z)^2 = 9/2 := by
    dsimp only [mix] at hmix_sum ⊢
    dsimp only [s] at hnorm'
    nlinarith [hnorm']
  have hmono (r : ℝ) (hr : 0 ≤ r) : 0 ≤ mix r := by
    dsimp [mix]
    exact add_nonneg (mul_nonneg ht0.le hr) (sub_nonneg.mpr ht1.le)
  have hbound := scaled_balance_bound (mix x) (mix y) (mix z)
    (hmono x (by dsimp [x]; positivity)) (hmono y (by dsimp [y]; positivity))
    (hmono z (by dsimp [z]; positivity)) hmix_sum hmix_norm
  have hconvex (r : ℝ) (hr : 0 ≤ r) : mix r * Real.log (mix r) ≤ t * (r * Real.log r) := by
    have hJ := Real.convexOn_mul_log.2 (show r ∈ Ici (0 : ℝ) from hr)
      (show (1 : ℝ) ∈ Ici 0 by simp) ht0.le (sub_nonneg.mpr ht1.le)
      (show t + (1-t) = 1 by ring)
    simpa [mix, smul_eq_mul] using hJ
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hy : 0 ≤ y := by dsimp [y]; positivity
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hscaled : x * Real.log x + y * Real.log y + z * Real.log z ≤ Real.log 2 := by
    dsimp [x, y, z]
    linarith
  have hscaled' := mul_le_mul_of_nonneg_left hscaled ht0.le
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hstrict := mul_lt_mul_of_pos_right ht1 hlog
  linarith [hconvex x hx, hconvex y hy, hconvex z hz]

end InfoTheory.Solutions.MrsGerberGeneral
