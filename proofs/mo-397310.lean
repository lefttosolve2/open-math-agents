import OMAStatements.S_mo_397310
import Mathlib

-- Problem: mo-397310
-- Upstream: https://mathoverflow.net/questions/397310
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_397310

open OMA.S_mo_397310 Real

private lemma sin_pos' {v : ℝ} (hv : 0 < v) (hv' : v < π / 2) : 0 < sin v :=
  sin_pos_of_pos_of_lt_pi hv (by linarith [pi_pos])

private lemma cos_pos' {v : ℝ} (hv : 0 < v) (hv' : v < π / 2) : 0 < cos v :=
  cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hv'⟩

private lemma sin_inj {v w : ℝ} (hv : 0 < v) (hv' : v < π / 2)
    (hw : 0 < w) (hw' : w < π / 2) (h : sin v = sin w) : v = w :=
  injOn_sin ⟨by linarith [pi_pos], hv'.le⟩ ⟨by linarith [pi_pos], hw'.le⟩ h

private lemma logTan_deriv {v : ℝ} (hv : 0 < v) (hv' : v < π / 2) :
    HasDerivAt (fun w : ℝ => log (tan (w / 2))) (1 / sin v) v := by
  have hh : v / 2 < π / 2 := by linarith
  have hs := sin_pos' (show 0 < v / 2 by positivity) hh
  have hc := cos_pos' (show 0 < v / 2 by positivity) hh
  have ht : tan (v / 2) ≠ 0 := by
    rw [tan_eq_sin_div_cos]
    exact div_ne_zero hs.ne' hc.ne'
  have h := (hasDerivAt_log ht).comp v
    ((hasDerivAt_tan hc.ne').comp v ((hasDerivAt_id v).div_const 2))
  refine h.congr_deriv ?_
  change (tan (v / 2))⁻¹ * (1 / cos (v / 2) ^ 2 * (1 / 2)) = 1 / sin v
  have hsin : sin v = 2 * sin (v / 2) * cos (v / 2) := by
    have hh' := sin_two_mul (v / 2)
    rwa [show 2 * (v / 2) = v by ring] at hh'
  rw [hsin, tan_eq_sin_div_cos]
  field_simp

lemma forms (a b u v : ℝ) (hs : 0 < sin v) :
    vecDot3 (diniDu a b u v) (diniDu a b u v) = a ^ 2 * sin v ^ 2 + b ^ 2 ∧
    vecDot3 (diniDu a b u v) (diniDv a u v) = a * b * cos v ^ 2 / sin v ∧
    vecDot3 (diniDv a u v) (diniDv a u v) = a ^ 2 * cos v ^ 2 / sin v ^ 2 := by
  simp only [vecDot3, diniDu, diniDv, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one']
  constructor
  · linear_combination a ^ 2 * sin v ^ 2 * sin_sq_add_cos_sq u
  constructor
  · ring
  · field_simp
    linear_combination a ^ 2 * cos v ^ 2 * sin v ^ 2 * sin_sq_add_cos_sq u +
      a ^ 2 * cos v ^ 2 * sin_sq_add_cos_sq v

lemma derivatives (a b u v : ℝ) (hv : 0 < v) (hv' : v < π / 2) :
    (∀ i : Fin 3, HasDerivAt (fun w => diniSurface a b w v i) (diniDu a b u v i) u) ∧
    (∀ i : Fin 3, HasDerivAt (fun w => diniSurface a b u w i) (diniDv a u v i) v) := by
  constructor
  · intro i
    fin_cases i
    · simpa [diniSurface, diniDu, neg_mul, mul_neg] using
        ((hasDerivAt_cos u).const_mul a).mul_const (sin v)
    · simpa [diniSurface, diniDu] using
        ((hasDerivAt_sin u).const_mul a).mul_const (sin v)
    · simpa [diniSurface, diniDu] using
        ((hasDerivAt_id u).const_mul b).const_add (a * (cos v + log (tan (v / 2))))
  · intro i
    fin_cases i
    · simpa [diniSurface, diniDv] using (hasDerivAt_sin v).const_mul (a * cos u)
    · simpa [diniSurface, diniDv] using (hasDerivAt_sin v).const_mul (a * sin u)
    · have h := (((hasDerivAt_cos v).add (logTan_deriv hv hv')).const_mul a).add_const (b * u)
      refine h.congr_deriv ?_
      change a * (-sin v + 1 / sin v) = a * (cos v ^ 2 / sin v)
      field_simp [(sin_pos' hv hv').ne']
      linear_combination -a * sin_sq_add_cos_sq v

lemma surface_inj (a b u v w z : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hv : 0 < v) (hv' : v < π / 2) (hz : 0 < z) (hz' : z < π / 2)
    (h : diniSurface a b u v = diniSurface a b w z) : u = w ∧ v = z := by
  have h₀ := congrFun h (0 : Fin 3)
  have h₁ := congrFun h (1 : Fin 3)
  simp only [diniSurface, Matrix.cons_val_zero, Matrix.cons_val_one] at h₀ h₁
  have hnorm : a ^ 2 * sin v ^ 2 = a ^ 2 * sin z ^ 2 := by
    linear_combination (a * cos u * sin v + a * cos w * sin z) * h₀ +
      (a * sin u * sin v + a * sin w * sin z) * h₁ -
      a ^ 2 * sin v ^ 2 * sin_sq_add_cos_sq u + a ^ 2 * sin z ^ 2 * sin_sq_add_cos_sq w
  have hs : sin v = sin z := by
    have hh := mul_left_cancel₀ (pow_ne_zero 2 ha.ne') hnorm
    exact (sq_eq_sq₀ (sin_pos' hv hv').le (sin_pos' hz hz').le).1 hh
  have he := sin_inj hv hv' hz hz' hs
  subst z
  have h₂ := congrFun h (2 : Fin 3)
  change a * (cos v + log (tan (v / 2))) + b * u =
    a * (cos v + log (tan (v / 2))) + b * w at h₂
  exact ⟨mul_left_cancel₀ hb.ne' (add_left_cancel h₂), rfl⟩

private noncomputable def den (a b v : ℝ) : ℝ := sqrt (a ^ 2 * sin v ^ 2 + b ^ 2)

private lemma den_pos (a : ℝ) {b : ℝ} (hb : 0 < b) (v : ℝ) : 0 < den a b v := by
  unfold den
  positivity

private lemma den_sq (a b v : ℝ) : den a b v ^ 2 = a ^ 2 * sin v ^ 2 + b ^ 2 :=
  sq_sqrt (by positivity)

private lemma coords (a b u v : ℝ) :
    diniToH2 a b u v =
      (exp (diniRho a b u v) * (a * sin v / den a b v),
        exp (diniRho a b u v) * (b / den a b v)) := rfl

lemma wedge_mem (a b u v : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hv : 0 < v) (hv' : v < π / 2) : inHyperbolicWedge a b (diniToH2 a b u v) := by
  have hd := den_pos a hb v
  have hs := sin_pos' hv hv'
  have hs' : sin v < 1 := by
    rw [← sin_pi_div_two]
    exact strictMonoOn_sin ⟨by linarith [pi_pos], hv'.le⟩
      ⟨by linarith [pi_pos], le_rfl⟩ hv'
  rw [coords]
  refine ⟨by positivity, by positivity, ?_⟩
  change b * (exp (diniRho a b u v) * (a * sin v / den a b v)) <
    a * (exp (diniRho a b u v) * (b / den a b v))
  calc
    _ = (a * b * exp (diniRho a b u v) / den a b v) * sin v := by ring
    _ < (a * b * exp (diniRho a b u v) / den a b v) * 1 :=
      mul_lt_mul_of_pos_left hs' (by positivity)
    _ = _ := by ring

lemma wedge_surj (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (p : ℝ × ℝ) (hp : inHyperbolicWedge a b p) :
    ∃! uv : ℝ × ℝ, (0 < uv.2 ∧ uv.2 < π / 2) ∧ diniToH2 a b uv.1 uv.2 = p := by
  obtain ⟨hy, hx, hxy⟩ := hp
  let t := b * p.1 / (a * p.2)
  have ht : 0 < t := by dsimp [t]; positivity
  have ht' : t < 1 := (div_lt_one (by positivity)).2 hxy
  let v := arcsin t
  have hv : 0 < v := arcsin_pos.2 ht
  have hv' : v < π / 2 := arcsin_lt_pi_div_two.2 ht'
  have hsv : sin v = t := sin_arcsin (by linarith) ht'.le
  have hd := den_pos a hb v
  have htarget : 0 < p.2 * den a b v / b := by positivity
  let u := (log (p.2 * den a b v / b) - diniRho a b 0 v) / b
  have hr (w : ℝ) : diniRho a b w v = b * w + diniRho a b 0 v := by
    unfold diniRho
    ring
  have he : exp (diniRho a b u v) = p.2 * den a b v / b := by
    rw [hr, show b * u + diniRho a b 0 v = log (p.2 * den a b v / b) by
      dsimp [u]
      field_simp
      ring, exp_log htarget]
  have hmap : diniToH2 a b u v = p := by
    rw [coords, he, hsv]
    apply Prod.ext
    · dsimp [t]
      field_simp
    · dsimp
      field_simp
  refine ⟨(u, v), ⟨⟨hv, hv'⟩, hmap⟩, ?_⟩
  rintro ⟨w, z⟩ ⟨⟨hz, hz'⟩, hwz⟩
  change diniToH2 a b w z = p at hwz
  have hray (U V : ℝ) :
      b * (diniToH2 a b U V).1 = a * sin V * (diniToH2 a b U V).2 := by
    rw [coords]
    dsimp
    ring
  have hzsin := hray w z
  rw [hwz, ← hmap, hray] at hzsin
  rw [hmap] at hzsin
  have hzv : z = v := by
    apply sin_inj hz hz' hv hv'
    exact mul_left_cancel₀ ha.ne' (mul_right_cancel₀ hy.ne' hzsin.symm)
  subst z
  have hw := congrArg Prod.snd (hwz.trans hmap.symm)
  simp only [coords] at hw
  change exp (diniRho a b w v) * (b / den a b v) =
    exp (diniRho a b u v) * (b / den a b v) at hw
  have hue := exp_injective (mul_right_cancel₀ (div_ne_zero hb.ne' hd.ne') hw)
  rw [hr w, hr u] at hue
  have huw : w = u := mul_left_cancel₀ hb.ne' (add_right_cancel hue)
  exact Prod.ext huw rfl

private lemma rho_v (a b u v : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hab : a ^ 2 + b ^ 2 = 1) (hv : 0 < v) (hv' : v < π / 2) :
    HasDerivAt (diniRho a b u) (a * b ^ 2 * cos v ^ 2 / (sin v * den a b v ^ 2)) v := by
  have hs := sin_pos' hv hv'
  have hc := cos_pos' hv hv'
  have ha' : a < 1 := by nlinarith
  have hac : a * cos v < 1 :=
    (mul_le_of_le_one_right ha.le (cos_le_one v)).trans_lt ha'
  have hp : 0 < 1 - a * cos v := sub_pos.mpr hac
  have hq : 0 < 1 + a * cos v := by positivity
  have hn := ((hasDerivAt_cos v).const_mul a).const_sub 1
  have hm := ((hasDerivAt_cos v).const_mul a).const_add 1
  have hlog := (hasDerivAt_log (div_ne_zero hp.ne' hq.ne')).comp v (hn.div hm hq.ne')
  have h := ((logTan_deriv hv hv').const_mul a).const_add (b * u) |>.sub
    (hlog.const_mul (1 / 2))
  refine h.congr_deriv ?_
  have hden : den a b v ^ 2 = (1 - a * cos v) * (1 + a * cos v) := by
    rw [den_sq]
    linear_combination a ^ 2 * sin_sq_add_cos_sq v + hab
  have hrel : (1 - a * cos v) * (1 + a * cos v) - sin v ^ 2 = b ^ 2 * cos v ^ 2 := by
    linear_combination -sin_sq_add_cos_sq v - cos v ^ 2 * hab
  change a * (1 / sin v) - (1 / 2) *
    (((1 - a * cos v) / (1 + a * cos v))⁻¹ *
      ((-(a * -sin v) * (1 + a * cos v) - (1 - a * cos v) * (a * -sin v)) /
        (1 + a * cos v) ^ 2)) = _
  calc
    _ = a * ((1 - a * cos v) * (1 + a * cos v) - sin v ^ 2) /
        (sin v * ((1 - a * cos v) * (1 + a * cos v))) := by
      field_simp
      ring
    _ = _ := by rw [hrel, hden]; ring

private lemma rho_u (a b u v : ℝ) :
    HasDerivAt (fun w => diniRho a b w v) b u := by
  have h := (((hasDerivAt_id u).const_mul b).add_const (a * log (tan (v / 2)))).sub_const
    ((1 / 2) * log ((1 - a * cos v) / (1 + a * cos v)))
  exact h.congr_deriv (by simp)

private lemma den_deriv (a b v : ℝ) (hb : 0 < b) :
    HasDerivAt (den a b) ((a * sin v) * (a * cos v) / den a b v) v := by
  have hpos : 0 < a ^ 2 * sin v ^ 2 + b ^ 2 := by positivity
  have h := (((hasDerivAt_sin v).pow 2).const_mul (a ^ 2)).add_const (b ^ 2)
  refine (h.sqrt hpos.ne').congr_deriv ?_
  change a ^ 2 * (2 * sin v ^ (2 - 1) * cos v) / (2 * den a b v) = _
  simp only [Nat.reduceSub, pow_one]
  ring

private lemma rotate_sq (t b U V : ℝ) :
    (t * U + b * V) ^ 2 + (b * U - t * V) ^ 2 =
      (t ^ 2 + b ^ 2) * (U ^ 2 + V ^ 2) := by ring

private lemma induced (a b u v du dv : ℝ) (hs : 0 < sin v) :
    vecDot3
      (fun i => du * diniDu a b u v i + dv * diniDv a u v i)
      (fun i => du * diniDu a b u v i + dv * diniDv a u v i) =
      (a ^ 2 * sin v ^ 2 + b ^ 2) * du ^ 2 +
        2 * (a * b * cos v ^ 2 / sin v) * du * dv +
        (a ^ 2 * cos v ^ 2 / sin v ^ 2) * dv ^ 2 := by
  obtain ⟨E, F, G⟩ := forms a b u v hs
  rw [← E, ← F, ← G]
  unfold vecDot3
  ring

lemma metric (a b u v : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hab : a ^ 2 + b ^ 2 = 1) (hv : 0 < v) (hv' : v < π / 2) :
    ∃ (xu xv yu yv : ℝ),
      HasDerivAt (fun u' => (diniToH2 a b u' v).1) xu u ∧
      HasDerivAt (fun v' => (diniToH2 a b u v').1) xv v ∧
      HasDerivAt (fun u' => (diniToH2 a b u' v).2) yu u ∧
      HasDerivAt (fun v' => (diniToH2 a b u v').2) yv v ∧
      ∀ (du dv : ℝ),
        ((xu * du + xv * dv) ^ 2 + (yu * du + yv * dv) ^ 2) / (diniToH2 a b u v).2 ^ 2 =
          vecDot3
            (fun i => du * diniDu a b u v i + dv * diniDv a u v i)
            (fun i => du * diniDu a b u v i + dv * diniDv a u v i) := by
  let s := sin v
  let c := cos v
  let t := a * s
  let k := a * c
  let d := den a b v
  let e := exp (diniRho a b u v)
  let r := a * b ^ 2 * c ^ 2 / (s * d ^ 2)
  have hs : 0 < s := sin_pos' hv hv'
  have hd : 0 < d := den_pos a hb v
  have he : 0 < e := exp_pos _
  have hd₂ : d ^ 2 = t ^ 2 + b ^ 2 := by
    dsimp [t, s, d]
    rw [den_sq]
    ring
  have huc := (rho_u a b u v).exp
  have hvc := (rho_v a b u v ha hb hab hv hv').exp
  have ht := (hasDerivAt_sin v).const_mul a
  have hden := den_deriv a b v hb
  refine ⟨e / d * (t * b), e / d * (t * r + b * (b * k / d ^ 2)),
    e / d * (b * b), e / d * (b * r - t * (b * k / d ^ 2)), ?_, ?_, ?_, ?_, ?_⟩
  · refine (huc.mul_const (t / d)).congr_deriv ?_
    change e * b * (t / d) = _
    ring
  · refine (hvc.mul (ht.div hden hd.ne')).congr_deriv ?_
    change e * r * (t / d) + e * ((k * d - t * (t * k / d)) / d ^ 2) = _
    field_simp
    linear_combination k * hd₂
  · refine (huc.mul_const (b / d)).congr_deriv ?_
    change e * b * (b / d) = _
    ring
  · refine (hvc.mul ((hasDerivAt_const v b).div hden hd.ne')).congr_deriv ?_
    change e * r * (b / d) + e * ((0 * d - b * (t * k / d)) / d ^ 2) = _
    ring
  · intro du dv
    rw [induced a b u v du dv hs, coords]
    let U := b * du + r * dv
    let V := (b * k / d ^ 2) * dv
    change _ / (e * (b / d)) ^ 2 =
      (a ^ 2 * s ^ 2 + b ^ 2) * du ^ 2 +
        2 * (a * b * c ^ 2 / s) * du * dv + (a ^ 2 * c ^ 2 / s ^ 2) * dv ^ 2
    have hcross : d ^ 2 / b ^ 2 * (b * r) = a * b * c ^ 2 / s := by
      dsimp [r]
      field_simp
    have hlast : d ^ 2 / b ^ 2 * (r ^ 2 + (b * k / d ^ 2) ^ 2) = a ^ 2 * c ^ 2 / s ^ 2 := by
      have hh : b ^ 2 * c ^ 2 + s ^ 2 = d ^ 2 := by
        dsimp [c, s, d]
        rw [den_sq]
        linear_combination b ^ 2 * sin_sq_add_cos_sq v - sin v ^ 2 * hab
      dsimp [r, k]
      field_simp
      linear_combination c ^ 2 * hh
    calc
      _ = ((t * U + b * V) ^ 2 + (b * U - t * V) ^ 2) / b ^ 2 := by
        dsimp [U, V]
        field_simp
        ring
      _ = d ^ 2 / b ^ 2 * (U ^ 2 + V ^ 2) := by rw [rotate_sq, ← hd₂]; ring
      _ = (t ^ 2 + b ^ 2) * du ^ 2 +
          2 * (d ^ 2 / b ^ 2 * (b * r)) * du * dv +
          (d ^ 2 / b ^ 2 * (r ^ 2 + (b * k / d ^ 2) ^ 2)) * dv ^ 2 := by
        dsimp [U, V]
        rw [← hd₂]
        field_simp
        ring
      _ = _ := by rw [hcross, hlast]; dsimp [t]; ring

lemma disks (R : ℝ) :
    ∃ (a b : ℝ) (p₀ : ℝ × ℝ), 0 < a ∧ 0 < b ∧ a ^ 2 + b ^ 2 = 1 ∧
      inHyperbolicWedge a b p₀ ∧
      ∀ p : ℝ × ℝ, inHyperbolicDisk p₀ p R → inHyperbolicWedge a b p := by
  let C := cosh R
  let L := C + 1
  let K := (2 * C + 1) * (2 * C)
  let D := sqrt (K ^ 2 + 1)
  have hC : 0 < C := cosh_pos _
  have hC' : 1 ≤ C := one_le_cosh _
  have hL : 0 < L := by dsimp [L]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  have hD₂ : D ^ 2 = K ^ 2 + 1 := sq_sqrt (by positivity)
  have hw (x y : ℝ) (hy : 0 < y) (hx : 0 < x) (hxy : x < K * y) :
      inHyperbolicWedge (K / D) (1 / D) (x, y) := by
    refine ⟨hy, hx, ?_⟩
    change (1 / D) * x < (K / D) * y
    simpa only [div_mul_eq_mul_div, one_mul] using div_lt_div_of_pos_right hxy hD
  refine ⟨K / D, 1 / D, (L, 1), by positivity, by positivity, ?_, ?_, ?_⟩
  · field_simp
    exact hD₂.symm
  · apply hw L 1 zero_lt_one hL
    dsimp [K, L]
    nlinarith [sq_nonneg (C - 1)]
  · rintro ⟨x, y⟩ ⟨hy, h⟩
    change 1 + ((x - L) ^ 2 + (y - 1) ^ 2) / (2 * y * 1) < C at h
    have hh := (div_lt_iff₀ (show 0 < 2 * y * 1 by positivity)).1
      (show ((x - L) ^ 2 + (y - 1) ^ 2) / (2 * y * 1) < C - 1 by linarith)
    have hball : (x - L) ^ 2 + (y - C) ^ 2 < C ^ 2 - 1 := by linarith only [hh]
    have hxsq : |x - L| ^ 2 < C ^ 2 := by
      rw [sq_abs]
      linarith only [hball, sq_nonneg (y - C)]
    have hx := abs_lt.mp ((sq_lt_sq₀ (abs_nonneg _) hC.le).mp hxsq)
    have hxpos : 0 < x := by dsimp [L] at hx; linarith [hx.1]
    have hx' : x < 2 * C + 1 := by dsimp [L] at hx; linarith [hx.2]
    have hy' : 1 < 2 * C * y := by nlinarith only [hh, sq_nonneg (x - L), sq_nonneg y]
    apply hw x y hy hxpos
    calc
      x < 2 * C + 1 := hx'
      _ < (2 * C + 1) * (2 * C * y) := by
        simpa only [mul_one] using mul_lt_mul_of_pos_left hy' (show 0 < 2 * C + 1 by positivity)
      _ = K * y := by dsimp [K]; ring

lemma form_det (a b u v : ℝ) (ha : 0 < a) (hv : 0 < v) (hv' : v < π / 2) :
    let E := vecDot3 (diniDu a b u v) (diniDu a b u v)
    let F := vecDot3 (diniDu a b u v) (diniDv a u v)
    let G := vecDot3 (diniDv a u v) (diniDv a u v)
    E * G - F ^ 2 = a ^ 2 * (a ^ 2 + b ^ 2) * cos v ^ 2 ∧ 0 < E * G - F ^ 2 := by
  dsimp only
  have hs := sin_pos' hv hv'
  have hc := cos_pos' hv hv'
  obtain ⟨E, F, G⟩ := forms a b u v hs
  have h : vecDot3 (diniDu a b u v) (diniDu a b u v) *
      vecDot3 (diniDv a u v) (diniDv a u v) -
      vecDot3 (diniDu a b u v) (diniDv a u v) ^ 2 =
        a ^ 2 * (a ^ 2 + b ^ 2) * cos v ^ 2 := by
    rw [E, F, G]
    field_simp
    linear_combination -b ^ 2 * sin_sq_add_cos_sq v
  exact ⟨h, h.symm ▸ (by positivity)⟩

end OMA.Aux_mo_397310

theorem OMA.solution : type_of% @OMA.S_mo_397310.main := by
  open OMA.Aux_mo_397310 in
  refine ⟨?_, surface_inj, ?_, fun R _ => disks R⟩
  · intro a b u v ha _ hv hv'
    obtain ⟨hu, hvderiv⟩ := derivatives a b u v hv hv'
    obtain ⟨hE, hF, hG⟩ := forms a b u v (sin_pos' hv hv')
    obtain ⟨hdet, hpos⟩ := form_det a b u v ha hv hv'
    exact ⟨hu, hvderiv, hE, hF, hG, hdet, hpos⟩
  · intro a b ha hb hab
    exact ⟨fun u v => wedge_mem a b u v ha hb, wedge_surj a b ha hb,
      fun u v => metric a b u v ha hb hab⟩
