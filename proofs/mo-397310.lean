import OMAStatements.S_mo_397310

namespace OMA.S_mo_397310

private lemma sin_pos_iv {v : ℝ} (hv0 : 0 < v) (hv1 : v < Real.pi / 2) : 0 < Real.sin v :=
  Real.sin_pos_of_pos_of_lt_pi hv0 (by linarith [Real.pi_pos])

private lemma cos_pos_iv {v : ℝ} (hv0 : 0 < v) (hv1 : v < Real.pi / 2) : 0 < Real.cos v :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hv1⟩

private lemma sin_lt_one_iv {v : ℝ} (hv0 : 0 < v) (hv1 : v < Real.pi / 2) : Real.sin v < 1 := by
  have hc : 0 < Real.cos v := cos_pos_iv hv0 hv1
  have hsq : Real.sin v ^ 2 + Real.cos v ^ 2 = 1 := Real.sin_sq_add_cos_sq v
  nlinarith

private lemma cos_lt_one_iv {v : ℝ} (hv0 : 0 < v) (hv1 : v < Real.pi / 2) : Real.cos v < 1 := by
  have hs : 0 < Real.sin v := sin_pos_iv hv0 hv1
  have hsq : Real.sin v ^ 2 + Real.cos v ^ 2 = 1 := Real.sin_sq_add_cos_sq v
  nlinarith

private lemma sin_half_pos {v : ℝ} (hv0 : 0 < v) (hv1 : v < Real.pi / 2) :
    0 < Real.sin (v / 2) :=
  Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])

private lemma cos_half_pos {v : ℝ} (hv0 : 0 < v) (hv1 : v < Real.pi / 2) :
    0 < Real.cos (v / 2) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩

private lemma tan_half_pos {v : ℝ} (hv0 : 0 < v) (hv1 : v < Real.pi / 2) :
    0 < Real.tan (v / 2) := by
  rw [Real.tan_eq_sin_div_cos]
  exact div_pos (sin_half_pos hv0 hv1) (cos_half_pos hv0 hv1)

private lemma hasDerivAt_log_tan_half {v : ℝ} (hv0 : 0 < v) (hv1 : v < Real.pi / 2) :
    HasDerivAt (fun v' => Real.log (Real.tan (v' / 2))) (1 / Real.sin v) v := by
  have hc : Real.cos (v / 2) ≠ 0 := ne_of_gt (cos_half_pos hv0 hv1)
  have hs : Real.sin (v / 2) ≠ 0 := ne_of_gt (sin_half_pos hv0 hv1)
  have ht : Real.tan (v / 2) ≠ 0 := ne_of_gt (tan_half_pos hv0 hv1)
  have h1 : HasDerivAt (fun v' : ℝ => v' / 2) (1 / 2) v := by
    simpa using (hasDerivAt_id v).div_const (2 : ℝ)
  have htan_eq : (fun v' : ℝ => Real.tan (v' / 2)) =
      (fun v' : ℝ => Real.sin (v' / 2) / Real.cos (v' / 2)) := by
    funext v'
    exact Real.tan_eq_sin_div_cos (v' / 2)
  have hs' : HasDerivAt (fun v' : ℝ => Real.sin (v' / 2)) (Real.cos (v / 2) * (1 / 2)) v :=
    h1.sin
  have hc' : HasDerivAt (fun v' : ℝ => Real.cos (v' / 2)) (-(Real.sin (v / 2)) * (1 / 2)) v :=
    h1.cos
  have h2_raw : HasDerivAt (fun v' : ℝ => Real.sin (v' / 2) / Real.cos (v' / 2))
      ((Real.cos (v / 2) * (1 / 2) * Real.cos (v / 2) -
        Real.sin (v / 2) * (-(Real.sin (v / 2)) * (1 / 2))) / Real.cos (v / 2) ^ 2) v :=
    hs'.div hc' hc
  have h2 : HasDerivAt (fun v' : ℝ => Real.tan (v' / 2))
      ((1 / Real.cos (v / 2) ^ 2) * (1 / 2)) v := by
    rw [htan_eq]
    refine h2_raw.congr_deriv ?_
    have hsq := Real.sin_sq_add_cos_sq (v / 2)
    field_simp
    linarith
  have h3 : HasDerivAt (fun v' : ℝ => Real.log (Real.tan (v' / 2)))
      (((1 / Real.cos (v / 2) ^ 2) * (1 / 2)) / Real.tan (v / 2)) v :=
    h2.log ht
  have hsin2 : Real.sin v = 2 * Real.sin (v / 2) * Real.cos (v / 2) := by
    have := Real.sin_two_mul (v / 2)
    have hv2 : 2 * (v / 2) = v := by ring
    rwa [hv2] at this
  refine h3.congr_deriv ?_
  rw [hsin2, Real.tan_eq_sin_div_cos]
  field_simp

private lemma dini_first_fundamental_form :
    ∀ (a b u v : ℝ), 0 < a → 0 < b → 0 < v → v < Real.pi / 2 →
      (∀ i : Fin 3, HasDerivAt (fun u' => diniSurface a b u' v i) (diniDu a b u v i) u) ∧
      (∀ i : Fin 3, HasDerivAt (fun v' => diniSurface a b u v' i) (diniDv a u v i) v) ∧
      vecDot3 (diniDu a b u v) (diniDu a b u v) = a ^ 2 * Real.sin v ^ 2 + b ^ 2 ∧
      vecDot3 (diniDu a b u v) (diniDv a u v) = a * b * Real.cos v ^ 2 / Real.sin v ∧
      vecDot3 (diniDv a u v) (diniDv a u v) = a ^ 2 * Real.cos v ^ 2 / Real.sin v ^ 2 ∧
      vecDot3 (diniDu a b u v) (diniDu a b u v) * vecDot3 (diniDv a u v) (diniDv a u v) -
        vecDot3 (diniDu a b u v) (diniDv a u v) ^ 2 =
        a ^ 2 * (a ^ 2 + b ^ 2) * Real.cos v ^ 2 ∧
      0 < vecDot3 (diniDu a b u v) (diniDu a b u v) * vecDot3 (diniDv a u v) (diniDv a u v) -
        vecDot3 (diniDu a b u v) (diniDv a u v) ^ 2 := by
  intro a b u v ha hb hv0 hv1
  have hsv : 0 < Real.sin v := sin_pos_iv hv0 hv1
  have hcv : 0 < Real.cos v := cos_pos_iv hv0 hv1
  have hsv_ne : Real.sin v ≠ 0 := ne_of_gt hsv
  have hE : vecDot3 (diniDu a b u v) (diniDu a b u v) = a ^ 2 * Real.sin v ^ 2 + b ^ 2 := by
    unfold vecDot3 diniDu
    have hsu := Real.sin_sq_add_cos_sq u
    change -(a * Real.sin u * Real.sin v) * -(a * Real.sin u * Real.sin v) +
        a * Real.cos u * Real.sin v * (a * Real.cos u * Real.sin v) + b * b = _
    calc
      -(a * Real.sin u * Real.sin v) * -(a * Real.sin u * Real.sin v) +
          a * Real.cos u * Real.sin v * (a * Real.cos u * Real.sin v) + b * b
        = a ^ 2 * Real.sin v ^ 2 * (Real.sin u ^ 2 + Real.cos u ^ 2) + b ^ 2 := by ring
      _ = a ^ 2 * Real.sin v ^ 2 * 1 + b ^ 2 := by rw [hsu]
      _ = a ^ 2 * Real.sin v ^ 2 + b ^ 2 := by ring
  have hF : vecDot3 (diniDu a b u v) (diniDv a u v) = a * b * Real.cos v ^ 2 / Real.sin v := by
    unfold vecDot3 diniDu diniDv
    change -(a * Real.sin u * Real.sin v) * (a * Real.cos u * Real.cos v) +
        a * Real.cos u * Real.sin v * (a * Real.sin u * Real.cos v) +
        b * (a * (Real.cos v ^ 2 / Real.sin v)) = _
    ring
  have hG : vecDot3 (diniDv a u v) (diniDv a u v) = a ^ 2 * Real.cos v ^ 2 / Real.sin v ^ 2 := by
    unfold vecDot3 diniDv
    have hsu := Real.sin_sq_add_cos_sq u
    have hsqv := Real.sin_sq_add_cos_sq v
    change a * Real.cos u * Real.cos v * (a * Real.cos u * Real.cos v) +
        a * Real.sin u * Real.cos v * (a * Real.sin u * Real.cos v) +
        a * (Real.cos v ^ 2 / Real.sin v) * (a * (Real.cos v ^ 2 / Real.sin v)) = _
    have h1 : a * Real.cos u * Real.cos v * (a * Real.cos u * Real.cos v) +
        a * Real.sin u * Real.cos v * (a * Real.sin u * Real.cos v) =
        a ^ 2 * Real.cos v ^ 2 := by
      calc
        a * Real.cos u * Real.cos v * (a * Real.cos u * Real.cos v) +
            a * Real.sin u * Real.cos v * (a * Real.sin u * Real.cos v)
          = a ^ 2 * Real.cos v ^ 2 * (Real.sin u ^ 2 + Real.cos u ^ 2) := by ring
        _ = a ^ 2 * Real.cos v ^ 2 * 1 := by rw [hsu]
        _ = a ^ 2 * Real.cos v ^ 2 := by ring
    rw [h1]
    field_simp
    exact hsqv
  have hdet : vecDot3 (diniDu a b u v) (diniDu a b u v) * vecDot3 (diniDv a u v) (diniDv a u v) -
      vecDot3 (diniDu a b u v) (diniDv a u v) ^ 2 =
      a ^ 2 * (a ^ 2 + b ^ 2) * Real.cos v ^ 2 := by
    rw [hE, hF, hG]
    have hsqv := Real.sin_sq_add_cos_sq v
    have h1 : 1 - Real.cos v ^ 2 = Real.sin v ^ 2 := by linarith
    field_simp
    calc
      a ^ 2 * Real.sin v ^ 2 + b ^ 2 - b ^ 2 * Real.cos v ^ 2
        = a ^ 2 * Real.sin v ^ 2 + b ^ 2 * (1 - Real.cos v ^ 2) := by ring
      _ = a ^ 2 * Real.sin v ^ 2 + b ^ 2 * Real.sin v ^ 2 := by rw [h1]
      _ = Real.sin v ^ 2 * (a ^ 2 + b ^ 2) := by ring
  refine ⟨?_, ?_, hE, hF, hG, hdet, ?_⟩
  · intro i
    fin_cases i
    · change HasDerivAt (fun u' => a * Real.cos u' * Real.sin v) (-(a * Real.sin u * Real.sin v)) u
      exact (((Real.hasDerivAt_cos u).const_mul a).mul_const (Real.sin v)).congr_deriv (by ring)
    · change HasDerivAt (fun u' => a * Real.sin u' * Real.sin v) (a * Real.cos u * Real.sin v) u
      exact (((Real.hasDerivAt_sin u).const_mul a).mul_const (Real.sin v)).congr_deriv (by ring)
    · change HasDerivAt
        (fun u' => a * (Real.cos v + Real.log (Real.tan (v / 2))) + b * u') b u
      exact ((hasDerivAt_const u (a * (Real.cos v + Real.log (Real.tan (v / 2))))).add
        ((hasDerivAt_id u).const_mul b)).congr_deriv (by ring)
  · intro i
    fin_cases i
    · change HasDerivAt (fun v' => a * Real.cos u * Real.sin v') (a * Real.cos u * Real.cos v) v
      exact (Real.hasDerivAt_sin v).const_mul (a * Real.cos u)
    · change HasDerivAt (fun v' => a * Real.sin u * Real.sin v') (a * Real.sin u * Real.cos v) v
      exact (Real.hasDerivAt_sin v).const_mul (a * Real.sin u)
    · change HasDerivAt
        (fun v' => a * (Real.cos v' + Real.log (Real.tan (v' / 2))) + b * u)
        (a * (Real.cos v ^ 2 / Real.sin v)) v
      refine ((((Real.hasDerivAt_cos v).add (hasDerivAt_log_tan_half hv0 hv1)).const_mul a).add
        (hasDerivAt_const v (b * u))).congr_deriv ?_
      have hsqv := Real.sin_sq_add_cos_sq v
      field_simp
      nlinarith
  · rw [hdet]
    positivity

private lemma dini_injective :
    ∀ (a b u₁ v₁ u₂ v₂ : ℝ), 0 < a → 0 < b →
      0 < v₁ → v₁ < Real.pi / 2 → 0 < v₂ → v₂ < Real.pi / 2 →
      diniSurface a b u₁ v₁ = diniSurface a b u₂ v₂ → u₁ = u₂ ∧ v₁ = v₂ := by
  intro a b u₁ v₁ u₂ v₂ ha hb hv₁0 hv₁1 hv₂0 hv₂1 heq
  have h0 : a * Real.cos u₁ * Real.sin v₁ = a * Real.cos u₂ * Real.sin v₂ := by
    simpa [diniSurface] using congrFun heq 0
  have h1 : a * Real.sin u₁ * Real.sin v₁ = a * Real.sin u₂ * Real.sin v₂ := by
    simpa [diniSurface] using congrFun heq 1
  have h2 : a * (Real.cos v₁ + Real.log (Real.tan (v₁ / 2))) + b * u₁ =
      a * (Real.cos v₂ + Real.log (Real.tan (v₂ / 2))) + b * u₂ := by
    simpa [diniSurface] using congrFun heq 2
  have hsq : a ^ 2 * Real.sin v₁ ^ 2 = a ^ 2 * Real.sin v₂ ^ 2 := by
    have hs1 := Real.sin_sq_add_cos_sq u₁
    have hs2 := Real.sin_sq_add_cos_sq u₂
    calc
      a ^ 2 * Real.sin v₁ ^ 2
        = (a * Real.cos u₁ * Real.sin v₁) ^ 2 + (a * Real.sin u₁ * Real.sin v₁) ^ 2 := by
            nlinarith
      _ = (a * Real.cos u₂ * Real.sin v₂) ^ 2 + (a * Real.sin u₂ * Real.sin v₂) ^ 2 := by
            rw [h0, h1]
      _ = a ^ 2 * Real.sin v₂ ^ 2 := by nlinarith
  have hsq_sin : Real.sin v₁ ^ 2 = Real.sin v₂ ^ 2 :=
    mul_left_cancel₀ (by positivity : a ^ 2 ≠ 0) hsq
  have hsin_eq : Real.sin v₁ = Real.sin v₂ := by
    have hs1 : 0 < Real.sin v₁ := sin_pos_iv hv₁0 hv₁1
    have hs2 : 0 < Real.sin v₂ := sin_pos_iv hv₂0 hv₂1
    nlinarith
  have hv_eq : v₁ = v₂ := by
    have hmem1 : v₁ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [Real.pi_pos], le_of_lt hv₁1⟩
    have hmem2 : v₂ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [Real.pi_pos], le_of_lt hv₂1⟩
    exact Real.strictMonoOn_sin.injOn hmem1 hmem2 hsin_eq
  refine ⟨?_, hv_eq⟩
  rw [hv_eq] at h2
  have hbu : b * u₁ = b * u₂ := by linarith
  exact mul_left_cancel₀ (ne_of_gt hb) hbu

private lemma hasDerivAt_diniRho_v {a b u v : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a ^ 2 + b ^ 2 = 1)
    (hv0 : 0 < v) (hv1 : v < Real.pi / 2) :
    HasDerivAt (fun v' => diniRho a b u v')
      (a * b ^ 2 * Real.cos v ^ 2 / (Real.sin v * (a ^ 2 * Real.sin v ^ 2 + b ^ 2))) v := by
  have hsv : 0 < Real.sin v := sin_pos_iv hv0 hv1
  have hcv : 0 < Real.cos v := cos_pos_iv hv0 hv1
  have ha1 : a < 1 := by nlinarith
  have hcv1 : Real.cos v < 1 := cos_lt_one_iv hv0 hv1
  have hnum_pos : 0 < 1 - a * Real.cos v := by nlinarith
  have hden_pos : 0 < 1 + a * Real.cos v := by nlinarith
  have hfrac_pos : 0 < (1 - a * Real.cos v) / (1 + a * Real.cos v) :=
    div_pos hnum_pos hden_pos
  have hd_num : HasDerivAt (fun v' => 1 - a * Real.cos v') (a * Real.sin v) v :=
    ((hasDerivAt_const v (1 : ℝ)).sub ((Real.hasDerivAt_cos v).const_mul a)).congr_deriv (by ring)
  have hd_den : HasDerivAt (fun v' => 1 + a * Real.cos v') (-(a * Real.sin v)) v :=
    ((hasDerivAt_const v (1 : ℝ)).add ((Real.hasDerivAt_cos v).const_mul a)).congr_deriv (by ring)
  have hd_quo : HasDerivAt (fun v' => (1 - a * Real.cos v') / (1 + a * Real.cos v'))
      ((a * Real.sin v * (1 + a * Real.cos v) - (1 - a * Real.cos v) * -(a * Real.sin v)) /
        (1 + a * Real.cos v) ^ 2) v :=
    hd_num.div hd_den (ne_of_gt hden_pos)
  have hd_log_quo := hd_quo.log (ne_of_gt hfrac_pos)
  have hd_all := ((hasDerivAt_const v (b * u)).add
    ((hasDerivAt_log_tan_half hv0 hv1).const_mul a)).sub (hd_log_quo.const_mul (1 / 2 : ℝ))
  have hD_pos : 0 < a ^ 2 * Real.sin v ^ 2 + b ^ 2 := by positivity
  have hsqv := Real.sin_sq_add_cos_sq v
  have hprod : (1 - a * Real.cos v) * (1 + a * Real.cos v) = a ^ 2 * Real.sin v ^ 2 + b ^ 2 := by
    have h1 : 1 - a ^ 2 * Real.cos v ^ 2 = a ^ 2 * Real.sin v ^ 2 + b ^ 2 := by
      calc
        1 - a ^ 2 * Real.cos v ^ 2 = (a ^ 2 + b ^ 2) - a ^ 2 * Real.cos v ^ 2 := by rw [hab]
        _ = a ^ 2 * (1 - Real.cos v ^ 2) + b ^ 2 := by ring
        _ = a ^ 2 * Real.sin v ^ 2 + b ^ 2 := by
              have h2 : 1 - Real.cos v ^ 2 = Real.sin v ^ 2 := by linarith
              rw [h2]
    linarith
  have hnum_ne : 1 - a * Real.cos v ≠ 0 := ne_of_gt hnum_pos
  have hden_ne : 1 + a * Real.cos v ≠ 0 := ne_of_gt hden_pos
  have hsv_ne : Real.sin v ≠ 0 := ne_of_gt hsv
  have hD_ne : a ^ 2 * Real.sin v ^ 2 + b ^ 2 ≠ 0 := ne_of_gt hD_pos
  refine hd_all.congr_deriv ?_
  have hsimp_log :
      (1 / 2 : ℝ) *
        (((a * Real.sin v * (1 + a * Real.cos v) - (1 - a * Real.cos v) * -(a * Real.sin v)) /
          (1 + a * Real.cos v) ^ 2) /
          ((1 - a * Real.cos v) / (1 + a * Real.cos v))) =
      a * Real.sin v / (a ^ 2 * Real.sin v ^ 2 + b ^ 2) := by
    rw [← hprod]
    field_simp
    ring
  rw [zero_add, hsimp_log]
  field_simp
  calc
    a ^ 2 * Real.sin v ^ 2 + b ^ 2 - Real.sin v ^ 2
      = b ^ 2 - (1 - a ^ 2) * Real.sin v ^ 2 := by ring
    _ = b ^ 2 - b ^ 2 * Real.sin v ^ 2 := by
          have h1 : 1 - a ^ 2 = b ^ 2 := by linarith
          rw [h1]
    _ = b ^ 2 * (1 - Real.sin v ^ 2) := by ring
    _ = b ^ 2 * Real.cos v ^ 2 := by
          have h1 : 1 - Real.sin v ^ 2 = Real.cos v ^ 2 := by linarith
          rw [h1]

private lemma dini_hyperbolic_isometry :
    ∀ (a b : ℝ), 0 < a → 0 < b → a ^ 2 + b ^ 2 = 1 →
      (∀ (u v : ℝ), 0 < v → v < Real.pi / 2 → inHyperbolicWedge a b (diniToH2 a b u v)) ∧
      (∀ p : ℝ × ℝ, inHyperbolicWedge a b p →
        ∃! uv : ℝ × ℝ, (0 < uv.2 ∧ uv.2 < Real.pi / 2) ∧ diniToH2 a b uv.1 uv.2 = p) ∧
      (∀ (u v : ℝ), 0 < v → v < Real.pi / 2 →
        ∃ (xu xv yu yv : ℝ),
          HasDerivAt (fun u' => (diniToH2 a b u' v).1) xu u ∧
          HasDerivAt (fun v' => (diniToH2 a b u v').1) xv v ∧
          HasDerivAt (fun u' => (diniToH2 a b u' v).2) yu u ∧
          HasDerivAt (fun v' => (diniToH2 a b u v').2) yv v ∧
          ∀ (du dv : ℝ),
            ((xu * du + xv * dv) ^ 2 + (yu * du + yv * dv) ^ 2) / (diniToH2 a b u v).2 ^ 2 =
              vecDot3
                (fun i => du * diniDu a b u v i + dv * diniDv a u v i)
                (fun i => du * diniDu a b u v i + dv * diniDv a u v i)) := by
  intro a b ha hb hab
  refine ⟨?_, ?_, ?_⟩
  · intro u v hv0 hv1
    have hsv : 0 < Real.sin v := sin_pos_iv hv0 hv1
    have hsv1 : Real.sin v < 1 := sin_lt_one_iv hv0 hv1
    have hD2 : 0 < a ^ 2 * Real.sin v ^ 2 + b ^ 2 := by positivity
    have hD : 0 < Real.sqrt (a ^ 2 * Real.sin v ^ 2 + b ^ 2) := Real.sqrt_pos.mpr hD2
    have hexp : 0 < Real.exp (diniRho a b u v) := Real.exp_pos _
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [diniToH2]
      positivity
    · dsimp only [diniToH2]
      positivity
    · dsimp only [diniToH2]
      have hfactor : 0 < Real.exp (diniRho a b u v) * (a * b / Real.sqrt (a ^ 2 * Real.sin v ^ 2 + b ^ 2)) := by
        positivity
      have hlt := mul_lt_mul_of_pos_left hsv1 hfactor
      calc
        b * (Real.exp (diniRho a b u v) * (a * Real.sin v / Real.sqrt (a ^ 2 * Real.sin v ^ 2 + b ^ 2)))
          = Real.exp (diniRho a b u v) * (a * b / Real.sqrt (a ^ 2 * Real.sin v ^ 2 + b ^ 2)) *
              Real.sin v := by ring
        _ < Real.exp (diniRho a b u v) * (a * b / Real.sqrt (a ^ 2 * Real.sin v ^ 2 + b ^ 2)) * 1 :=
              hlt
        _ = a * (Real.exp (diniRho a b u v) * (b / Real.sqrt (a ^ 2 * Real.sin v ^ 2 + b ^ 2))) := by
              ring
  · rintro ⟨x, y⟩ ⟨hy, hx, hbx⟩
    set s : ℝ := b * x / (a * y)
    have hs0 : 0 < s := by positivity
    have hs1 : s < 1 := (div_lt_one (by positivity)).mpr hbx
    let v₀ : ℝ := Real.arcsin s
    have hv₀0 : 0 < v₀ := Real.arcsin_pos.mpr hs0
    have hv₀1 : v₀ < Real.pi / 2 := Real.arcsin_lt_pi_div_two.mpr hs1
    have hsin_v₀ : Real.sin v₀ = s := Real.sin_arcsin (by linarith) (le_of_lt hs1)
    let D₀ : ℝ := Real.sqrt (a ^ 2 * Real.sin v₀ ^ 2 + b ^ 2)
    have hD₀ : 0 < D₀ := Real.sqrt_pos.mpr (by positivity)
    let φ₀ : ℝ := a * Real.log (Real.tan (v₀ / 2)) -
      (1 / 2) * Real.log ((1 - a * Real.cos v₀) / (1 + a * Real.cos v₀))
    let u₀ : ℝ := (Real.log (y * D₀ / b) - φ₀) / b
    refine ⟨(u₀, v₀), ⟨⟨hv₀0, hv₀1⟩, ?_⟩, ?_⟩
    · have hrho : diniRho a b u₀ v₀ = Real.log (y * D₀ / b) := by
        unfold diniRho
        have hbu : b * u₀ = Real.log (y * D₀ / b) - φ₀ := by
          dsimp only [u₀]
          field_simp [ne_of_gt hb]
        dsimp only [φ₀] at hbu
        linarith
      have hexp : Real.exp (diniRho a b u₀ v₀) = y * D₀ / b := by
        rw [hrho, Real.exp_log (by positivity)]
      ext
      · dsimp only [diniToH2]
        rw [hexp]
        change (y * D₀ / b) * (a * Real.sin v₀ / D₀) = x
        rw [hsin_v₀]
        dsimp only [s]
        field_simp [ne_of_gt ha, ne_of_gt hb, ne_of_gt hy, ne_of_gt hD₀]
      · dsimp only [diniToH2]
        rw [hexp]
        change (y * D₀ / b) * (b / D₀) = y
        field_simp [ne_of_gt hb, ne_of_gt hD₀]
    · rintro ⟨u, v⟩ ⟨⟨hv0, hv1⟩, heq⟩
      have hxeq : (diniToH2 a b u v).1 = x := congrArg Prod.fst heq
      have hyeq : (diniToH2 a b u v).2 = y := congrArg Prod.snd heq
      have hD : 0 < Real.sqrt (a ^ 2 * Real.sin v ^ 2 + b ^ 2) := Real.sqrt_pos.mpr (by positivity)
      have hexp_pos : 0 < Real.exp (diniRho a b u v) := Real.exp_pos _
      have hsin_eq : Real.sin v = Real.sin v₀ := by
        rw [hsin_v₀]
        dsimp only [s, diniToH2] at hxeq hyeq ⊢
        rw [← hxeq, ← hyeq]
        field_simp [ne_of_gt ha, ne_of_gt hb, ne_of_gt hD, ne_of_gt hexp_pos]
      have hv_eq : v = v₀ := by
        have hmem1 : v ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
          ⟨by linarith [Real.pi_pos], le_of_lt hv1⟩
        have hmem2 : v₀ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
          ⟨by linarith [Real.pi_pos], le_of_lt hv₀1⟩
        exact Real.strictMonoOn_sin.injOn hmem1 hmem2 hsin_eq
      have hu_eq : u = u₀ := by
        rw [hv_eq] at hyeq
        dsimp only [diniToH2] at hyeq
        have hexp_eq : Real.exp (diniRho a b u v₀) = y * D₀ / b := by
          have h1 : Real.exp (diniRho a b u v₀) * (b / D₀) = y := hyeq
          have hb_ne : b ≠ 0 := ne_of_gt hb
          have hD_ne : D₀ ≠ 0 := ne_of_gt hD₀
          field_simp at h1 ⊢
          linarith
        have hrho_eq : diniRho a b u v₀ = Real.log (y * D₀ / b) := by
          rw [← hexp_eq, Real.log_exp]
        unfold diniRho at hrho_eq
        dsimp only [u₀, φ₀]
        have hb_ne : b ≠ 0 := ne_of_gt hb
        field_simp
        linarith
      exact Prod.ext hu_eq hv_eq
  · intro u v hv0 hv1
    have hsv : 0 < Real.sin v := sin_pos_iv hv0 hv1
    have hsv_ne : Real.sin v ≠ 0 := ne_of_gt hsv
    set D2 : ℝ := a ^ 2 * Real.sin v ^ 2 + b ^ 2
    set D : ℝ := Real.sqrt D2
    have hD2_pos : 0 < D2 := by positivity
    have hD_pos : 0 < D := Real.sqrt_pos.mpr hD2_pos
    have hD_sq : D ^ 2 = D2 := Real.sq_sqrt (le_of_lt hD2_pos)
    have hD2_ne : D2 ≠ 0 := ne_of_gt hD2_pos
    have hD_ne : D ≠ 0 := ne_of_gt hD_pos
    set Eρ : ℝ := Real.exp (diniRho a b u v)
    have hEρ_pos : 0 < Eρ := Real.exp_pos _
    have hEρ_ne : Eρ ≠ 0 := ne_of_gt hEρ_pos
    set ρv : ℝ := a * b ^ 2 * Real.cos v ^ 2 / (Real.sin v * D2)
    set Dv : ℝ := a ^ 2 * Real.sin v * Real.cos v / D
    have hd_rho_u : HasDerivAt (fun u' => diniRho a b u' v) b u := by
      unfold diniRho
      exact ((((hasDerivAt_id u).const_mul b).add
        (hasDerivAt_const u (a * Real.log (Real.tan (v / 2))))).sub
        (hasDerivAt_const u ((1 / 2) * Real.log ((1 - a * Real.cos v) / (1 + a * Real.cos v))))).congr_deriv
        (by ring)
    have hd_exp_u : HasDerivAt (fun u' => Real.exp (diniRho a b u' v)) (Eρ * b) u :=
      hd_rho_u.exp
    have hd_rho_v : HasDerivAt (fun v' => diniRho a b u v') ρv v :=
      hasDerivAt_diniRho_v ha hb hab hv0 hv1
    have hd_exp_v : HasDerivAt (fun v' => Real.exp (diniRho a b u v')) (Eρ * ρv) v :=
      hd_rho_v.exp
    have hd_D2_v : HasDerivAt (fun v' => a ^ 2 * Real.sin v' ^ 2 + b ^ 2)
        (2 * a ^ 2 * Real.sin v * Real.cos v) v :=
      ((((Real.hasDerivAt_sin v).pow 2).const_mul (a ^ 2)).add
        (hasDerivAt_const v (b ^ 2))).congr_deriv (by ring)
    have hsqrt_eq : (fun v' : ℝ => Real.sqrt (a ^ 2 * Real.sin v' ^ 2 + b ^ 2)) =
        (fun v' : ℝ => Real.exp ((1 / 2 : ℝ) * Real.log (a ^ 2 * Real.sin v' ^ 2 + b ^ 2))) := by
      funext v'
      have hpos : 0 < a ^ 2 * Real.sin v' ^ 2 + b ^ 2 := by positivity
      have hexp_pos : 0 < Real.exp ((1 / 2 : ℝ) * Real.log (a ^ 2 * Real.sin v' ^ 2 + b ^ 2)) :=
        Real.exp_pos _
      have hsq_exp : Real.exp ((1 / 2 : ℝ) * Real.log (a ^ 2 * Real.sin v' ^ 2 + b ^ 2)) ^ 2 =
          a ^ 2 * Real.sin v' ^ 2 + b ^ 2 := by
        rw [sq, ← Real.exp_add]
        have hadd : (1 / 2 : ℝ) * Real.log (a ^ 2 * Real.sin v' ^ 2 + b ^ 2) +
            (1 / 2 : ℝ) * Real.log (a ^ 2 * Real.sin v' ^ 2 + b ^ 2) =
            Real.log (a ^ 2 * Real.sin v' ^ 2 + b ^ 2) := by ring
        rw [hadd, Real.exp_log hpos]
      conv_lhs => rw [← hsq_exp]
      exact Real.sqrt_sq (le_of_lt hexp_pos)
    have hd_D_v : HasDerivAt (fun v' => Real.sqrt (a ^ 2 * Real.sin v' ^ 2 + b ^ 2)) Dv v := by
      rw [hsqrt_eq]
      have h := (((hd_D2_v.log hD2_ne).const_mul (1 / 2 : ℝ)).exp)
      refine h.congr_deriv ?_
      have hval : Real.exp ((1 / 2 : ℝ) * Real.log (a ^ 2 * Real.sin v ^ 2 + b ^ 2)) = D := by
        have := congrFun hsqrt_eq v
        exact this.symm
      rw [hval]
      dsimp only [Dv]
      change D * (1 / 2 * (2 * a ^ 2 * Real.sin v * Real.cos v / D2)) =
        a ^ 2 * Real.sin v * Real.cos v / D
      rw [← hD_sq]
      field_simp
    have hd_asin_v : HasDerivAt (fun v' => a * Real.sin v') (a * Real.cos v) v :=
      (Real.hasDerivAt_sin v).const_mul a
    have hd_frac1_v : HasDerivAt
        (fun v' => a * Real.sin v' / Real.sqrt (a ^ 2 * Real.sin v' ^ 2 + b ^ 2))
        ((a * Real.cos v * D - a * Real.sin v * Dv) / D ^ 2) v :=
      hd_asin_v.div hd_D_v hD_ne
    have hd_frac2_v : HasDerivAt
        (fun v' => b / Real.sqrt (a ^ 2 * Real.sin v' ^ 2 + b ^ 2))
        ((0 * D - b * Dv) / D ^ 2) v :=
      (hasDerivAt_const v b).div hd_D_v hD_ne
    set xu : ℝ := Eρ * b * (a * Real.sin v / D)
    set yu : ℝ := Eρ * b * (b / D)
    set xv : ℝ := (Eρ * ρv) * (a * Real.sin v / D) +
      Eρ * ((a * Real.cos v * D - a * Real.sin v * Dv) / D ^ 2)
    set yv : ℝ := (Eρ * ρv) * (b / D) + Eρ * ((0 * D - b * Dv) / D ^ 2)
    refine ⟨xu, xv, yu, yv, ?_, ?_, ?_, ?_, ?_⟩
    · exact hd_exp_u.mul_const (a * Real.sin v / D)
    · exact hd_exp_v.mul hd_frac1_v
    · exact hd_exp_u.mul_const (b / D)
    · exact hd_exp_v.mul hd_frac2_v
    · intro du dv
      set yval : ℝ := (diniToH2 a b u v).2
      have hyval : yval = Eρ * (b / D) := rfl
      have hyval_ne : yval ≠ 0 := by
        rw [hyval]
        positivity
      have hxu_div : xu / yval = a * Real.sin v := by
        rw [hyval]
        dsimp only [xu]
        field_simp [ne_of_gt hb]
      have hyu_div : yu / yval = b := by
        rw [hyval]
        dsimp only [yu]
        field_simp [ne_of_gt hb]
      have hxv_div : xv / yval =
          (a * Real.sin v / b) * (ρv - Dv / D) + a * Real.cos v / b := by
        rw [hyval]
        dsimp only [xv]
        field_simp [ne_of_gt hb]
        ring
      have hyv_div : yv / yval = ρv - Dv / D := by
        rw [hyval]
        dsimp only [yv]
        field_simp [ne_of_gt hb]
        ring
      have hDv_div : Dv / D = a ^ 2 * Real.sin v * Real.cos v / D2 := by
        dsimp only [Dv]
        rw [div_div, ← sq, hD_sq]
      have hE_eq : (xu / yval) ^ 2 + (yu / yval) ^ 2 = a ^ 2 * Real.sin v ^ 2 + b ^ 2 := by
        rw [hxu_div, hyu_div]
        ring
      have hF_eq : (xu / yval) * (xv / yval) + (yu / yval) * (yv / yval) =
          a * b * Real.cos v ^ 2 / Real.sin v := by
        rw [hxu_div, hyu_div, hxv_div, hyv_div, hDv_div]
        have hD2_def : a ^ 2 * Real.sin v ^ 2 + b ^ 2 = D2 := rfl
        have hlin : a * Real.sin v * (a * Real.sin v / b *
              (ρv - a ^ 2 * Real.sin v * Real.cos v / D2) + a * Real.cos v / b) +
            b * (ρv - a ^ 2 * Real.sin v * Real.cos v / D2) =
            (D2 / b) * ρv := by
          have hb_ne : b ≠ 0 := ne_of_gt hb
          field_simp
          calc
            a ^ 2 * Real.sin v *
                (Real.sin v * (ρv * D2 - a ^ 2 * Real.sin v * Real.cos v) + Real.cos v * D2) +
                b ^ 2 * (ρv * D2 - a ^ 2 * Real.sin v * Real.cos v)
              = (a ^ 2 * Real.sin v ^ 2 + b ^ 2) * (ρv * D2 - a ^ 2 * Real.sin v * Real.cos v) +
                  a ^ 2 * Real.sin v * Real.cos v * D2 := by ring
            _ = D2 * (ρv * D2 - a ^ 2 * Real.sin v * Real.cos v) +
                  a ^ 2 * Real.sin v * Real.cos v * D2 := by rw [hD2_def]
            _ = ρv * D2 ^ 2 := by ring
        rw [hlin]
        dsimp only [ρv]
        have hb_ne : b ≠ 0 := ne_of_gt hb
        field_simp
      have hG_eq : (xv / yval) ^ 2 + (yv / yval) ^ 2 =
          a ^ 2 * Real.cos v ^ 2 / Real.sin v ^ 2 := by
        rw [hxv_div, hyv_div, hDv_div]
        have hD2_def : a ^ 2 * Real.sin v ^ 2 + b ^ 2 = D2 := rfl
        have hsqv := Real.sin_sq_add_cos_sq v
        have hb_ne : b ≠ 0 := ne_of_gt hb
        have hstep1 :
            (a * Real.sin v / b * (ρv - a ^ 2 * Real.sin v * Real.cos v / D2) +
              a * Real.cos v / b) ^ 2 +
            (ρv - a ^ 2 * Real.sin v * Real.cos v / D2) ^ 2 =
            (D2 / b ^ 2) * (ρv ^ 2 - (a ^ 2 * Real.sin v * Real.cos v / D2) ^ 2) +
              a ^ 2 * Real.cos v ^ 2 / b ^ 2 := by
          field_simp
          calc
            a ^ 2 * (Real.sin v * (ρv * D2 - a ^ 2 * Real.sin v * Real.cos v) +
                Real.cos v * D2) ^ 2 +
              b ^ 2 * (ρv * D2 - a ^ 2 * Real.sin v * Real.cos v) ^ 2
              = (a ^ 2 * Real.sin v ^ 2 + b ^ 2) *
                  (ρv * D2 - a ^ 2 * Real.sin v * Real.cos v) ^ 2 +
                2 * a ^ 2 * Real.sin v * Real.cos v * D2 *
                  (ρv * D2 - a ^ 2 * Real.sin v * Real.cos v) +
                a ^ 2 * Real.cos v ^ 2 * D2 ^ 2 := by ring
            _ = D2 * (ρv * D2 - a ^ 2 * Real.sin v * Real.cos v) ^ 2 +
                2 * a ^ 2 * Real.sin v * Real.cos v * D2 *
                  (ρv * D2 - a ^ 2 * Real.sin v * Real.cos v) +
                a ^ 2 * Real.cos v ^ 2 * D2 ^ 2 := by rw [hD2_def]
            _ = D2 * (ρv ^ 2 * D2 ^ 2 - a ^ 4 * Real.sin v ^ 2 * Real.cos v ^ 2 +
                a ^ 2 * Real.cos v ^ 2 * D2) := by ring
        rw [hstep1]
        dsimp only [ρv]
        field_simp
        have hkey : b ^ 2 * Real.cos v ^ 2 + Real.sin v ^ 2 = D2 := by
          calc
            b ^ 2 * Real.cos v ^ 2 + Real.sin v ^ 2
              = b ^ 2 * (1 - Real.sin v ^ 2) + Real.sin v ^ 2 := by
                  have h1 : Real.cos v ^ 2 = 1 - Real.sin v ^ 2 := by linarith
                  rw [h1]
            _ = (1 - b ^ 2) * Real.sin v ^ 2 + b ^ 2 := by ring
            _ = a ^ 2 * Real.sin v ^ 2 + b ^ 2 := by
                  have h1 : 1 - b ^ 2 = a ^ 2 := by linarith
                  rw [h1]
            _ = D2 := hD2_def
        calc
          Real.cos v ^ 2 *
              (b ^ 4 * Real.cos v ^ 2 - a ^ 2 * Real.sin v ^ 4 + D2 * Real.sin v ^ 2)
            = Real.cos v ^ 2 *
                (b ^ 4 * Real.cos v ^ 2 - a ^ 2 * Real.sin v ^ 4 +
                  (a ^ 2 * Real.sin v ^ 2 + b ^ 2) * Real.sin v ^ 2) := by rw [← hD2_def]
          _ = Real.cos v ^ 2 * (b ^ 2 * (b ^ 2 * Real.cos v ^ 2 + Real.sin v ^ 2)) := by ring
          _ = Real.cos v ^ 2 * (b ^ 2 * D2) := by rw [hkey]
          _ = D2 * b ^ 2 * Real.cos v ^ 2 := by ring
      have hff := dini_first_fundamental_form a b u v ha hb hv0 hv1
      have hE_dini := hff.2.2.1
      have hF_dini := hff.2.2.2.1
      have hG_dini := hff.2.2.2.2.1
      have hlhs : ((xu * du + xv * dv) ^ 2 + (yu * du + yv * dv) ^ 2) / yval ^ 2 =
          du ^ 2 * ((xu / yval) ^ 2 + (yu / yval) ^ 2) +
          2 * du * dv * ((xu / yval) * (xv / yval) + (yu / yval) * (yv / yval)) +
          dv ^ 2 * ((xv / yval) ^ 2 + (yv / yval) ^ 2) := by
        field_simp
        ring
      have hrhs : vecDot3
          (fun i => du * diniDu a b u v i + dv * diniDv a u v i)
          (fun i => du * diniDu a b u v i + dv * diniDv a u v i) =
          du ^ 2 * vecDot3 (diniDu a b u v) (diniDu a b u v) +
          2 * du * dv * vecDot3 (diniDu a b u v) (diniDv a u v) +
          dv ^ 2 * vecDot3 (diniDv a u v) (diniDv a u v) := by
        unfold vecDot3
        ring
      rw [hlhs, hrhs, hE_eq, hF_eq, hG_eq, hE_dini, hF_dini, hG_dini]

private lemma arbitrarily_large_hyperbolic_disk :
    ∀ (R : ℝ), 0 < R →
      ∃ (a b : ℝ) (p₀ : ℝ × ℝ),
        0 < a ∧ 0 < b ∧ a ^ 2 + b ^ 2 = 1 ∧
        inHyperbolicWedge a b p₀ ∧
        ∀ p : ℝ × ℝ, inHyperbolicDisk p₀ p R → inHyperbolicWedge a b p := by
  intro R hR
  have hsinh_pos : 0 < Real.sinh R := by
    rw [Real.sinh_eq]
    have hlt : Real.exp (-R) < Real.exp R := Real.exp_lt_exp.mpr (by linarith)
    linarith
  have hexp_gt_one : 1 < Real.exp R := Real.one_lt_exp_iff.mpr hR
  have hexp_pos : 0 < Real.exp R := Real.exp_pos R
  set x₀ : ℝ := Real.sinh R + 1
  set M : ℝ := (2 * Real.sinh R + 1) * Real.exp R + 1
  have hM_pos : 0 < M := by positivity
  set S : ℝ := Real.sqrt (M ^ 2 + 1)
  have hS_pos : 0 < S := Real.sqrt_pos.mpr (by positivity)
  have hS_sq : S ^ 2 = M ^ 2 + 1 := Real.sq_sqrt (by positivity)
  set a : ℝ := M / S
  set b : ℝ := 1 / S
  have ha : 0 < a := div_pos hM_pos hS_pos
  have hb : 0 < b := div_pos one_pos hS_pos
  have hab : a ^ 2 + b ^ 2 = 1 := by
    dsimp only [a, b]
    have hS_ne : S ≠ 0 := ne_of_gt hS_pos
    field_simp
    linarith [hS_sq]
  have ha_eq : a = M * b := by
    dsimp only [a, b]
    ring
  refine ⟨a, b, (x₀, 1), ha, hb, hab, ?_, ?_⟩
  · refine ⟨one_pos, by linarith, ?_⟩
    rw [ha_eq]
    have hx₀_lt_M : x₀ < M := by
      dsimp only [x₀, M]
      nlinarith
    have hlt := mul_lt_mul_of_pos_left hx₀_lt_M hb
    linarith
  · rintro ⟨x, y⟩ ⟨hy, hdisk⟩
    have hcosh_sub : Real.cosh R - Real.sinh R = Real.exp (-R) := by
      rw [Real.cosh_eq, Real.sinh_eq]
      ring
    have hcosh_sq : Real.cosh R ^ 2 - Real.sinh R ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq R
    have hcirc : (x - x₀) ^ 2 + (y - Real.cosh R) ^ 2 < Real.sinh R ^ 2 := by
      have h2y : 0 < 2 * y * 1 := by linarith
      have h1 : ((x - x₀) ^ 2 + (y - 1) ^ 2) < (Real.cosh R - 1) * (2 * y * 1) :=
        (div_lt_iff₀ h2y).mp (by linarith)
      nlinarith [hcosh_sq]
    have hx_sq : (x - x₀) ^ 2 < Real.sinh R ^ 2 := by nlinarith [sq_nonneg (y - Real.cosh R)]
    have hy_sq : (y - Real.cosh R) ^ 2 < Real.sinh R ^ 2 := by nlinarith [sq_nonneg (x - x₀)]
    have hx_low : x₀ - Real.sinh R < x := by nlinarith
    have hx_high : x < x₀ + Real.sinh R := by nlinarith
    have hy_low : Real.exp (-R) < y := by nlinarith [hcosh_sub]
    refine ⟨hy, by linarith, ?_⟩
    rw [ha_eq]
    have hprod : Real.exp R * Real.exp (-R) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hexp_neg : 0 < Real.exp (-R) := Real.exp_pos (-R)
    have h1 : x < 2 * Real.sinh R + 1 := by
      dsimp only [x₀] at hx_high
      linarith
    have h2 : 2 * Real.sinh R + 1 < M * Real.exp (-R) := by
      calc
        2 * Real.sinh R + 1 = (2 * Real.sinh R + 1) * (Real.exp R * Real.exp (-R)) := by
          rw [hprod, mul_one]
        _ < ((2 * Real.sinh R + 1) * Real.exp R + 1) * Real.exp (-R) := by
          have : 0 < 1 * Real.exp (-R) := by positivity
          linarith
        _ = M * Real.exp (-R) := rfl
    have h3 : M * Real.exp (-R) < M * y := mul_lt_mul_of_pos_left hy_low hM_pos
    have hxy : x < M * y := lt_trans (lt_trans h1 h2) h3
    have hbx : b * x < b * (M * y) := mul_lt_mul_of_pos_left hxy hb
    linarith

end OMA.S_mo_397310

theorem OMA.solution : type_of% @OMA.S_mo_397310.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact OMA.S_mo_397310.dini_first_fundamental_form
  · exact OMA.S_mo_397310.dini_injective
  · exact OMA.S_mo_397310.dini_hyperbolic_isometry
  · exact OMA.S_mo_397310.arbitrarily_large_hyperbolic_disk
