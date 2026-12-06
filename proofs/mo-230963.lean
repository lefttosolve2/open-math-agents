import OMAStatements.S_mo_230963
import Mathlib

open OMA.S_mo_230963

private lemma hasDerivAt_u (lam L α x : ℝ) :
    HasDerivAt (u lam L α)
      (α / (Real.sqrt lam * Real.sinh (Real.sqrt lam * L / 2)) *
        (Real.sqrt lam * Real.sinh (Real.sqrt lam * (x - L / 2)))) x := by
  unfold u
  have h1 : HasDerivAt (fun y : ℝ => Real.sqrt lam * (y - L / 2)) (Real.sqrt lam) x := by
    have hsub : HasDerivAt (fun y : ℝ => y - L / 2) 1 x := (hasDerivAt_id x).sub_const (L / 2)
    simpa using hsub.const_mul (Real.sqrt lam)
  have h2 : HasDerivAt (fun y : ℝ => Real.cosh (Real.sqrt lam * (y - L / 2)))
      (Real.sinh (Real.sqrt lam * (x - L / 2)) * Real.sqrt lam) x :=
    (Real.hasDerivAt_cosh _).comp x h1
  simpa [mul_comm, mul_left_comm, mul_assoc] using
    h2.const_mul (α / (Real.sqrt lam * Real.sinh (Real.sqrt lam * L / 2)))

private lemma deriv_u_eq (lam L α : ℝ) :
    deriv (u lam L α) = fun x =>
      α / (Real.sqrt lam * Real.sinh (Real.sqrt lam * L / 2)) *
        (Real.sqrt lam * Real.sinh (Real.sqrt lam * (x - L / 2))) := by
  ext x
  exact (hasDerivAt_u lam L α x).deriv

private lemma hasDerivAt_deriv_u (lam L α x : ℝ) :
    HasDerivAt (deriv (u lam L α))
      (α / (Real.sqrt lam * Real.sinh (Real.sqrt lam * L / 2)) *
        (Real.sqrt lam * (Real.sqrt lam * Real.cosh (Real.sqrt lam * (x - L / 2))))) x := by
  rw [deriv_u_eq]
  have h1 : HasDerivAt (fun y : ℝ => Real.sqrt lam * (y - L / 2)) (Real.sqrt lam) x := by
    have hsub : HasDerivAt (fun y : ℝ => y - L / 2) 1 x := (hasDerivAt_id x).sub_const (L / 2)
    simpa using hsub.const_mul (Real.sqrt lam)
  have h2 : HasDerivAt (fun y : ℝ => Real.sinh (Real.sqrt lam * (y - L / 2)))
      (Real.cosh (Real.sqrt lam * (x - L / 2)) * Real.sqrt lam) x :=
    (Real.hasDerivAt_sinh _).comp x h1
  have h3 := h2.const_mul (Real.sqrt lam)
  have h4 := h3.const_mul (α / (Real.sqrt lam * Real.sinh (Real.sqrt lam * L / 2)))
  simpa [mul_comm, mul_left_comm, mul_assoc] using h4

private lemma cosh_le_cosh_of_abs_le {y z : ℝ} (hy1 : -z ≤ y) (hy2 : y ≤ z) :
    Real.cosh y ≤ Real.cosh z := by
  rw [Real.cosh_eq, Real.cosh_eq]
  have h1 : 0 ≤ Real.exp z - Real.exp y := sub_nonneg.mpr (Real.exp_le_exp.mpr hy2)
  have h2 : 0 ≤ 1 - Real.exp (-z - y) := by
    have hle : Real.exp (-z - y) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have hmul : 0 ≤ (Real.exp z - Real.exp y) * (1 - Real.exp (-z - y)) := mul_nonneg h1 h2
  have hexp1 : Real.exp z * Real.exp (-z - y) = Real.exp (-y) := by
    rw [← Real.exp_add]
    ring_nf
  have hexp2 : Real.exp y * Real.exp (-z - y) = Real.exp (-z) := by
    rw [← Real.exp_add]
    ring_nf
  linarith

private lemma one_le_cosh_real (t : ℝ) : 1 ≤ Real.cosh t := by
  rw [Real.cosh_eq]
  have h1 := Real.add_one_le_exp t
  have h2 := Real.add_one_le_exp (-t)
  linarith

private lemma sinh_le_two_mul {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 2) :
    Real.sinh t ≤ 2 * t := by
  rw [Real.sinh_eq]
  have hneg : 1 - t ≤ Real.exp (-t) := by
    have := Real.add_one_le_exp (-t)
    linarith
  have hpos1t : 0 < 1 - t := by linarith
  have hexp : Real.exp t ≤ (1 - t)⁻¹ := by
    have hinv : Real.exp t = (Real.exp (-t))⁻¹ := by rw [Real.exp_neg, inv_inv]
    rw [hinv]
    exact (inv_anti₀ hpos1t hneg)
  have hle : (Real.exp t - Real.exp (-t)) / 2 ≤ ((1 - t)⁻¹ - (1 - t)) / 2 := by
    linarith
  have hid : ((1 - t)⁻¹ - (1 - t)) / 2 ≤ 2 * t := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    have hmul : (1 - t) * ((1 - t)⁻¹ - (1 - t)) ≤ (1 - t) * (2 * t * 2) := by
      have h1 : (1 - t) * (1 - t)⁻¹ = 1 := mul_inv_cancel₀ hpos1t.ne'
      rw [mul_sub, h1]
      nlinarith
    exact le_of_mul_le_mul_left hmul hpos1t
  exact le_trans hle hid

theorem OMA.solution : type_of% @OMA.S_mo_230963.main := by
  intro lam L α hlam hL hα
  have hk_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  have hk_sq : Real.sqrt lam * Real.sqrt lam = lam := Real.mul_self_sqrt hlam.le
  have harg_pos : 0 < Real.sqrt lam * L / 2 := by positivity
  have hsh_pos : 0 < Real.sinh (Real.sqrt lam * L / 2) := Real.sinh_pos_iff.mpr harg_pos
  have hden_ne : Real.sqrt lam * Real.sinh (Real.sqrt lam * L / 2) ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    have hd := (hasDerivAt_deriv_u lam L α x).deriv
    rw [hd]
    unfold u
    have hcalc :
        α / (Real.sqrt lam * Real.sinh (Real.sqrt lam * L / 2)) *
            (Real.sqrt lam * (Real.sqrt lam * Real.cosh (Real.sqrt lam * (x - L / 2)))) =
          lam * (α / (Real.sqrt lam * Real.sinh (Real.sqrt lam * L / 2)) *
            Real.cosh (Real.sqrt lam * (x - L / 2))) := by
      calc
        α / (Real.sqrt lam * Real.sinh (Real.sqrt lam * L / 2)) *
            (Real.sqrt lam * (Real.sqrt lam * Real.cosh (Real.sqrt lam * (x - L / 2))))
            = (Real.sqrt lam * Real.sqrt lam) *
                (α / (Real.sqrt lam * Real.sinh (Real.sqrt lam * L / 2)) *
                  Real.cosh (Real.sqrt lam * (x - L / 2))) := by ring
        _ = lam * (α / (Real.sqrt lam * Real.sinh (Real.sqrt lam * L / 2)) *
              Real.cosh (Real.sqrt lam * (x - L / 2))) := by rw [hk_sq]
    linarith
  · rw [deriv_u_eq]
    dsimp only
    have h0 : Real.sqrt lam * (0 - L / 2) = -(Real.sqrt lam * L / 2) := by ring
    rw [h0, Real.sinh_neg]
    field_simp [hden_ne, hk_pos.ne', hsh_pos.ne']
  · rw [deriv_u_eq]
    dsimp only
    have hL' : Real.sqrt lam * (L - L / 2) = Real.sqrt lam * L / 2 := by ring
    rw [hL']
    field_simp [hden_ne, hk_pos.ne', hsh_pos.ne']
  · intro x hx
    unfold u
    have hc : 0 ≤ α / (Real.sqrt lam * Real.sinh (Real.sqrt lam * L / 2)) := by positivity
    refine mul_le_mul_of_nonneg_left ?_ hc
    have h0 : Real.sqrt lam * (0 - L / 2) = -(Real.sqrt lam * L / 2) := by ring
    rw [h0, Real.cosh_neg]
    apply cosh_le_cosh_of_abs_le
    · have : 0 ≤ x := hx.1
      nlinarith
    · have : x ≤ L := hx.2
      nlinarith
  · unfold u
    have h0 : Real.sqrt lam * (0 - L / 2) = -(Real.sqrt lam * L / 2) := by ring
    rw [h0, Real.cosh_neg]
    ring
  · unfold u
    simp only [Real.sqrt_one, one_mul, zero_sub, Real.cosh_neg]
    have hsh : 0 < Real.sinh (1 / 2 : ℝ) := Real.sinh_pos_iff.mpr (by norm_num)
    have hgt : Real.sinh (1 / 2 : ℝ) < Real.cosh (1 / 2 : ℝ) := by
      rw [Real.sinh_eq, Real.cosh_eq]
      have hexp : 0 < Real.exp (-(1 / 2 : ℝ)) := Real.exp_pos _
      linarith
    have hdiv : 1 < Real.cosh (1 / 2 : ℝ) / Real.sinh (1 / 2 : ℝ) := (one_lt_div hsh).mpr hgt
    have heq : 1 / Real.sinh (1 / 2 : ℝ) * Real.cosh (1 / 2 : ℝ) =
        Real.cosh (1 / 2 : ℝ) / Real.sinh (1 / 2 : ℝ) := by ring
    rw [heq]
    exact hdiv
  · intro lam' α' hlam' hα' M
    have hk' : 0 < Real.sqrt lam' := Real.sqrt_pos.mpr hlam'
    let B : ℝ := max M 1 + 1
    have hB : 0 < B := by
      have : 1 ≤ max M 1 := le_max_right M 1
      linarith
    have hMB : M < B := by
      have : M ≤ max M 1 := le_max_left M 1
      linarith
    let t : ℝ := min (1 / 2) (α' / (2 * Real.sqrt lam' * B))
    have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
    have ht_half : t ≤ 1 / 2 := min_le_left _ _
    have ht_bound : t ≤ α' / (2 * Real.sqrt lam' * B) := min_le_right _ _
    refine ⟨2 * t / Real.sqrt lam', by positivity, ?_⟩
    have harg : Real.sqrt lam' * (2 * t / Real.sqrt lam') / 2 = t := by
      field_simp [hk'.ne']
    rw [harg]
    have hsh_pos' : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht_pos
    have hsh_le : Real.sinh t ≤ 2 * t := sinh_le_two_mul ht_pos ht_half
    have hch_ge : 1 ≤ Real.cosh t := one_le_cosh_real t
    have hfrac1 : 1 / (2 * t) ≤ Real.cosh t / Real.sinh t := by
      rw [div_le_div_iff₀ (by positivity) hsh_pos']
      nlinarith
    have hfrac2 : B ≤ α' / Real.sqrt lam' * (1 / (2 * t)) := by
      have hmul : 2 * Real.sqrt lam' * B * t ≤ α' := by
        have := (le_div_iff₀ (by positivity : 0 < 2 * Real.sqrt lam' * B)).mp ht_bound
        linarith
      rw [mul_one_div, div_div, le_div_iff₀ (by positivity : 0 < Real.sqrt lam' * (2 * t))]
      linarith
    have hfrac3 : α' / Real.sqrt lam' * (1 / (2 * t)) ≤
        α' / Real.sqrt lam' * (Real.cosh t / Real.sinh t) :=
      mul_le_mul_of_nonneg_left hfrac1 (by positivity)
    linarith
