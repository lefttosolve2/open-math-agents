import OMAStatements.S_mo_334320

/-!
# Proof of Hypergeometric Representation of Eisenstein Series (MO 334320)

Complete formal proof of the main theorem:
1. Derivation of Fricke's Gauss hypergeometric ODE for `E_4^{1/4}` in
   `x = 1 - E_6^2 / E_4^3` directly from Ramanujan's differential system.
2. Derivation of Fricke's Gauss hypergeometric ODE for `E_6^{1/6}` in
   `z = 1 - E_4^3 / E_6^2 = x / (x - 1)` directly from Ramanujan's system.
3. Exact Pfaff ODE transformation sending solutions of the `(a, b; c)`
   hypergeometric ODE at `z / (z - 1)` to solutions of the `(a, c - b; c)`
   hypergeometric ODE at `z` for all `z < 1`.
4. Uniqueness of the normalized formal hypergeometric coefficient sequence
   `hypCoeff a b c n` and evaluation of its leading terms.
-/

namespace OMA.P_mo_334320

open OMA.S_mo_334320

private theorem hasDerivAt_fun_pow {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) (n : Nat) :
    HasDerivAt (fun s => f s ^ n) ((n : ℝ) * f x ^ (n - 1) * f') x :=
  hf.pow n

-- ============================================================================
-- Section 1: Part 1 — Ramanujan Differential System → E_4^{1/4} ODE
-- ============================================================================

private theorem part1_ramanujan_e4 (E2 E4 E6 y y' : ℝ → ℝ) (t : ℝ)
    (hE2 : ∀ τ, HasDerivAt E2 ((E2 τ ^ 2 - E4 τ) / 12) τ)
    (hE4 : ∀ τ, HasDerivAt E4 ((E2 τ * E4 τ - E6 τ) / 3) τ)
    (hE6 : ∀ τ, HasDerivAt E6 ((E2 τ * E6 τ - E4 τ ^ 2) / 2) τ)
    (hy : ∀ τ, HasDerivAt y (y' τ) τ)
    (hy4 : ∀ τ, y τ ^ 4 = E4 τ)
    (hE4t : E4 t ≠ 0) (hE6t : E6 t ≠ 0) (hΔt : E4 t ^ 3 - E6 t ^ 2 ≠ 0) :
    let x : ℝ → ℝ := fun τ => 1 - E6 τ ^ 2 / E4 τ ^ 3
    let y1 : ℝ → ℝ := fun τ => y' τ / ((E6 τ / E4 τ) * x τ)
    HasDerivAt x ((E6 t / E4 t) * x t) t ∧
    ∃ y1' : ℝ, HasDerivAt y1 y1' t ∧
      hypODE (1 / 12) (5 / 12) 1 (x t) (y t) (y1 t) (y1' / ((E6 t / E4 t) * x t)) = 0 := by
  intro x y1
  have hE4_3 : E4 t ^ 3 ≠ 0 := pow_ne_zero 3 hE4t
  have hxt : x t ≠ 0 := by
    simp only [x]
    intro h0
    have heq : E6 t ^ 2 / E4 t ^ 3 = 1 := by linarith
    have hmul : E6 t ^ 2 = E4 t ^ 3 := by
      have := (div_eq_one_iff_eq hE4_3).mp heq
      exact this
    exact hΔt (by linarith)
  have hx_deriv : ∀ τ, E4 τ ≠ 0 → HasDerivAt x ((E6 τ / E4 τ) * x τ) τ := by
    intro τ h4
    have h43 : E4 τ ^ 3 ≠ 0 := pow_ne_zero 3 h4
    have hd62 : HasDerivAt (fun s => E6 s ^ 2)
        (2 * E6 τ * ((E2 τ * E6 τ - E4 τ ^ 2) / 2)) τ := by
      exact (hasDerivAt_fun_pow (hE6 τ) 2).congr_deriv (by ring)
    have hd43 : HasDerivAt (fun s => E4 s ^ 3)
        (3 * E4 τ ^ 2 * ((E2 τ * E4 τ - E6 τ) / 3)) τ := by
      exact (hasDerivAt_fun_pow (hE4 τ) 3).congr_deriv (by ring)
    have hq := (hd62.div hd43 h43).const_sub 1
    exact hq.congr_deriv (by simp only [x]; field_simp [h4, h43]; ring)
  have hy'_eq : ∀ τ, E4 τ ≠ 0 → y' τ = ((E2 τ * E4 τ - E6 τ) / (12 * E4 τ)) * y τ := by
    intro τ h4
    have hd1 : HasDerivAt (fun s => y s ^ 4) (4 * y τ ^ 3 * y' τ) τ := by
      exact (hasDerivAt_fun_pow (hy τ) 4).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun s => y s ^ 4) ((E2 τ * E4 τ - E6 τ) / 3) τ := by
      have heq : (fun s => y s ^ 4) = E4 := funext hy4
      rw [heq]; exact hE4 τ
    have huniq := hd1.unique hd2
    have hy4τ := hy4 τ
    have hmul : 4 * E4 τ * y' τ = ((E2 τ * E4 τ - E6 τ) / 3) * y τ := by
      calc 4 * E4 τ * y' τ = 4 * y τ ^ 4 * y' τ := by rw [hy4τ]
        _ = (4 * y τ ^ 3 * y' τ) * y τ := by ring
        _ = ((E2 τ * E4 τ - E6 τ) / 3) * y τ := by rw [huniq]
    field_simp [h4]
    linarith
  let num : ℝ → ℝ := fun τ => (E2 τ * E4 τ - E6 τ) * y τ
  let den : ℝ → ℝ := fun τ => 12 * E6 τ * x τ
  let g : ℝ → ℝ := fun τ => num τ / den τ
  have hden_t : den t ≠ 0 := by
    simp only [den]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hE6t) hxt
  have hcontE4 : Continuous E4 := continuous_iff_continuousAt.mpr fun τ => (hE4 τ).continuousAt
  have hcontE6 : Continuous E6 := continuous_iff_continuousAt.mpr fun τ => (hE6 τ).continuousAt
  have hcontx : ContinuousAt x t := (hx_deriv t hE4t).continuousAt
  have hev_E4 : ∀ᶠ τ in nhds t, E4 τ ≠ 0 := hcontE4.continuousAt.eventually_ne hE4t
  have hev_E6 : ∀ᶠ τ in nhds t, E6 τ ≠ 0 := hcontE6.continuousAt.eventually_ne hE6t
  have hev_x : ∀ᶠ τ in nhds t, x τ ≠ 0 := hcontx.eventually_ne hxt
  have hev_eq : y1 =ᶠ[nhds t] g := by
    filter_upwards [hev_E4, hev_E6, hev_x] with τ h4 h6 hxτ
    simp only [y1, g, num, den, hy'_eq τ h4]
    field_simp [h4, h6, hxτ]
  have hd_num : HasDerivAt num
      ((((E2 t ^ 2 - E4 t) / 12) * E4 t + E2 t * ((E2 t * E4 t - E6 t) / 3) -
          (E2 t * E6 t - E4 t ^ 2) / 2) * y t +
        (E2 t * E4 t - E6 t) * y' t) t := by
    have h1 := (((hE2 t).mul (hE4 t)).sub (hE6 t)).mul (hy t)
    exact h1.congr_deriv (by simp only [Pi.sub_apply, Pi.mul_apply])
  have hd_den : HasDerivAt den
      (12 * ((E2 t * E6 t - E4 t ^ 2) / 2) * x t + 12 * E6 t * ((E6 t / E4 t) * x t)) t := by
    have h1 := ((hE6 t).const_mul 12).mul (hx_deriv t hE4t)
    exact h1.congr_deriv (by ring)
  have hd_g := hd_num.div hd_den hden_t
  have hd_y1 : HasDerivAt y1 _ t := hd_g.congr_of_eventuallyEq hev_eq
  refine ⟨hx_deriv t hE4t, _, hd_y1, ?_⟩
  have hy1t : y1 t = (E2 t * E4 t - E6 t) * y t / (12 * E6 t * x t) := hev_eq.self_of_nhds
  have hy't := hy'_eq t hE4t
  simp only [hypODE, hy1t, hy't, num, den, x]
  field_simp [hE4t, hE6t, hE4_3, hΔt]
  ring

-- ============================================================================
-- Section 2: Part 2 — Ramanujan Differential System → E_6^{1/6} ODE
-- ============================================================================

private theorem part2_ramanujan_e6 (E2 E4 E6 w w' : ℝ → ℝ) (t : ℝ)
    (hE2 : ∀ τ, HasDerivAt E2 ((E2 τ ^ 2 - E4 τ) / 12) τ)
    (hE4 : ∀ τ, HasDerivAt E4 ((E2 τ * E4 τ - E6 τ) / 3) τ)
    (hE6 : ∀ τ, HasDerivAt E6 ((E2 τ * E6 τ - E4 τ ^ 2) / 2) τ)
    (hw : ∀ τ, HasDerivAt w (w' τ) τ)
    (hw6 : ∀ τ, w τ ^ 6 = E6 τ)
    (hE4t : E4 t ≠ 0) (hE6t : E6 t ≠ 0) (hΔt : E4 t ^ 3 - E6 t ^ 2 ≠ 0) :
    let x : ℝ → ℝ := fun τ => 1 - E6 τ ^ 2 / E4 τ ^ 3
    let z : ℝ → ℝ := fun τ => 1 - E4 τ ^ 3 / E6 τ ^ 2
    let w1 : ℝ → ℝ := fun τ => w' τ / ((E4 τ ^ 2 / E6 τ) * z τ)
    z t = x t / (x t - 1) ∧
    HasDerivAt z ((E4 t ^ 2 / E6 t) * z t) t ∧
    ∃ w1' : ℝ, HasDerivAt w1 w1' t ∧
      hypODE (1 / 12) (7 / 12) 1 (z t) (w t) (w1 t) (w1' / ((E4 t ^ 2 / E6 t) * z t)) = 0 := by
  intro x z w1
  have hE4_3 : E4 t ^ 3 ≠ 0 := pow_ne_zero 3 hE4t
  have hE6_2 : E6 t ^ 2 ≠ 0 := pow_ne_zero 2 hE6t
  have hzt : z t ≠ 0 := by
    simp only [z]
    intro h0
    have heq : E4 t ^ 3 / E6 t ^ 2 = 1 := by linarith
    have hmul : E4 t ^ 3 = E6 t ^ 2 := (div_eq_one_iff_eq hE6_2).mp heq
    exact hΔt (by linarith)
  have hzx : z t = x t / (x t - 1) := by
    simp only [z, x]
    field_simp [hE4_3, hE6_2]
    ring
  have hz_deriv : ∀ τ, E6 τ ≠ 0 → HasDerivAt z ((E4 τ ^ 2 / E6 τ) * z τ) τ := by
    intro τ h6
    have h62 : E6 τ ^ 2 ≠ 0 := pow_ne_zero 2 h6
    have hd43 : HasDerivAt (fun s => E4 s ^ 3)
        (3 * E4 τ ^ 2 * ((E2 τ * E4 τ - E6 τ) / 3)) τ := by
      exact (hasDerivAt_fun_pow (hE4 τ) 3).congr_deriv (by ring)
    have hd62 : HasDerivAt (fun s => E6 s ^ 2)
        (2 * E6 τ * ((E2 τ * E6 τ - E4 τ ^ 2) / 2)) τ := by
      exact (hasDerivAt_fun_pow (hE6 τ) 2).congr_deriv (by ring)
    have hq := (hd43.div hd62 h62).const_sub 1
    exact hq.congr_deriv (by simp only [z]; field_simp [h6, h62]; ring)
  have hw'_eq : ∀ τ, E6 τ ≠ 0 → w' τ = ((E2 τ * E6 τ - E4 τ ^ 2) / (12 * E6 τ)) * w τ := by
    intro τ h6
    have hd1 : HasDerivAt (fun s => w s ^ 6) (6 * w τ ^ 5 * w' τ) τ := by
      exact (hasDerivAt_fun_pow (hw τ) 6).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun s => w s ^ 6) ((E2 τ * E6 τ - E4 τ ^ 2) / 2) τ := by
      have heq : (fun s => w s ^ 6) = E6 := funext hw6
      rw [heq]; exact hE6 τ
    have huniq := hd1.unique hd2
    have hw6τ := hw6 τ
    have hmul : 6 * E6 τ * w' τ = ((E2 τ * E6 τ - E4 τ ^ 2) / 2) * w τ := by
      calc 6 * E6 τ * w' τ = 6 * w τ ^ 6 * w' τ := by rw [hw6τ]
        _ = (6 * w τ ^ 5 * w' τ) * w τ := by ring
        _ = ((E2 τ * E6 τ - E4 τ ^ 2) / 2) * w τ := by rw [huniq]
    field_simp [h6]
    linarith
  let num : ℝ → ℝ := fun τ => (E2 τ * E6 τ - E4 τ ^ 2) * w τ
  let den : ℝ → ℝ := fun τ => 12 * E4 τ ^ 2 * z τ
  let g : ℝ → ℝ := fun τ => num τ / den τ
  have hden_t : den t ≠ 0 := by
    simp only [den]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hE4t)) hzt
  have hcontE4 : Continuous E4 := continuous_iff_continuousAt.mpr fun τ => (hE4 τ).continuousAt
  have hcontE6 : Continuous E6 := continuous_iff_continuousAt.mpr fun τ => (hE6 τ).continuousAt
  have hcontz : ContinuousAt z t := (hz_deriv t hE6t).continuousAt
  have hev_E4 : ∀ᶠ τ in nhds t, E4 τ ≠ 0 := hcontE4.continuousAt.eventually_ne hE4t
  have hev_E6 : ∀ᶠ τ in nhds t, E6 τ ≠ 0 := hcontE6.continuousAt.eventually_ne hE6t
  have hev_z : ∀ᶠ τ in nhds t, z τ ≠ 0 := hcontz.eventually_ne hzt
  have hev_eq : w1 =ᶠ[nhds t] g := by
    filter_upwards [hev_E4, hev_E6, hev_z] with τ h4 h6 hzτ
    simp only [w1, g, num, den, hw'_eq τ h6]
    field_simp [h4, h6, hzτ]
  have hd_num : HasDerivAt num
      ((((E2 t ^ 2 - E4 t) / 12) * E6 t + E2 t * ((E2 t * E6 t - E4 t ^ 2) / 2) -
          2 * E4 t * ((E2 t * E4 t - E6 t) / 3)) * w t +
        (E2 t * E6 t - E4 t ^ 2) * w' t) t := by
    have hd42 : HasDerivAt (fun s => E4 s ^ 2)
        (2 * E4 t * ((E2 t * E4 t - E6 t) / 3)) t := by
      exact (hasDerivAt_fun_pow (hE4 t) 2).congr_deriv (by ring)
    have h1 := (((hE2 t).mul (hE6 t)).sub hd42).mul (hw t)
    exact h1.congr_deriv (by simp only [Pi.sub_apply, Pi.mul_apply])
  have hd_den : HasDerivAt den
      (12 * (2 * E4 t * ((E2 t * E4 t - E6 t) / 3)) * z t +
        12 * E4 t ^ 2 * ((E4 t ^ 2 / E6 t) * z t)) t := by
    have hd42 : HasDerivAt (fun s => E4 s ^ 2)
        (2 * E4 t * ((E2 t * E4 t - E6 t) / 3)) t := by
      exact (hasDerivAt_fun_pow (hE4 t) 2).congr_deriv (by ring)
    have h1 := (hd42.const_mul 12).mul (hz_deriv t hE6t)
    exact h1.congr_deriv (by ring)
  have hd_g := hd_num.div hd_den hden_t
  have hd_w1 : HasDerivAt w1 _ t := hd_g.congr_of_eventuallyEq hev_eq
  refine ⟨hzx, hz_deriv t hE6t, _, hd_w1, ?_⟩
  have hw1t : w1 t = (E2 t * E6 t - E4 t ^ 2) * w t / (12 * E4 t ^ 2 * z t) := hev_eq.self_of_nhds
  have hw't := hw'_eq t hE6t
  have hΔt' : E6 t ^ 2 - E4 t ^ 3 ≠ 0 := by intro h; exact hΔt (by linarith)
  simp only [hypODE, hw1t, hw't, num, den, z]
  field_simp [hE4t, hE6t, hE6_2, hΔt, hΔt']
  ring

-- ============================================================================
-- Section 3: Part 3 — General Pfaff Transformation at the ODE Level
-- ============================================================================

private theorem hasDerivAt_pfaff_weight (a : ℝ) {s : ℝ} (hs : s < 1) :
    HasDerivAt (fun τ => Real.exp (-a * Real.log (1 - τ)))
      ((a / (1 - s)) * Real.exp (-a * Real.log (1 - s))) s := by
  have h1s : 1 - s ≠ 0 := by linarith
  have hd1 : HasDerivAt (fun τ => 1 - τ) (-1) s := (hasDerivAt_id s).const_sub 1
  have hd2 : HasDerivAt (fun τ => Real.log (1 - τ)) ((1 - s)⁻¹ * (-1)) s :=
    (Real.hasDerivAt_log h1s).comp s hd1
  have hd3 := (hd2.const_mul (-a)).exp
  exact hd3.congr_deriv (by field_simp [h1s])

private theorem hasDerivAt_mobius {s : ℝ} (hs : s < 1) :
    HasDerivAt (fun τ : ℝ => τ / (τ - 1)) (-1 / (s - 1) ^ 2) s := by
  have hs1 : s - 1 ≠ 0 := by linarith
  have hd := (hasDerivAt_id s).div ((hasDerivAt_id s).sub_const 1) hs1
  exact hd.congr_deriv (by simp only [id]; field_simp [hs1]; ring)

private theorem part3_pfaff_ode (a b c : ℝ) (F F' F'' : ℝ → ℝ) (z : ℝ)
    (hF : ∀ x, HasDerivAt F (F' x) x)
    (hF' : ∀ x, HasDerivAt F' (F'' x) x)
    (hz : z < 1)
    (hode : hypODE a b c (z / (z - 1)) (F (z / (z - 1))) (F' (z / (z - 1))) (F'' (z / (z - 1))) = 0) :
    hypODE a (c - b) c z (pfaffTransform a F z)
      (deriv (pfaffTransform a F) z) (deriv (deriv (pfaffTransform a F)) z) = 0 := by
  let p : ℝ → ℝ := fun τ => Real.exp (-a * Real.log (1 - τ))
  let m : ℝ → ℝ := fun τ => τ / (τ - 1)
  let G1 : ℝ → ℝ := fun s =>
    p s * ((a / (1 - s)) * F (m s) + (-1 / (s - 1) ^ 2) * F' (m s))
  have hG1 : ∀ s, s < 1 → HasDerivAt (pfaffTransform a F) (G1 s) s := by
    intro s hs
    have hFm : HasDerivAt (fun τ => F (m τ)) (F' (m s) * (-1 / (s - 1) ^ 2)) s :=
      (hF (m s)).comp s (hasDerivAt_mobius hs)
    have hprod := (hasDerivAt_pfaff_weight a hs).mul hFm
    exact hprod.congr_deriv (by simp only [G1, p, m]; ring)
  have hderivG_eq : deriv (pfaffTransform a F) =ᶠ[nhds z] G1 := by
    filter_upwards [Iio_mem_nhds hz] with s hs
    exact (hG1 s hs).deriv
  have h1z : 1 - z ≠ 0 := by linarith
  have hz1 : z - 1 ≠ 0 := by linarith
  have hd_p : HasDerivAt p ((a / (1 - z)) * p z) z := hasDerivAt_pfaff_weight a hz
  have hd_Fm : HasDerivAt (fun τ => F (m τ)) (F' (m z) * (-1 / (z - 1) ^ 2)) z :=
    (hF (m z)).comp z (hasDerivAt_mobius hz)
  have hd_F'm : HasDerivAt (fun τ => F' (m τ)) (F'' (m z) * (-1 / (z - 1) ^ 2)) z :=
    (hF' (m z)).comp z (hasDerivAt_mobius hz)
  have hd_inv1 : HasDerivAt (fun τ => a / (1 - τ)) (a / (1 - z) ^ 2) z := by
    have hd := (hasDerivAt_const z a).div ((hasDerivAt_id z).const_sub 1) h1z
    exact hd.congr_deriv (by simp only [id]; field_simp [h1z]; ring)
  have hd_inv2 : HasDerivAt (fun τ => -1 / (τ - 1) ^ 2) (2 / (z - 1) ^ 3) z := by
    have hsq : HasDerivAt (fun τ => (τ - 1) ^ 2) (2 * (z - 1)) z := by
      exact (hasDerivAt_fun_pow ((hasDerivAt_id z).sub_const 1) 2).congr_deriv (by simp)
    have hd := (hasDerivAt_const z (-1 : ℝ)).div hsq (pow_ne_zero 2 hz1)
    exact hd.congr_deriv (by field_simp [hz1]; ring)
  have hd_inner : HasDerivAt
      (fun s => (a / (1 - s)) * F (m s) + (-1 / (s - 1) ^ 2) * F' (m s))
      ((a / (1 - z) ^ 2) * F (m z) + (a / (1 - z)) * (F' (m z) * (-1 / (z - 1) ^ 2)) +
        ((2 / (z - 1) ^ 3) * F' (m z) + (-1 / (z - 1) ^ 2) * (F'' (m z) * (-1 / (z - 1) ^ 2)))) z :=
    (hd_inv1.mul hd_Fm).add (hd_inv2.mul hd_F'm)
  have hd_G1 : HasDerivAt G1 _ z := hd_p.mul hd_inner
  have hd1 : deriv (pfaffTransform a F) z = G1 z := (hG1 z hz).deriv
  have hd2 : deriv (deriv (pfaffTransform a F)) z = deriv G1 z := hderivG_eq.deriv_eq
  rw [hd1, hd2, hd_G1.deriv]
  have hrel : hypODE a (c - b) c z (pfaffTransform a F z) (G1 z)
      ((a / (1 - z)) * p z * ((a / (1 - z)) * F (m z) + (-1 / (z - 1) ^ 2) * F' (m z)) +
        p z * ((a / (1 - z) ^ 2) * F (m z) + (a / (1 - z)) * (F' (m z) * (-1 / (z - 1) ^ 2)) +
          ((2 / (z - 1) ^ 3) * F' (m z) + (-1 / (z - 1) ^ 2) * (F'' (m z) * (-1 / (z - 1) ^ 2))))) =
      (p z / (z - 1)) * hypODE a b c (m z) (F (m z)) (F' (m z)) (F'' (m z)) := by
    simp only [hypODE, pfaffTransform, G1, p, m]
    field_simp [h1z, hz1]
    ring
  rw [hrel, hode, mul_zero]

-- ============================================================================
-- Section 4: Part 4 — Formal Hypergeometric Power-Series Uniqueness
-- ============================================================================

private theorem poch_zero (a : ℝ) : poch a 0 = 1 := by
  simp [poch]

private theorem poch_succ (a : ℝ) (n : Nat) :
    poch a (n + 1) = poch a n * (a + (n : ℝ)) := by
  simp [poch, Finset.prod_range_succ]

private theorem poch_ne_zero {c : ℝ} (hc : ∀ n : Nat, c + (n : ℝ) ≠ 0) :
    ∀ n : Nat, poch c n ≠ 0
  | 0 => by simp [poch]
  | n + 1 => by
      rw [poch_succ]
      exact mul_ne_zero (poch_ne_zero hc n) (hc n)

private theorem hypCoeff_zero (a b c : ℝ) : hypCoeff a b c 0 = 1 := by
  simp [hypCoeff, poch_zero]

private theorem hypCoeff_rec {a b c : ℝ} (hc : ∀ n : Nat, c + (n : ℝ) ≠ 0) (n : Nat) :
    ((n : ℝ) + 1) * (c + (n : ℝ)) * hypCoeff a b c (n + 1) =
      (a + (n : ℝ)) * (b + (n : ℝ)) * hypCoeff a b c n := by
  simp only [hypCoeff, poch_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hpc : poch c n ≠ 0 := poch_ne_zero hc n
  have hcn : c + (n : ℝ) ≠ 0 := hc n
  have hfac : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hpc, hcn, hfac, hn1]

private theorem part4_hypCoeff_unique (a b c : ℝ) (u : Nat → ℝ)
    (hc : ∀ n : Nat, c + (n : ℝ) ≠ 0) :
    (u 0 = 1 ∧
      ∀ n : Nat, ((n : ℝ) + 1) * (c + (n : ℝ)) * u (n + 1) =
        (a + (n : ℝ)) * (b + (n : ℝ)) * u n) ↔
      ∀ n : Nat, u n = hypCoeff a b c n := by
  constructor
  · rintro ⟨hu0, hrec⟩ n
    induction n with
    | zero => rw [hu0, hypCoeff_zero]
    | succ k ih =>
        have h1 := hrec k
        have h2 := hypCoeff_rec (a := a) (b := b) hc k
        rw [ih] at h1
        have hne : ((k : ℝ) + 1) * (c + (k : ℝ)) ≠ 0 :=
          mul_ne_zero (by positivity) (hc k)
        exact mul_left_cancel₀ hne (h1.trans h2.symm)
  · intro heq
    refine ⟨by rw [heq 0, hypCoeff_zero], fun n => ?_⟩
    rw [heq (n + 1), heq n]
    exact hypCoeff_rec hc n

end OMA.P_mo_334320

-- ============================================================================
-- Section 5: Main Theorem
-- ============================================================================

open OMA.S_mo_334320 OMA.P_mo_334320 in
theorem OMA.solution : type_of% @OMA.S_mo_334320.main := by
  refine ⟨part1_ramanujan_e4, part2_ramanujan_e6, part3_pfaff_ode, part4_hypCoeff_unique, ?_⟩
  refine ⟨by simp [hypCoeff, poch], ?_, by simp [hypCoeff, poch], ?_⟩
  · simp only [hypCoeff, poch, Finset.prod_range_one, Nat.factorial_one]
    norm_num
  · simp only [hypCoeff, poch, Finset.prod_range_one, Nat.factorial_one]
    norm_num
