import OMAStatements.S_mo_338413
import Mathlib

namespace OMA.P_mo_338413

open scoped RealInnerProductSpace
open OMA.S_mo_338413

/-! ### Section 1: Unified Bilinear Algebra Identity for `S^n` (`ε = 1`) and `H^n` (`ε = -1`) -/

private lemma unified_curv_algebra
    {ε a u φ c rk kg2 f fp fpp : ℝ}
    (hε : ε ^ 2 = 1) (hφ : φ ≠ 0) (hφ2 : φ ^ 2 = ε * (1 - u ^ 2))
    (hf : f = a / φ)
    (hfp : φ ^ 2 * fp = ε * (u * f - 1))
    (hfpp : φ ^ 2 * fpp = ε * (f + 3 * u * fp)) :
    let up := -ε * φ * c
    let upp := -ε * (u + φ * rk)
    let g_pp := φ ^ 2
    let g_p_p1 := u * φ * c
    let g_p_p2 := -ε * φ ^ 2 + u * φ * rk
    let g_p1_p1 := 1 - ε * φ ^ 2 * c ^ 2
    let g_p1_p2 := -ε * φ * c * (u + φ * rk)
    let g_p2_p2 := ε + kg2 - ε * (u + φ * rk) ^ 2
    let A1 := fp * up
    let B1 := f
    let A2 := fpp * up ^ 2 + fp * upp
    let B2 := 2 * fp * up
    let C2 := f
    let g11 := A1 ^ 2 * g_pp + 2 * A1 * B1 * g_p_p1 + B1 ^ 2 * g_p1_p1
    let g12 := A1 * A2 * g_pp + (A1 * B2 + B1 * A2) * g_p_p1 + A1 * C2 * g_p_p2 +
      B1 * B2 * g_p1_p1 + B1 * C2 * g_p1_p2
    let g22 := A2 ^ 2 * g_pp + B2 ^ 2 * g_p1_p1 + C2 ^ 2 * g_p2_p2 +
      2 * A2 * B2 * g_p_p1 + 2 * A2 * C2 * g_p_p2 + 2 * B2 * C2 * g_p1_p2
    let lamp := (φ - a * u) / φ ^ 2
    let mu := (a - φ * u) / φ ^ 2
    let s2 := 1 - c ^ 2
    let Lam := c ^ 2 + f ^ 2 * s2
    let Q := 2 * lamp * c ^ 2 + f * mu * s2
    g11 = Lam ∧
      g11 * g22 - g12 ^ 2 =
        f ^ 2 * Lam * kg2 + f ^ 2 * (1 - f ^ 2) * rk ^ 2 - 2 * f * Q * rk + s2 * Q ^ 2 := by
  have ha : a = φ * f := by rw [hf]; field_simp [hφ]
  have hfp_eq : fp = ε * (u * f - 1) / φ ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 hφ)]; linarith [hfp]
  have hfpp_eq : fpp = ε * (f + 3 * u * fp) / φ ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 hφ)]; linarith [hfpp]
  intro up upp g_pp g_p_p1 g_p_p2 g_p1_p1 g_p1_p2 g_p2_p2
    A1 B1 A2 B2 C2 g11 g12 g22 lamp mu s2 Lam Q
  have hg11 : g11 = Lam := by
    dsimp only [g11, Lam, s2, A1, B1, g_pp, g_p_p1, g_p1_p1, up]
    rw [hfp_eq]
    rcases sq_eq_one_iff.mp hε with rfl | rfl
    · have h2 : φ ^ 2 = 1 - u ^ 2 := by linarith
      field_simp [hφ]; rw [h2]; ring
    · have h2 : φ ^ 2 = u ^ 2 - 1 := by linarith
      field_simp [hφ]; rw [h2]; ring
  have hg12 : g12 = (1 - f ^ 2) * c * rk + c * s2 * (2 * f * lamp - mu) := by
    dsimp only [g12, s2, lamp, mu, A1, B1, A2, B2, C2,
      g_pp, g_p_p1, g_p_p2, g_p1_p1, g_p1_p2, up, upp]
    rw [hfpp_eq, hfp_eq, ha]
    rcases sq_eq_one_iff.mp hε with rfl | rfl
    · have h2 : φ ^ 2 = 1 - u ^ 2 := by linarith
      field_simp [hφ]
      ring_nf
      simp only [show φ ^ 3 = φ ^ 2 * φ by ring, h2]
      ring
    · have h2 : φ ^ 2 = u ^ 2 - 1 := by linarith
      field_simp [hφ]
      ring_nf
      simp only [show φ ^ 3 = φ ^ 2 * φ by ring, h2]
      ring
  have hg22 : g22 = f ^ 2 * kg2 + (1 - f ^ 2) * rk ^ 2 -
      2 * (2 * f * lamp * c ^ 2 + mu * s2) * rk +
      s2 * (4 * lamp ^ 2 * c ^ 2 + mu ^ 2 * s2) := by
    dsimp only [g22, s2, lamp, mu, A2, B2, C2,
      g_pp, g_p_p1, g_p_p2, g_p1_p1, g_p1_p2, g_p2_p2, up, upp]
    rw [hfpp_eq, hfp_eq, ha]
    rcases sq_eq_one_iff.mp hε with rfl | rfl
    · have h2 : φ ^ 2 = 1 - u ^ 2 := by linarith
      field_simp [hφ]
      ring_nf
      simp only [show φ ^ 4 = (φ ^ 2) ^ 2 by ring, show φ ^ 3 = φ ^ 2 * φ by ring, h2]
      ring
    · have h2 : φ ^ 2 = u ^ 2 - 1 := by linarith
      field_simp [hφ]
      ring_nf
      simp only [show φ ^ 4 = (φ ^ 2) ^ 2 by ring, show φ ^ 3 = φ ^ 2 * φ by ring, h2]
      ring
  refine ⟨hg11, ?_⟩
  rw [hg11, hg12, hg22]
  dsimp only [Lam, Q, s2]
  ring

/-! ### Section 2: `arccosh` and Scalar Scale-Function Calculus -/

private lemma cosh_arccosh {u : ℝ} (hu : 1 ≤ u) : Real.cosh (arccosh u) = u := by
  unfold arccosh
  have hsq : 0 ≤ u ^ 2 - 1 := by nlinarith
  have hpos : 0 < u + Real.sqrt (u ^ 2 - 1) := by linarith [Real.sqrt_nonneg (u ^ 2 - 1)]
  rw [Real.cosh_eq, Real.exp_log hpos, Real.exp_neg, Real.exp_log hpos]
  have hmul : (u + Real.sqrt (u ^ 2 - 1)) * (u - Real.sqrt (u ^ 2 - 1)) = 1 := by
    have hs : Real.sqrt (u ^ 2 - 1) ^ 2 = u ^ 2 - 1 := Real.sq_sqrt hsq
    nlinarith
  have hinv : (u + Real.sqrt (u ^ 2 - 1))⁻¹ = u - Real.sqrt (u ^ 2 - 1) := by
    rw [inv_eq_iff_eq_inv]
    exact eq_inv_of_mul_eq_one_right (by rw [mul_comm]; exact hmul)
  rw [hinv]; ring

private lemma sinh_arccosh {u : ℝ} (hu : 1 ≤ u) :
    Real.sinh (arccosh u) = Real.sqrt (u ^ 2 - 1) := by
  unfold arccosh
  have hsq : 0 ≤ u ^ 2 - 1 := by nlinarith
  have hpos : 0 < u + Real.sqrt (u ^ 2 - 1) := by linarith [Real.sqrt_nonneg (u ^ 2 - 1)]
  rw [Real.sinh_eq, Real.exp_log hpos, Real.exp_neg, Real.exp_log hpos]
  have hmul : (u + Real.sqrt (u ^ 2 - 1)) * (u - Real.sqrt (u ^ 2 - 1)) = 1 := by
    have hs : Real.sqrt (u ^ 2 - 1) ^ 2 = u ^ 2 - 1 := Real.sq_sqrt hsq
    nlinarith
  have hinv : (u + Real.sqrt (u ^ 2 - 1))⁻¹ = u - Real.sqrt (u ^ 2 - 1) := by
    rw [inv_eq_iff_eq_inv]
    exact eq_inv_of_mul_eq_one_right (by rw [mul_comm]; exact hmul)
  rw [hinv]; ring

private lemma arccosh_pos {u : ℝ} (hu : 1 < u) : 0 < arccosh u := by
  unfold arccosh
  apply Real.log_pos
  have hsq : 0 < u ^ 2 - 1 := by nlinarith
  linarith [Real.sqrt_pos.mpr hsq]

private lemma hasDerivAt_arccosh {u : ℝ} (hu : 1 < u) :
    HasDerivAt arccosh (1 / Real.sqrt (u ^ 2 - 1)) u := by
  unfold arccosh
  have hsq : 0 < u ^ 2 - 1 := by nlinarith
  have hsqrt_pos : 0 < Real.sqrt (u ^ 2 - 1) := Real.sqrt_pos.mpr hsq
  have hpos : 0 < u + Real.sqrt (u ^ 2 - 1) := by linarith
  have h1 : HasDerivAt (fun x : ℝ => x ^ 2 - 1) (2 * u) u := by
    simpa using ((hasDerivAt_pow 2 u).sub_const 1)
  have h2 : HasDerivAt (fun x : ℝ => Real.sqrt (x ^ 2 - 1))
      (2 * u / (2 * Real.sqrt (u ^ 2 - 1))) u := h1.sqrt hsq.ne'
  have h3 : HasDerivAt (fun x : ℝ => x + Real.sqrt (x ^ 2 - 1))
      (1 + 2 * u / (2 * Real.sqrt (u ^ 2 - 1))) u := (hasDerivAt_id' u).fun_add h2
  have h4 := h3.log hpos.ne'
  refine h4.congr_deriv ?_
  field_simp [hsqrt_pos.ne', hpos.ne']
  ring

private noncomputable def sphereScale (u : ℝ) : ℝ :=
  Real.arccos u / Real.sqrt (1 - u ^ 2)

private noncomputable def sphereScale' (u : ℝ) : ℝ :=
  (u * sphereScale u - 1) / (1 - u ^ 2)

private noncomputable def sphereScale'' (u : ℝ) : ℝ :=
  (sphereScale u + 3 * u * sphereScale' u) / (1 - u ^ 2)

private lemma hasDerivAt_sphereScale {u : ℝ} (h1 : -1 < u) (h2 : u < 1) :
    HasDerivAt sphereScale (sphereScale' u) u := by
  unfold sphereScale sphereScale'
  have hsq : 0 < 1 - u ^ 2 := by nlinarith
  have hs_pos : 0 < Real.sqrt (1 - u ^ 2) := Real.sqrt_pos.mpr hsq
  have harc : HasDerivAt Real.arccos (-(1 / Real.sqrt (1 - u ^ 2))) u := by
    have := Real.hasDerivAt_arccos (x := u) (by linarith) (by linarith)
    simpa [neg_div] using this
  have hsub : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-(2 * u)) u := by
    have := (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_pow 2 u)
    refine this.congr_deriv ?_; ring
  have hrt : HasDerivAt (fun x : ℝ => Real.sqrt (1 - x ^ 2))
      (-(2 * u) / (2 * Real.sqrt (1 - u ^ 2))) u := hsub.sqrt hsq.ne'
  have hq := harc.fun_div hrt hs_pos.ne'
  refine hq.congr_deriv ?_
  unfold sphereScale
  have hss : Real.sqrt (1 - u ^ 2) ^ 2 = 1 - u ^ 2 := Real.sq_sqrt hsq.le
  field_simp [hs_pos.ne', hsq.ne']
  rw [hss]; ring

private lemma hasDerivAt_sphereScale' {u : ℝ} (h1 : -1 < u) (h2 : u < 1) :
    HasDerivAt sphereScale' (sphereScale'' u) u := by
  unfold sphereScale' sphereScale''
  have hsq : 0 < 1 - u ^ 2 := by nlinarith
  have hnum : HasDerivAt (fun x : ℝ => x * sphereScale x - 1)
      (1 * sphereScale u + u * sphereScale' u) u := by
    have := ((hasDerivAt_id' u).fun_mul (hasDerivAt_sphereScale h1 h2)).sub_const 1
    refine this.congr_deriv ?_; ring
  have hden : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-(2 * u)) u := by
    have := (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_pow 2 u)
    refine this.congr_deriv ?_; ring
  have hq := hnum.fun_div hden hsq.ne'
  refine hq.congr_deriv ?_
  unfold sphereScale'
  field_simp [hsq.ne']
  ring

private noncomputable def hypScale (u : ℝ) : ℝ :=
  arccosh u / Real.sqrt (u ^ 2 - 1)

private noncomputable def hypScale' (u : ℝ) : ℝ :=
  (1 - u * hypScale u) / (u ^ 2 - 1)

private noncomputable def hypScale'' (u : ℝ) : ℝ :=
  -(hypScale u + 3 * u * hypScale' u) / (u ^ 2 - 1)

private lemma hasDerivAt_hypScale {u : ℝ} (hu : 1 < u) :
    HasDerivAt hypScale (hypScale' u) u := by
  unfold hypScale hypScale'
  have hsq : 0 < u ^ 2 - 1 := by nlinarith
  have hs_pos : 0 < Real.sqrt (u ^ 2 - 1) := Real.sqrt_pos.mpr hsq
  have harc := hasDerivAt_arccosh hu
  have hsub : HasDerivAt (fun x : ℝ => x ^ 2 - 1) (2 * u) u := by
    have := (hasDerivAt_pow 2 u).sub_const 1
    refine this.congr_deriv ?_; ring
  have hrt : HasDerivAt (fun x : ℝ => Real.sqrt (x ^ 2 - 1))
      (2 * u / (2 * Real.sqrt (u ^ 2 - 1))) u := hsub.sqrt hsq.ne'
  have hq := harc.fun_div hrt hs_pos.ne'
  refine hq.congr_deriv ?_
  unfold hypScale
  have hss : Real.sqrt (u ^ 2 - 1) ^ 2 = u ^ 2 - 1 := Real.sq_sqrt hsq.le
  field_simp [hs_pos.ne', hsq.ne']
  rw [hss]

private lemma hasDerivAt_hypScale' {u : ℝ} (hu : 1 < u) :
    HasDerivAt hypScale' (hypScale'' u) u := by
  unfold hypScale' hypScale''
  have hsq : 0 < u ^ 2 - 1 := by nlinarith
  have hnum : HasDerivAt (fun x : ℝ => 1 - x * hypScale x)
      (-(1 * hypScale u + u * hypScale' u)) u := by
    have := (hasDerivAt_const u (1 : ℝ)).fun_sub
      ((hasDerivAt_id' u).fun_mul (hasDerivAt_hypScale hu))
    refine this.congr_deriv ?_; ring
  have hden : HasDerivAt (fun x : ℝ => x ^ 2 - 1) (2 * u) u := by
    have := (hasDerivAt_pow 2 u).sub_const 1
    refine this.congr_deriv ?_; ring
  have hq := hnum.fun_div hden hsq.ne'
  refine hq.congr_deriv ?_
  unfold hypScale'
  field_simp [hsq.ne']
  ring

/-! ### Section 3: Differentiating Curves and Exact Formulas on `S^n` and `H^n` -/

private lemma contDiffAt_two_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : ℝ → E} {t : ℝ} (hα : ContDiffAt ℝ 2 α t) :
    (∀ᶠ s in nhds t, HasDerivAt α (deriv α s) s) ∧
      HasDerivAt (deriv α) (deriv (deriv α) t) t := by
  obtain ⟨f', ⟨u, hu, hff'⟩, hf'⟩ :=
    contDiffAt_succ_iff_hasFDerivAt.mp (hα : ContDiffAt ℝ (1 + 1 : ℕ) α t)
  have hd_u : ∀ᶠ s in nhds t, HasDerivAt α (f' s 1) s :=
    Filter.eventually_of_mem hu fun s hs => (hff' s hs).hasDerivAt
  have hderiv_eq : deriv α =ᶠ[nhds t] fun s => f' s 1 :=
    hd_u.mono fun s hs => hs.deriv
  have hd1 : ∀ᶠ s in nhds t, HasDerivAt α (deriv α s) s := by
    filter_upwards [hd_u, hderiv_eq] with s hs heq
    rw [heq]; exact hs
  have hcd_f1 : ContDiffAt ℝ 1 (fun s => f' s 1) t :=
    ((ContinuousLinearMap.apply ℝ E (1 : ℝ)).contDiff.contDiffAt).comp t hf'
  have hdiff_f1 : DifferentiableAt ℝ (fun s => f' s 1) t :=
    hcd_f1.differentiableAt (by norm_num)
  have hdiff_d : DifferentiableAt ℝ (deriv α) t :=
    hdiff_f1.congr_of_eventuallyEq hderiv_eq
  exact ⟨hd1, hdiff_d.hasDerivAt⟩

private lemma hasDerivAt_lorentzInner {n : ℕ} {f g : ℝ → Vec n} {f' g' : Vec n} {s : ℝ}
    (hf : HasDerivAt f f' s) (hg : HasDerivAt g g' s) :
    HasDerivAt (fun r => lorentzInner (f r) (g r))
      (lorentzInner f' (g s) + lorentzInner (f s) g') s := by
  unfold lorentzInner
  have hcoord : ∀ j : Fin (n + 1),
      HasDerivAt (fun r => f r j * g r j) (f' j * g s j + f s j * g' j) s := fun j => by
    have hfj : HasDerivAt (fun r => f r j) (f' j) s :=
      (EuclideanSpace.proj j : Vec n →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s hf
    have hgj : HasDerivAt (fun r => g r j) (g' j) s :=
      (EuclideanSpace.proj j : Vec n →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s hg
    exact hfj.fun_mul hgj
  have h0 := (hcoord 0).fun_neg
  have hsum : HasDerivAt (fun r => ∑ i : Fin n, f r i.succ * g r i.succ)
      (∑ i : Fin n, (f' i.succ * g s i.succ + f s i.succ * g' i.succ)) s :=
    HasDerivAt.fun_sum fun i _ => hcoord i.succ
  refine (h0.fun_add hsum).congr_deriv ?_
  rw [Finset.sum_add_distrib]
  ring

private lemma lorentzInner_comm {n : ℕ} (u v : Vec n) : lorentzInner u v = lorentzInner v u := by
  unfold lorentzInner
  have h : ∑ i : Fin n, u i.succ * v i.succ = ∑ i : Fin n, v i.succ * u i.succ :=
    Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [h]; ring

private lemma lorentzInner_add_left {n : ℕ} (u v w : Vec n) :
    lorentzInner (u + v) w = lorentzInner u w + lorentzInner v w := by
  unfold lorentzInner
  simp only [PiLp.add_apply, add_mul, Finset.sum_add_distrib]
  ring

private lemma lorentzInner_add_right {n : ℕ} (u v w : Vec n) :
    lorentzInner u (v + w) = lorentzInner u v + lorentzInner u w := by
  rw [lorentzInner_comm, lorentzInner_add_left, lorentzInner_comm, lorentzInner_comm w]

private lemma lorentzInner_sub_left {n : ℕ} (u v w : Vec n) :
    lorentzInner (u - v) w = lorentzInner u w - lorentzInner v w := by
  unfold lorentzInner
  simp only [PiLp.sub_apply, sub_mul, Finset.sum_sub_distrib]
  ring

private lemma lorentzInner_sub_right {n : ℕ} (u v w : Vec n) :
    lorentzInner u (v - w) = lorentzInner u v - lorentzInner u w := by
  rw [lorentzInner_comm, lorentzInner_sub_left, lorentzInner_comm, lorentzInner_comm w]

private lemma lorentzInner_smul_left {n : ℕ} (r : ℝ) (u v : Vec n) :
    lorentzInner (r • u) v = r * lorentzInner u v := by
  unfold lorentzInner
  simp only [PiLp.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  ring

private lemma lorentzInner_smul_right {n : ℕ} (r : ℝ) (u v : Vec n) :
    lorentzInner u (r • v) = r * lorentzInner u v := by
  rw [lorentzInner_comm, lorentzInner_smul_left, lorentzInner_comm]

private lemma hasDerivAt_const_inner {n : ℕ} (x : Vec n) {f : ℝ → Vec n} {f' : Vec n} {s : ℝ}
    (hf : HasDerivAt f f' s) :
    HasDerivAt (fun r => ⟪x, f r⟫) ⟪x, f'⟫ s := by
  have h := (hasDerivAt_const s x).inner ℝ hf
  simpa [inner_zero_left] using h

private lemma hasDerivAt_const_lorentz {n : ℕ} (x : Vec n) {f : ℝ → Vec n} {f' : Vec n} {s : ℝ}
    (hf : HasDerivAt f f' s) :
    HasDerivAt (fun r => lorentzInner x (f r)) (lorentzInner x f') s := by
  have h := hasDerivAt_lorentzInner (hasDerivAt_const s x) hf
  have h0 : lorentzInner (0 : Vec n) (f s) = 0 := by
    unfold lorentzInner; simp
  simpa [h0] using h

private lemma sphere_curv_exact
    (n : ℕ) (_ : 2 ≤ n) (x : Vec n) (α : ℝ → Vec n) (t : ℝ)
    (hx : ⟪x, x⟫ = 1)
    (hα : ContDiffAt ℝ 2 α t)
    (hunit : ∀ᶠ s in nhds t, ⟪α s, α s⟫ = 1 ∧ ⟪deriv α s, deriv α s⟫ = 1)
    (hgt : -1 < ⟪x, α t⟫) (hlt : ⟪x, α t⟫ < 1) :
    let γ := fun s => sphereInvExp x (α s)
    let a := Real.arccos ⟪x, α t⟫
    let R := (1 / Real.sin a) • (Real.cos a • α t - x)
    let kg := deriv (deriv α) t + α t
    let c := ⟪deriv α t, R⟫
    let rk := ⟪kg, R⟫
    ⟪deriv γ t, deriv γ t⟫ = c ^ 2 + (sphereLam a) ^ 2 * (1 - c ^ 2) ∧
      curvatureSq (fun u v => ⟪u, v⟫) (deriv γ t) (deriv (deriv γ) t) =
        curvSqFormula (sphereLam a) (sphereLamDeriv a) (sphereMu a) c rk ⟪kg, kg⟫ := by
  intro γ a R kg c rk
  obtain ⟨hd1, hd2⟩ := contDiffAt_two_hasDerivAt hα
  have hα_t : ⟪α t, α t⟫ = 1 := (hunit.self_of_nhds).1
  have hα'_t : ⟪deriv α t, deriv α t⟫ = 1 := (hunit.self_of_nhds).2
  have horth_ev : ∀ᶠ s in nhds t, ⟪α s, deriv α s⟫ = 0 := by
    have hconst : ∀ᶠ s in nhds t, ⟪α s, α s⟫ = 1 := hunit.mono fun s hs => hs.1
    have hconst_nhds : ∀ᶠ s in nhds t, ∀ᶠ r in nhds s, ⟪α r, α r⟫ = 1 :=
      eventually_eventually_nhds.mpr hconst
    filter_upwards [hd1, hconst_nhds] with s hds hcs
    have hdi : HasDerivAt (fun r => ⟪α r, α r⟫) (⟪α s, deriv α s⟫ + ⟪deriv α s, α s⟫) s := by
      simpa [add_comm] using hds.inner ℝ hds
    have hd0 : deriv (fun r => ⟪α r, α r⟫) s = 0 := by
      rw [Filter.EventuallyEq.deriv_eq hcs]; simp
    have hsum : ⟪α s, deriv α s⟫ + ⟪deriv α s, α s⟫ = 0 := by
      rw [← hdi.deriv, hd0]
    rw [real_inner_comm (α s) (deriv α s)] at hsum
    linarith
  have horth_t : ⟪α t, deriv α t⟫ = 0 := horth_ev.self_of_nhds
  have hα_α'' : ⟪α t, deriv (deriv α) t⟫ = -1 := by
    have hdi : HasDerivAt (fun s => ⟪α s, deriv α s⟫)
        (⟪α t, deriv (deriv α) t⟫ + ⟪deriv α t, deriv α t⟫) t := by
      simpa [add_comm] using (hd1.self_of_nhds).inner ℝ hd2
    have hd0 : deriv (fun s => ⟪α s, deriv α s⟫) t = 0 := by
      rw [Filter.EventuallyEq.deriv_eq horth_ev]; simp
    have hsum : ⟪α t, deriv (deriv α) t⟫ + ⟪deriv α t, deriv α t⟫ = 0 := by
      rw [← hdi.deriv, hd0]
    linarith [hα'_t]
  have hα'_α'' : ⟪deriv α t, deriv (deriv α) t⟫ = 0 := by
    have hconst : ∀ᶠ s in nhds t, ⟪deriv α s, deriv α s⟫ = 1 := hunit.mono fun s hs => hs.2
    have hdi : HasDerivAt (fun s => ⟪deriv α s, deriv α s⟫)
        (⟪deriv α t, deriv (deriv α) t⟫ + ⟪deriv (deriv α) t, deriv α t⟫) t := by
      simpa [add_comm] using hd2.inner ℝ hd2
    have hd0 : deriv (fun s => ⟪deriv α s, deriv α s⟫) t = 0 := by
      rw [Filter.EventuallyEq.deriv_eq hconst]; simp
    have hsum : ⟪deriv α t, deriv (deriv α) t⟫ + ⟪deriv (deriv α) t, deriv α t⟫ = 0 := by
      rw [← hdi.deriv, hd0]
    rw [real_inner_comm (deriv α t) (deriv (deriv α) t)] at hsum
    linarith
  let u : ℝ → ℝ := fun s => ⟪x, α s⟫
  let u' : ℝ → ℝ := fun s => ⟪x, deriv α s⟫
  let u'' : ℝ := ⟪x, deriv (deriv α) t⟫
  let p : ℝ → Vec n := fun s => α s - u s • x
  let p' : ℝ → Vec n := fun s => deriv α s - u' s • x
  let p'' : Vec n := deriv (deriv α) t - u'' • x
  have hdu_ev : ∀ᶠ s in nhds t, HasDerivAt u (u' s) s :=
    hd1.mono fun s hds => hasDerivAt_const_inner x hds
  have hdu2 : HasDerivAt u' u'' t := hasDerivAt_const_inner x hd2
  have hdp_ev : ∀ᶠ s in nhds t, HasDerivAt p (p' s) s := by
    filter_upwards [hd1, hdu_ev] with s hds hdus
    exact hds.fun_sub (hdus.smul_const x)
  have hdp2 : HasDerivAt p' p'' t := hd2.fun_sub (hdu2.smul_const x)
  have hu_cont : ContinuousAt u t := (hdu_ev.self_of_nhds).continuousAt
  have hu_bnd : ∀ᶠ s in nhds t, -1 < u s ∧ u s < 1 :=
    hu_cont.eventually (Ioo_mem_nhds hgt hlt)
  let γ' : ℝ → Vec n := fun s =>
    (sphereScale' (u s) * u' s) • p s + sphereScale (u s) • p' s
  let γ'' : Vec n :=
    (sphereScale'' (u t) * (u' t) ^ 2 + sphereScale' (u t) * u'') • p t +
      (2 * sphereScale' (u t) * u' t) • p' t +
      sphereScale (u t) • p''
  have hdγ_ev : ∀ᶠ s in nhds t, HasDerivAt γ (γ' s) s := by
    filter_upwards [hdu_ev, hdp_ev, hu_bnd] with s hdus hdps ⟨h1, h2⟩
    have hsc : HasDerivAt (fun r => sphereScale (u r)) (sphereScale' (u s) * u' s) s :=
      (hasDerivAt_sphereScale h1 h2).comp s hdus
    have hγeq : γ = fun r => sphereScale (u r) • p r := by funext r; rfl
    rw [hγeq]
    refine (hsc.fun_smul hdps).congr_deriv ?_
    dsimp only [γ']; abel
  have hdγ2 : HasDerivAt γ' γ'' t := by
    have hsc : HasDerivAt (fun r => sphereScale (u r)) (sphereScale' (u t) * u' t) t :=
      (hasDerivAt_sphereScale (u := u t) hgt hlt).comp t (hdu_ev.self_of_nhds)
    have hsc' : HasDerivAt (fun r => sphereScale' (u r)) (sphereScale'' (u t) * u' t) t :=
      (hasDerivAt_sphereScale' (u := u t) hgt hlt).comp t (hdu_ev.self_of_nhds)
    have hmul : HasDerivAt (fun r => sphereScale' (u r) * u' r)
        (sphereScale'' (u t) * u' t * u' t + sphereScale' (u t) * u'') t :=
      hsc'.fun_mul hdu2
    have hsum := (hmul.fun_smul (hdp_ev.self_of_nhds)).fun_add (hsc.fun_smul hdp2)
    refine hsum.congr_deriv ?_
    dsimp only [γ'']
    module
  have hderiv_γ_ev : deriv γ =ᶠ[nhds t] γ' := hdγ_ev.mono fun s hs => hs.deriv
  have hderiv_γ_t : deriv γ t = γ' t := hderiv_γ_ev.self_of_nhds
  have hderiv2_γ_t : deriv (deriv γ) t = γ'' := by
    rw [Filter.EventuallyEq.deriv_eq hderiv_γ_ev, hdγ2.deriv]
  have hcos_a : Real.cos a = u t := Real.cos_arccos hgt.le hlt.le
  have ha_pos : 0 < a := Real.arccos_pos.mpr hlt
  have ha_lt_pi : a < Real.pi := Real.arccos_lt_pi.mpr hgt
  have hsin_pos : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi ha_pos ha_lt_pi
  have hsin_ne : Real.sin a ≠ 0 := hsin_pos.ne'
  have hsin_sq : (Real.sin a) ^ 2 = 1 - (u t) ^ 2 := by
    rw [← hcos_a]; linarith [Real.sin_sq_add_cos_sq a]
  have hsqrt_eq : Real.sqrt (1 - (u t) ^ 2) = Real.sin a := by
    rw [← hsin_sq, Real.sqrt_sq hsin_pos.le]
  have hf_eq : sphereScale (u t) = sphereLam a := by
    unfold sphereScale sphereLam; rw [hsqrt_eq]
  have hfp_rel : (Real.sin a) ^ 2 * sphereScale' (u t) = 1 * (u t * sphereScale (u t) - 1) := by
    unfold sphereScale'
    rw [hsin_sq, one_mul, mul_div_cancel₀ _ (by linarith [sq_pos_of_pos hsin_pos, hsin_sq])]
  have hfpp_rel : (Real.sin a) ^ 2 * sphereScale'' (u t) =
      1 * (sphereScale (u t) + 3 * u t * sphereScale' (u t)) := by
    unfold sphereScale''
    rw [hsin_sq, one_mul, mul_div_cancel₀ _ (by linarith [sq_pos_of_pos hsin_pos, hsin_sq])]
  have hup_eq : u' t = -(1 : ℝ) * Real.sin a * c := by
    dsimp only [c, R, u']
    rw [inner_smul_right, inner_sub_right, inner_smul_right, real_inner_comm (α t) (deriv α t),
        horth_t, mul_zero, zero_sub, real_inner_comm x (deriv α t)]
    field_simp [hsin_ne]
  have hkg_α : ⟪kg, α t⟫ = 0 := by
    dsimp only [kg]; rw [inner_add_left, real_inner_comm (α t) (deriv (deriv α) t), hα_α'', hα_t]
    ring
  have hupp_eq : u'' = -(1 : ℝ) * (u t + Real.sin a * rk) := by
    have hrk : rk = -(1 / Real.sin a) * (u'' + u t) := by
      dsimp only [rk, R, u'', u]
      rw [inner_smul_right, inner_sub_right, inner_smul_right, hkg_α, mul_zero, zero_sub,
          real_inner_comm x kg]
      dsimp only [kg]
      rw [inner_add_right]
      ring
    rw [hrk]; field_simp [hsin_ne]; ring
  have hg_pp : ⟪p t, p t⟫ = (Real.sin a) ^ 2 := by
    dsimp only [p]
    rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
        inner_smul_right, inner_smul_left, real_inner_comm x (α t), hα_t, hx]
    simp only [conj_trivial]
    change 1 - u t * u t - (u t * u t - u t * (u t * 1)) = (Real.sin a) ^ 2
    linarith [hsin_sq]
  have hg_p_p1 : ⟪p t, p' t⟫ = u t * Real.sin a * c := by
    dsimp only [p, p']
    rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
        inner_smul_right, inner_smul_left, real_inner_comm x (α t), horth_t, hx]
    simp only [conj_trivial]
    change 0 - u' t * u t - (u t * u' t - u' t * (u t * 1)) = u t * Real.sin a * c
    rw [hup_eq]; ring
  have hg_p_p2 : ⟪p t, p''⟫ = -(1 : ℝ) * (Real.sin a) ^ 2 + u t * Real.sin a * rk := by
    dsimp only [p, p'']
    rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
        inner_smul_right, inner_smul_left, real_inner_comm x (α t), hα_α'', hx]
    simp only [conj_trivial]
    change -1 - u'' * u t - (u t * u'' - u'' * (u t * 1)) = _
    rw [hupp_eq]; linarith [hsin_sq]
  have hg_p1_p1 : ⟪p' t, p' t⟫ = 1 - (1 : ℝ) * (Real.sin a) ^ 2 * c ^ 2 := by
    dsimp only [p']
    rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
        inner_smul_right, inner_smul_left, real_inner_comm x (deriv α t), hα'_t, hx]
    simp only [conj_trivial]
    change 1 - u' t * u' t - (u' t * u' t - u' t * (u' t * 1)) = _
    rw [hup_eq]; ring
  have hg_p1_p2 : ⟪p' t, p''⟫ = -(1 : ℝ) * Real.sin a * c * (u t + Real.sin a * rk) := by
    dsimp only [p', p'']
    rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
        inner_smul_right, inner_smul_left, real_inner_comm x (deriv α t), hα'_α'', hx]
    simp only [conj_trivial]
    change 0 - u'' * u' t - (u' t * u'' - u'' * (u' t * 1)) = _
    rw [hup_eq, hupp_eq]; ring
  have hg_p2_p2 : ⟪p'', p''⟫ = (1 : ℝ) + ⟪kg, kg⟫ - (1 : ℝ) * (u t + Real.sin a * rk) ^ 2 := by
    have hα''_eq : deriv (deriv α) t = kg - α t := by dsimp only [kg]; abel
    have hα''_sq : ⟪deriv (deriv α) t, deriv (deriv α) t⟫ = 1 + ⟪kg, kg⟫ := by
      rw [hα''_eq, inner_sub_left, inner_sub_right, inner_sub_right,
          real_inner_comm kg (α t), hkg_α, hα_t]
      ring
    dsimp only [p'']
    rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
        inner_smul_right, inner_smul_left, real_inner_comm x (deriv (deriv α) t), hα''_sq, hx]
    simp only [conj_trivial]
    change 1 + ⟪kg, kg⟫ - u'' * u'' - (u'' * u'' - u'' * (u'' * 1)) = _
    rw [hupp_eq]; ring
  let A1 := sphereScale' (u t) * u' t
  let B1 := sphereScale (u t)
  let A2 := sphereScale'' (u t) * (u' t) ^ 2 + sphereScale' (u t) * u''
  let B2 := 2 * sphereScale' (u t) * u' t
  let C2 := sphereScale (u t)
  have h11 : ⟪γ' t, γ' t⟫ =
      A1 ^ 2 * ⟪p t, p t⟫ + 2 * A1 * B1 * ⟪p t, p' t⟫ + B1 ^ 2 * ⟪p' t, p' t⟫ := by
    change ⟪A1 • p t + B1 • p' t, A1 • p t + B1 • p' t⟫ = _
    rw [inner_add_left, inner_add_right, inner_add_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        real_inner_comm (p' t) (p t)]
    simp only [conj_trivial]; ring
  have h12 : ⟪γ' t, γ''⟫ =
      A1 * A2 * ⟪p t, p t⟫ + (A1 * B2 + B1 * A2) * ⟪p t, p' t⟫ + A1 * C2 * ⟪p t, p''⟫ +
        B1 * B2 * ⟪p' t, p' t⟫ + B1 * C2 * ⟪p' t, p''⟫ := by
    change ⟪A1 • p t + B1 • p' t, A2 • p t + B2 • p' t + C2 • p''⟫ = _
    rw [inner_add_left, inner_add_right, inner_add_right, inner_add_right, inner_add_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        real_inner_comm (p' t) (p t)]
    simp only [conj_trivial]; ring
  have h22 : ⟪γ'', γ''⟫ =
      A2 ^ 2 * ⟪p t, p t⟫ + B2 ^ 2 * ⟪p' t, p' t⟫ + C2 ^ 2 * ⟪p'', p''⟫ +
        2 * A2 * B2 * ⟪p t, p' t⟫ + 2 * A2 * C2 * ⟪p t, p''⟫ +
        2 * B2 * C2 * ⟪p' t, p''⟫ := by
    change ⟪A2 • p t + B2 • p' t + C2 • p'', A2 • p t + B2 • p' t + C2 • p''⟫ = _
    rw [inner_add_left, inner_add_left, inner_add_right, inner_add_right,
        inner_add_right, inner_add_right, inner_add_right, inner_add_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        inner_smul_left, inner_smul_right,
        real_inner_comm (p' t) (p t), real_inner_comm p'' (p t), real_inner_comm p'' (p' t)]
    simp only [conj_trivial]; ring
  have halg := unified_curv_algebra (ε := 1) (a := a) (u := u t) (φ := Real.sin a)
    (c := c) (rk := rk) (kg2 := ⟪kg, kg⟫)
    (f := sphereScale (u t)) (fp := sphereScale' (u t)) (fpp := sphereScale'' (u t))
    (by norm_num) hsin_ne (by linarith [hsin_sq]) hf_eq hfp_rel hfpp_rel
  dsimp only at halg
  have h11' : ⟪deriv γ t, deriv γ t⟫ = c ^ 2 + (sphereLam a) ^ 2 * (1 - c ^ 2) := by
    rw [hderiv_γ_t, h11, hg_pp, hg_p_p1, hg_p1_p1]
    dsimp only [A1, B1]; rw [hup_eq, halg.1, hf_eq]
  refine ⟨h11', ?_⟩
  unfold curvatureSq curvSqFormula
  dsimp only
  have hnum : ⟪deriv γ t, deriv γ t⟫ * ⟪deriv (deriv γ) t, deriv (deriv γ) t⟫ -
      ⟪deriv γ t, deriv (deriv γ) t⟫ ^ 2 =
      (sphereLam a) ^ 2 * (c ^ 2 + (sphereLam a) ^ 2 * (1 - c ^ 2)) * ⟪kg, kg⟫ +
        (sphereLam a) ^ 2 * (1 - (sphereLam a) ^ 2) * rk ^ 2 -
        2 * sphereLam a *
          (2 * sphereLamDeriv a * c ^ 2 + sphereLam a * sphereMu a * (1 - c ^ 2)) * rk +
        (1 - c ^ 2) *
          (2 * sphereLamDeriv a * c ^ 2 + sphereLam a * sphereMu a * (1 - c ^ 2)) ^ 2 := by
    rw [hderiv_γ_t, hderiv2_γ_t, h11, h12, h22,
        hg_pp, hg_p_p1, hg_p_p2, hg_p1_p1, hg_p1_p2, hg_p2_p2]
    dsimp only [A1, B1, A2, B2, C2]
    rw [hup_eq, hupp_eq, hf_eq]
    have h2 := halg.2
    rw [hf_eq] at h2
    unfold sphereLamDeriv sphereMu
    rw [hcos_a]
    exact h2
  rw [hnum, h11']

private lemma hyp_curv_exact
    (n : ℕ) (_ : 2 ≤ n) (x : Vec n) (α : ℝ → Vec n) (t : ℝ)
    (hx : lorentzInner x x = -1) (_ : 0 < x 0)
    (hα : ContDiffAt ℝ 2 α t)
    (hunit : ∀ᶠ s in nhds t,
      lorentzInner (α s) (α s) = -1 ∧ 0 < (α s) 0 ∧
        lorentzInner (deriv α s) (deriv α s) = 1)
    (hgt : 1 < -lorentzInner x (α t)) :
    let γ := fun s => hypInvExp x (α s)
    let a := arccosh (-lorentzInner x (α t))
    let R := (1 / Real.sinh a) • (Real.cosh a • α t - x)
    let kg := deriv (deriv α) t - α t
    let c := lorentzInner (deriv α t) R
    let rk := lorentzInner kg R
    lorentzInner (deriv γ t) (deriv γ t) = c ^ 2 + (hypLam a) ^ 2 * (1 - c ^ 2) ∧
      curvatureSq lorentzInner (deriv γ t) (deriv (deriv γ) t) =
        curvSqFormula (hypLam a) (hypLamDeriv a) (hypMu a) c rk (lorentzInner kg kg) := by
  intro γ a R kg c rk
  obtain ⟨hd1, hd2⟩ := contDiffAt_two_hasDerivAt hα
  have hα_t : lorentzInner (α t) (α t) = -1 := (hunit.self_of_nhds).1
  have hα'_t : lorentzInner (deriv α t) (deriv α t) = 1 := (hunit.self_of_nhds).2.2
  have horth_ev : ∀ᶠ s in nhds t, lorentzInner (α s) (deriv α s) = 0 := by
    have hconst : ∀ᶠ s in nhds t, lorentzInner (α s) (α s) = -1 := hunit.mono fun s hs => hs.1
    have hconst_nhds : ∀ᶠ s in nhds t, ∀ᶠ r in nhds s, lorentzInner (α r) (α r) = -1 :=
      eventually_eventually_nhds.mpr hconst
    filter_upwards [hd1, hconst_nhds] with s hds hcs
    have hdi := hasDerivAt_lorentzInner hds hds
    have hd0 : deriv (fun r => lorentzInner (α r) (α r)) s = 0 := by
      rw [Filter.EventuallyEq.deriv_eq hcs]; simp
    have hsum : lorentzInner (deriv α s) (α s) + lorentzInner (α s) (deriv α s) = 0 := by
      rw [← hdi.deriv, hd0]
    rw [lorentzInner_comm (deriv α s) (α s)] at hsum
    linarith
  have horth_t : lorentzInner (α t) (deriv α t) = 0 := horth_ev.self_of_nhds
  have hα_α'' : lorentzInner (α t) (deriv (deriv α) t) = -1 := by
    have hdi := hasDerivAt_lorentzInner (hd1.self_of_nhds) hd2
    have hd0 : deriv (fun s => lorentzInner (α s) (deriv α s)) t = 0 := by
      rw [Filter.EventuallyEq.deriv_eq horth_ev]; simp
    have hsum : lorentzInner (deriv α t) (deriv α t) +
        lorentzInner (α t) (deriv (deriv α) t) = 0 := by
      rw [← hdi.deriv, hd0]
    linarith [hα'_t]
  have hα'_α'' : lorentzInner (deriv α t) (deriv (deriv α) t) = 0 := by
    have hconst : ∀ᶠ s in nhds t, lorentzInner (deriv α s) (deriv α s) = 1 :=
      hunit.mono fun s hs => hs.2.2
    have hdi := hasDerivAt_lorentzInner hd2 hd2
    have hd0 : deriv (fun s => lorentzInner (deriv α s) (deriv α s)) t = 0 := by
      rw [Filter.EventuallyEq.deriv_eq hconst]; simp
    have hsum : lorentzInner (deriv (deriv α) t) (deriv α t) +
        lorentzInner (deriv α t) (deriv (deriv α) t) = 0 := by
      rw [← hdi.deriv, hd0]
    rw [lorentzInner_comm (deriv (deriv α) t) (deriv α t)] at hsum
    linarith
  let u : ℝ → ℝ := fun s => -lorentzInner x (α s)
  let u' : ℝ → ℝ := fun s => -lorentzInner x (deriv α s)
  let u'' : ℝ := -lorentzInner x (deriv (deriv α) t)
  let p : ℝ → Vec n := fun s => α s - u s • x
  let p' : ℝ → Vec n := fun s => deriv α s - u' s • x
  let p'' : Vec n := deriv (deriv α) t - u'' • x
  have hdu_ev : ∀ᶠ s in nhds t, HasDerivAt u (u' s) s :=
    hd1.mono fun s hds => (hasDerivAt_const_lorentz x hds).fun_neg
  have hdu2 : HasDerivAt u' u'' t := (hasDerivAt_const_lorentz x hd2).fun_neg
  have hdp_ev : ∀ᶠ s in nhds t, HasDerivAt p (p' s) s := by
    filter_upwards [hd1, hdu_ev] with s hds hdus
    exact hds.fun_sub (hdus.smul_const x)
  have hdp2 : HasDerivAt p' p'' t := hd2.fun_sub (hdu2.smul_const x)
  have hu_cont : ContinuousAt u t := (hdu_ev.self_of_nhds).continuousAt
  have hu_bnd : ∀ᶠ s in nhds t, 1 < u s := hu_cont.eventually (Ioi_mem_nhds hgt)
  let γ' : ℝ → Vec n := fun s =>
    (hypScale' (u s) * u' s) • p s + hypScale (u s) • p' s
  let γ'' : Vec n :=
    (hypScale'' (u t) * (u' t) ^ 2 + hypScale' (u t) * u'') • p t +
      (2 * hypScale' (u t) * u' t) • p' t +
      hypScale (u t) • p''
  have hdγ_ev : ∀ᶠ s in nhds t, HasDerivAt γ (γ' s) s := by
    filter_upwards [hdu_ev, hdp_ev, hu_bnd] with s hdus hdps h1
    have hsc : HasDerivAt (fun r => hypScale (u r)) (hypScale' (u s) * u' s) s :=
      (hasDerivAt_hypScale h1).comp s hdus
    have hγeq : γ = fun r => hypScale (u r) • p r := by
      funext r
      change hypInvExp x (α r) = _
      unfold hypInvExp hypScale
      dsimp only [u, p]
      rw [neg_sq, neg_smul, sub_neg_eq_add]
    rw [hγeq]
    refine (hsc.fun_smul hdps).congr_deriv ?_
    dsimp only [γ']; abel
  have hdγ2 : HasDerivAt γ' γ'' t := by
    have hsc : HasDerivAt (fun r => hypScale (u r)) (hypScale' (u t) * u' t) t :=
      (hasDerivAt_hypScale (u := u t) hgt).comp t (hdu_ev.self_of_nhds)
    have hsc' : HasDerivAt (fun r => hypScale' (u r)) (hypScale'' (u t) * u' t) t :=
      (hasDerivAt_hypScale' (u := u t) hgt).comp t (hdu_ev.self_of_nhds)
    have hmul : HasDerivAt (fun r => hypScale' (u r) * u' r)
        (hypScale'' (u t) * u' t * u' t + hypScale' (u t) * u'') t :=
      hsc'.fun_mul hdu2
    have hsum := (hmul.fun_smul (hdp_ev.self_of_nhds)).fun_add (hsc.fun_smul hdp2)
    refine hsum.congr_deriv ?_
    dsimp only [γ'']
    module
  have hderiv_γ_ev : deriv γ =ᶠ[nhds t] γ' := hdγ_ev.mono fun s hs => hs.deriv
  have hderiv_γ_t : deriv γ t = γ' t := hderiv_γ_ev.self_of_nhds
  have hderiv2_γ_t : deriv (deriv γ) t = γ'' := by
    rw [Filter.EventuallyEq.deriv_eq hderiv_γ_ev, hdγ2.deriv]
  have hcosh_a : Real.cosh a = u t := cosh_arccosh hgt.le
  have ha_pos : 0 < a := arccosh_pos hgt
  have hsinh_pos : 0 < Real.sinh a := Real.sinh_pos_iff.mpr ha_pos
  have hsinh_ne : Real.sinh a ≠ 0 := hsinh_pos.ne'
  have hsinh_eq : Real.sinh a = Real.sqrt ((u t) ^ 2 - 1) := sinh_arccosh hgt.le
  have hsinh_sq : (Real.sinh a) ^ 2 = (u t) ^ 2 - 1 := by
    rw [← hcosh_a]; linarith [Real.cosh_sq_sub_sinh_sq a]
  have hf_eq : hypScale (u t) = hypLam a := by
    unfold hypScale hypLam; rw [← hsinh_eq]
  have hfp_rel : (Real.sinh a) ^ 2 * hypScale' (u t) = (-1 : ℝ) * (u t * hypScale (u t) - 1) := by
    unfold hypScale'
    rw [hsinh_sq, mul_div_cancel₀ _ (by linarith [sq_pos_of_pos hsinh_pos, hsinh_sq])]
    ring
  have hfpp_rel : (Real.sinh a) ^ 2 * hypScale'' (u t) =
      (-1 : ℝ) * (hypScale (u t) + 3 * u t * hypScale' (u t)) := by
    unfold hypScale''
    rw [hsinh_sq, mul_div_cancel₀ _ (by linarith [sq_pos_of_pos hsinh_pos, hsinh_sq])]
    ring
  have hup_eq : u' t = -(-1 : ℝ) * Real.sinh a * c := by
    dsimp only [c, R, u']
    rw [lorentzInner_smul_right, lorentzInner_sub_right, lorentzInner_smul_right,
        lorentzInner_comm (deriv α t) (α t), horth_t, mul_zero, zero_sub,
        lorentzInner_comm (deriv α t) x]
    field_simp [hsinh_ne]
  have hkg_α : lorentzInner kg (α t) = 0 := by
    dsimp only [kg]
    rw [lorentzInner_sub_left, lorentzInner_comm (deriv (deriv α) t) (α t), hα_α'', hα_t]
    ring
  have hupp_eq : u'' = -(-1 : ℝ) * (u t + Real.sinh a * rk) := by
    have hrk : rk = (1 / Real.sinh a) * (u'' - u t) := by
      dsimp only [rk, R, u'', u]
      rw [lorentzInner_smul_right, lorentzInner_sub_right, lorentzInner_smul_right,
          hkg_α, mul_zero, zero_sub, lorentzInner_comm kg x]
      dsimp only [kg]
      rw [lorentzInner_sub_right]
      ring
    rw [hrk]; field_simp [hsinh_ne]; ring
  have hxu : lorentzInner x (α t) = -u t := by dsimp only [u]; ring
  have hxu' : lorentzInner x (deriv α t) = -u' t := by dsimp only [u']; ring
  have hxu'' : lorentzInner x (deriv (deriv α) t) = -u'' := by dsimp only [u'']; ring
  have hg_pp : lorentzInner (p t) (p t) = (Real.sinh a) ^ 2 := by
    dsimp only [p]
    rw [lorentzInner_sub_left, lorentzInner_sub_right, lorentzInner_sub_right,
        lorentzInner_smul_left, lorentzInner_smul_right, lorentzInner_smul_right,
        lorentzInner_smul_left, lorentzInner_comm (α t) x, hxu, hα_t, hx]
    linarith [hsinh_sq]
  have hg_p_p1 : lorentzInner (p t) (p' t) = u t * Real.sinh a * c := by
    dsimp only [p, p']
    rw [lorentzInner_sub_left, lorentzInner_sub_right, lorentzInner_sub_right,
        lorentzInner_smul_left, lorentzInner_smul_right, lorentzInner_smul_right,
        lorentzInner_smul_left, lorentzInner_comm (α t) x,
        hxu, hxu', horth_t, hx, hup_eq]
    ring
  have hg_p_p2 :
      lorentzInner (p t) p'' = -(-1 : ℝ) * (Real.sinh a) ^ 2 + u t * Real.sinh a * rk := by
    dsimp only [p, p'']
    rw [lorentzInner_sub_left, lorentzInner_sub_right, lorentzInner_sub_right,
        lorentzInner_smul_left, lorentzInner_smul_right, lorentzInner_smul_right,
        lorentzInner_smul_left, lorentzInner_comm (α t) x,
        hxu, hxu'', hα_α'', hx, hupp_eq]
    linarith [hsinh_sq]
  have hg_p1_p1 : lorentzInner (p' t) (p' t) = 1 - (-1 : ℝ) * (Real.sinh a) ^ 2 * c ^ 2 := by
    dsimp only [p']
    rw [lorentzInner_sub_left, lorentzInner_sub_right, lorentzInner_sub_right,
        lorentzInner_smul_left, lorentzInner_smul_right, lorentzInner_smul_right,
        lorentzInner_smul_left, lorentzInner_comm (deriv α t) x, hxu', hα'_t, hx, hup_eq]
    ring
  have hg_p1_p2 : lorentzInner (p' t) p'' =
      -(-1 : ℝ) * Real.sinh a * c * (u t + Real.sinh a * rk) := by
    dsimp only [p', p'']
    rw [lorentzInner_sub_left, lorentzInner_sub_right, lorentzInner_sub_right,
        lorentzInner_smul_left, lorentzInner_smul_right, lorentzInner_smul_right,
        lorentzInner_smul_left, lorentzInner_comm (deriv α t) x,
        hxu', hxu'', hα'_α'', hx, hup_eq, hupp_eq]
    ring
  have hg_p2_p2 : lorentzInner p'' p'' =
      (-1 : ℝ) + lorentzInner kg kg - (-1 : ℝ) * (u t + Real.sinh a * rk) ^ 2 := by
    have hα''_eq : deriv (deriv α) t = kg + α t := by dsimp only [kg]; abel
    have hα''_sq : lorentzInner (deriv (deriv α) t) (deriv (deriv α) t) =
        -1 + lorentzInner kg kg := by
      rw [hα''_eq, lorentzInner_add_left, lorentzInner_add_right, lorentzInner_add_right,
          lorentzInner_comm (α t) kg, hkg_α, hα_t]
      ring
    dsimp only [p'']
    rw [lorentzInner_sub_left, lorentzInner_sub_right, lorentzInner_sub_right,
        lorentzInner_smul_left, lorentzInner_smul_right, lorentzInner_smul_right,
        lorentzInner_smul_left, lorentzInner_comm (deriv (deriv α) t) x, hxu'', hα''_sq, hx,
        hupp_eq]
    ring
  let A1 := hypScale' (u t) * u' t
  let B1 := hypScale (u t)
  let A2 := hypScale'' (u t) * (u' t) ^ 2 + hypScale' (u t) * u''
  let B2 := 2 * hypScale' (u t) * u' t
  let C2 := hypScale (u t)
  have h11 : lorentzInner (γ' t) (γ' t) =
      A1 ^ 2 * lorentzInner (p t) (p t) + 2 * A1 * B1 * lorentzInner (p t) (p' t) +
        B1 ^ 2 * lorentzInner (p' t) (p' t) := by
    change lorentzInner (A1 • p t + B1 • p' t) (A1 • p t + B1 • p' t) = _
    rw [lorentzInner_add_left, lorentzInner_add_right, lorentzInner_add_right,
        lorentzInner_smul_left, lorentzInner_smul_right, lorentzInner_smul_left,
        lorentzInner_smul_right, lorentzInner_smul_left, lorentzInner_smul_right,
        lorentzInner_smul_left, lorentzInner_smul_right, lorentzInner_comm (p' t) (p t)]
    ring
  have h12 : lorentzInner (γ' t) γ'' =
      A1 * A2 * lorentzInner (p t) (p t) +
        (A1 * B2 + B1 * A2) * lorentzInner (p t) (p' t) +
        A1 * C2 * lorentzInner (p t) p'' +
        B1 * B2 * lorentzInner (p' t) (p' t) +
        B1 * C2 * lorentzInner (p' t) p'' := by
    change lorentzInner (A1 • p t + B1 • p' t) (A2 • p t + B2 • p' t + C2 • p'') = _
    rw [lorentzInner_add_left, lorentzInner_add_right, lorentzInner_add_right,
        lorentzInner_add_right, lorentzInner_add_right,
        lorentzInner_smul_left, lorentzInner_smul_right, lorentzInner_smul_left,
        lorentzInner_smul_right, lorentzInner_smul_left, lorentzInner_smul_right,
        lorentzInner_smul_left, lorentzInner_smul_right, lorentzInner_smul_left,
        lorentzInner_smul_right, lorentzInner_smul_left, lorentzInner_smul_right,
        lorentzInner_comm (p' t) (p t)]
    ring
  have h22 : lorentzInner γ'' γ'' =
      A2 ^ 2 * lorentzInner (p t) (p t) + B2 ^ 2 * lorentzInner (p' t) (p' t) +
        C2 ^ 2 * lorentzInner p'' p'' + 2 * A2 * B2 * lorentzInner (p t) (p' t) +
        2 * A2 * C2 * lorentzInner (p t) p'' + 2 * B2 * C2 * lorentzInner (p' t) p'' := by
    change lorentzInner (A2 • p t + B2 • p' t + C2 • p'') (A2 • p t + B2 • p' t + C2 • p'') = _
    rw [lorentzInner_add_left, lorentzInner_add_left, lorentzInner_add_right,
        lorentzInner_add_right, lorentzInner_add_right, lorentzInner_add_right,
        lorentzInner_add_right, lorentzInner_add_right,
        lorentzInner_smul_left, lorentzInner_smul_right, lorentzInner_smul_left,
        lorentzInner_smul_right, lorentzInner_smul_left, lorentzInner_smul_right,
        lorentzInner_smul_left, lorentzInner_smul_right, lorentzInner_smul_left,
        lorentzInner_smul_right, lorentzInner_smul_left, lorentzInner_smul_right,
        lorentzInner_smul_left, lorentzInner_smul_right, lorentzInner_smul_left,
        lorentzInner_smul_right, lorentzInner_smul_left, lorentzInner_smul_right,
        lorentzInner_comm (p' t) (p t), lorentzInner_comm p'' (p t),
        lorentzInner_comm p'' (p' t)]
    ring
  have halg := unified_curv_algebra (ε := -1) (a := a) (u := u t) (φ := Real.sinh a)
    (c := c) (rk := rk) (kg2 := lorentzInner kg kg)
    (f := hypScale (u t)) (fp := hypScale' (u t)) (fpp := hypScale'' (u t))
    (by norm_num) hsinh_ne (by linarith [hsinh_sq]) hf_eq hfp_rel hfpp_rel
  dsimp only at halg
  have h11' : lorentzInner (deriv γ t) (deriv γ t) = c ^ 2 + (hypLam a) ^ 2 * (1 - c ^ 2) := by
    rw [hderiv_γ_t, h11, hg_pp, hg_p_p1, hg_p1_p1]
    dsimp only [A1, B1]; rw [hup_eq, halg.1, hf_eq]
  refine ⟨h11', ?_⟩
  unfold curvatureSq curvSqFormula
  dsimp only
  have hnum : lorentzInner (deriv γ t) (deriv γ t) *
      lorentzInner (deriv (deriv γ) t) (deriv (deriv γ) t) -
      lorentzInner (deriv γ t) (deriv (deriv γ) t) ^ 2 =
      (hypLam a) ^ 2 * (c ^ 2 + (hypLam a) ^ 2 * (1 - c ^ 2)) * lorentzInner kg kg +
        (hypLam a) ^ 2 * (1 - (hypLam a) ^ 2) * rk ^ 2 -
        2 * hypLam a *
          (2 * hypLamDeriv a * c ^ 2 + hypLam a * hypMu a * (1 - c ^ 2)) * rk +
        (1 - c ^ 2) *
          (2 * hypLamDeriv a * c ^ 2 + hypLam a * hypMu a * (1 - c ^ 2)) ^ 2 := by
    rw [hderiv_γ_t, hderiv2_γ_t, h11, h12, h22,
        hg_pp, hg_p_p1, hg_p_p2, hg_p1_p1, hg_p1_p2, hg_p2_p2]
    dsimp only [A1, B1, A2, B2, C2]
    rw [hup_eq, hupp_eq, hf_eq]
    have h2 := halg.2
    rw [hf_eq] at h2
    unfold hypLamDeriv hypMu
    rw [hcosh_a]
    exact h2
  rw [hnum, h11']

/-! ### Section 4: 2D and Geodesic Specialization Identities -/

private lemma lam_pos_Lam_pos {lam β : ℝ} (hlam : 0 < lam) :
    0 < (Real.cos β) ^ 2 + lam ^ 2 * (Real.sin β) ^ 2 := by
  have hsc := Real.sin_sq_add_cos_sq β
  have h1 : 0 ≤ (Real.cos β) ^ 2 := sq_nonneg _
  by_cases hs : Real.sin β = 0
  · rw [hs] at hsc ⊢; nlinarith
  · have : 0 < lam ^ 2 * (Real.sin β) ^ 2 := mul_pos (sq_pos_of_pos hlam) (sq_pos_of_ne_zero hs)
    linarith

private lemma spec_identities_2D :
    (∀ a β κg : ℝ, 0 < a → a < Real.pi →
      (sphereSignedCurv2D a β κg) ^ 2 =
        curvSqFormula (sphereLam a) (sphereLamDeriv a) (sphereMu a)
          (Real.cos β) (-κg * Real.sin β) (κg ^ 2) ∧
      (sphereGeodCurv a β) ^ 2 =
        curvSqFormula (sphereLam a) (sphereLamDeriv a) (sphereMu a) (Real.cos β) 0 0) ∧
    (∀ a β κg : ℝ, 0 < a →
      (hypSignedCurv2D a β κg) ^ 2 =
        curvSqFormula (hypLam a) (hypLamDeriv a) (hypMu a)
          (Real.cos β) (-κg * Real.sin β) (κg ^ 2) ∧
      (hypGeodCurv a β) ^ 2 =
        curvSqFormula (hypLam a) (hypLamDeriv a) (hypMu a) (Real.cos β) 0 0) := by
  constructor
  · intro a β κg h0 hpi
    have hlam : 0 < sphereLam a := div_pos h0 (Real.sin_pos_of_pos_of_lt_pi h0 hpi)
    have hLam : 0 < (Real.cos β) ^ 2 + (sphereLam a) ^ 2 * (Real.sin β) ^ 2 :=
      lam_pos_Lam_pos hlam
    have hs2 : 1 - (Real.cos β) ^ 2 = (Real.sin β) ^ 2 := by linarith [Real.sin_sq_add_cos_sq β]
    have hsc : (Real.cos β) ^ 2 = 1 - (Real.sin β) ^ 2 := by linarith [Real.sin_sq_add_cos_sq β]
    constructor
    · unfold sphereSignedCurv2D curvSqFormula
      dsimp only
      rw [div_pow, mul_pow, Real.sq_sqrt hLam.le, hs2]
      have hden : ((Real.cos β) ^ 2 + (sphereLam a) ^ 2 * (Real.sin β) ^ 2) ^ 2 *
          ((Real.cos β) ^ 2 + (sphereLam a) ^ 2 * (Real.sin β) ^ 2) =
          ((Real.cos β) ^ 2 + (sphereLam a) ^ 2 * (Real.sin β) ^ 2) ^ 3 := by ring
      rw [hden]
      congr 1; rw [hsc]; ring
    · unfold sphereGeodCurv curvSqFormula
      dsimp only
      rw [div_pow, mul_pow, mul_pow, sq_abs, Real.sq_sqrt hLam.le, hs2]
      have hden : ((Real.cos β) ^ 2 + (sphereLam a) ^ 2 * (Real.sin β) ^ 2) ^ 2 *
          ((Real.cos β) ^ 2 + (sphereLam a) ^ 2 * (Real.sin β) ^ 2) =
          ((Real.cos β) ^ 2 + (sphereLam a) ^ 2 * (Real.sin β) ^ 2) ^ 3 := by ring
      rw [hden]
      congr 1; ring
  · intro a β κg h0
    have hlam : 0 < hypLam a := div_pos h0 (Real.sinh_pos_iff.mpr h0)
    have hLam : 0 < (Real.cos β) ^ 2 + (hypLam a) ^ 2 * (Real.sin β) ^ 2 :=
      lam_pos_Lam_pos hlam
    have hs2 : 1 - (Real.cos β) ^ 2 = (Real.sin β) ^ 2 := by linarith [Real.sin_sq_add_cos_sq β]
    have hsc : (Real.cos β) ^ 2 = 1 - (Real.sin β) ^ 2 := by linarith [Real.sin_sq_add_cos_sq β]
    constructor
    · unfold hypSignedCurv2D curvSqFormula
      dsimp only
      rw [div_pow, mul_pow, Real.sq_sqrt hLam.le, hs2]
      have hden : ((Real.cos β) ^ 2 + (hypLam a) ^ 2 * (Real.sin β) ^ 2) ^ 2 *
          ((Real.cos β) ^ 2 + (hypLam a) ^ 2 * (Real.sin β) ^ 2) =
          ((Real.cos β) ^ 2 + (hypLam a) ^ 2 * (Real.sin β) ^ 2) ^ 3 := by ring
      rw [hden]
      congr 1; rw [hsc]; ring
    · unfold hypGeodCurv curvSqFormula
      dsimp only
      rw [div_pow, mul_pow, mul_pow, sq_abs, Real.sq_sqrt hLam.le, hs2]
      have hden : ((Real.cos β) ^ 2 + (hypLam a) ^ 2 * (Real.sin β) ^ 2) ^ 2 *
          ((Real.cos β) ^ 2 + (hypLam a) ^ 2 * (Real.sin β) ^ 2) =
          ((Real.cos β) ^ 2 + (hypLam a) ^ 2 * (Real.sin β) ^ 2) ^ 3 := by ring
      rw [hden]
      congr 1; ring

/-! ### Section 5: Geodesic Curvature Monotonicity & Bifurcation (`S^n` and `H^n`) -/

private lemma sin_sub_mul_cos_pos {a : ℝ} (h0 : 0 < a) (hpi : a < Real.pi) :
    0 < Real.sin a - a * Real.cos a := by
  have hd : ∀ x : ℝ,
      HasDerivAt (fun y => Real.sin y - y * Real.cos y) (x * Real.sin x) x := fun x => by
    have h := (Real.hasDerivAt_sin x).fun_sub ((hasDerivAt_id' x).fun_mul (Real.hasDerivAt_cos x))
    refine h.congr_deriv ?_; ring
  have hcont : ContinuousOn (fun y => Real.sin y - y * Real.cos y) (Set.Icc 0 a) := by fun_prop
  have hmono : StrictMonoOn (fun y => Real.sin y - y * Real.cos y) (Set.Icc 0 a) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 a) hcont fun x hx => ?_
    rw [interior_Icc] at hx
    rw [(hd x).deriv]
    exact mul_pos hx.1 (Real.sin_pos_of_pos_of_lt_pi hx.1 (lt_trans hx.2 hpi))
  have := hmono (Set.left_mem_Icc.mpr h0.le) (Set.right_mem_Icc.mpr h0.le) h0
  simpa using this

private lemma sub_sin_mul_cos_pos {a : ℝ} (h0 : 0 < a) (hpi : a < Real.pi) :
    0 < a - Real.sin a * Real.cos a := by
  have hd : ∀ x : ℝ,
      HasDerivAt (fun y => y - Real.sin y * Real.cos y) (2 * (Real.sin x) ^ 2) x := fun x => by
    have h := (hasDerivAt_id' x).fun_sub ((Real.hasDerivAt_sin x).fun_mul (Real.hasDerivAt_cos x))
    refine h.congr_deriv ?_
    nlinarith [Real.sin_sq_add_cos_sq x]
  have hcont : ContinuousOn (fun y => y - Real.sin y * Real.cos y) (Set.Icc 0 a) := by fun_prop
  have hmono : StrictMonoOn (fun y => y - Real.sin y * Real.cos y) (Set.Icc 0 a) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 a) hcont fun x hx => ?_
    rw [interior_Icc] at hx
    rw [(hd x).deriv]
    have hs := Real.sin_pos_of_pos_of_lt_pi hx.1 (lt_trans hx.2 hpi)
    positivity
  have := hmono (Set.left_mem_Icc.mpr h0.le) (Set.right_mem_Icc.mpr h0.le) h0
  simpa using this

private lemma mul_cosh_sub_sinh_pos {a : ℝ} (h0 : 0 < a) :
    0 < a * Real.cosh a - Real.sinh a := by
  have hd : ∀ x : ℝ,
      HasDerivAt (fun y => y * Real.cosh y - Real.sinh y) (x * Real.sinh x) x := fun x => by
    have h := ((hasDerivAt_id' x).fun_mul (Real.hasDerivAt_cosh x)).fun_sub (Real.hasDerivAt_sinh x)
    refine h.congr_deriv ?_; ring
  have hcont : ContinuousOn (fun y => y * Real.cosh y - Real.sinh y) (Set.Icc 0 a) := by fun_prop
  have hmono : StrictMonoOn (fun y => y * Real.cosh y - Real.sinh y) (Set.Icc 0 a) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 a) hcont fun x hx => ?_
    rw [interior_Icc] at hx
    rw [(hd x).deriv]
    exact mul_pos hx.1 (Real.sinh_pos_iff.mpr hx.1)
  have := hmono (Set.left_mem_Icc.mpr h0.le) (Set.right_mem_Icc.mpr h0.le) h0
  simpa using this

private lemma sinh_mul_cosh_sub_pos {a : ℝ} (h0 : 0 < a) :
    0 < Real.sinh a * Real.cosh a - a := by
  have hd : ∀ x : ℝ,
      HasDerivAt (fun y => Real.sinh y * Real.cosh y - y) (2 * (Real.sinh x) ^ 2) x := fun x => by
    have h := ((Real.hasDerivAt_sinh x).fun_mul (Real.hasDerivAt_cosh x)).fun_sub (hasDerivAt_id' x)
    refine h.congr_deriv ?_
    nlinarith [Real.cosh_sq_sub_sinh_sq x]
  have hcont : ContinuousOn (fun y => Real.sinh y * Real.cosh y - y) (Set.Icc 0 a) := by fun_prop
  have hmono : StrictMonoOn (fun y => Real.sinh y * Real.cosh y - y) (Set.Icc 0 a) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 a) hcont fun x hx => ?_
    rw [interior_Icc] at hx
    rw [(hd x).deriv]
    have hs := Real.sinh_pos_iff.mpr hx.1
    positivity
  have := hmono (Set.left_mem_Icc.mpr h0.le) (Set.right_mem_Icc.mpr h0.le) h0
  simpa using this

private lemma sinh_gt_cubic {a : ℝ} (h0 : 0 < a) :
    a + a ^ 3 / 6 < Real.sinh a := by
  have h1 : ∀ x : ℝ, 0 < x → x < Real.sinh x := by
    intro x hx
    have hmono : StrictMonoOn (fun y => Real.sinh y - y) (Set.Icc 0 x) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc 0 x) (by fun_prop) fun y hy => ?_
      rw [interior_Icc] at hy
      rw [((Real.hasDerivAt_sinh y).fun_sub (hasDerivAt_id' y)).deriv]
      have hsq := Real.cosh_sq_sub_sinh_sq y
      have hch : 0 < Real.cosh y := Real.cosh_pos y
      have hsh : 0 < Real.sinh y := Real.sinh_pos_iff.mpr hy.1
      nlinarith
    have := hmono (Set.left_mem_Icc.mpr hx.le) (Set.right_mem_Icc.mpr hx.le) hx
    simp only [Real.sinh_zero, sub_self, sub_pos] at this
    exact this
  have h2 : ∀ x : ℝ, 0 < x → 1 + x ^ 2 / 2 < Real.cosh x := by
    intro x hx
    have hmono : StrictMonoOn (fun y => Real.cosh y - 1 - y ^ 2 / 2) (Set.Icc 0 x) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc 0 x) (by fun_prop) fun y hy => ?_
      rw [interior_Icc] at hy
      have hd : HasDerivAt (fun z => Real.cosh z - 1 - z ^ 2 / 2) (Real.sinh y - y) y := by
        have := ((Real.hasDerivAt_cosh y).sub_const 1).fun_sub ((hasDerivAt_pow 2 y).div_const 2)
        refine this.congr_deriv ?_; ring
      rw [hd.deriv]; linarith [h1 y hy.1]
    have := hmono (Set.left_mem_Icc.mpr hx.le) (Set.right_mem_Icc.mpr hx.le) hx
    have h0v : Real.cosh 0 - 1 - (0 : ℝ) ^ 2 / 2 = 0 := by norm_num
    dsimp only at this
    linarith [this, h0v]
  have hmono : StrictMonoOn (fun y => Real.sinh y - y - y ^ 3 / 6) (Set.Icc 0 a) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 a) (by fun_prop) fun y hy => ?_
    rw [interior_Icc] at hy
    have hd : HasDerivAt (fun z => Real.sinh z - z - z ^ 3 / 6)
        (Real.cosh y - 1 - y ^ 2 / 2) y := by
      have := ((Real.hasDerivAt_sinh y).fun_sub (hasDerivAt_id' y)).fun_sub
        ((hasDerivAt_pow 3 y).div_const 6)
      refine this.congr_deriv ?_; ring
    rw [hd.deriv]; linarith [h2 y hy.1]
  have := hmono (Set.left_mem_Icc.mpr h0.le) (Set.right_mem_Icc.mpr h0.le) h0
  simp at this; linarith

private lemma continuous_tanh_aux : Continuous Real.tanh := by
  have heq : Real.tanh = fun z => Real.sinh z / Real.cosh z := by
    funext z; exact Real.tanh_eq_sinh_div_cosh z
  rw [heq]
  exact Real.continuous_sinh.div Real.continuous_cosh fun z => (Real.cosh_pos z).ne'

private lemma hasDerivAt_tanh_aux (y : ℝ) :
    HasDerivAt Real.tanh (1 / (Real.cosh y) ^ 2) y := by
  have heq : Real.tanh = fun z => Real.sinh z / Real.cosh z := by
    funext z; exact Real.tanh_eq_sinh_div_cosh z
  rw [heq]
  have h := (Real.hasDerivAt_sinh y).fun_div (Real.hasDerivAt_cosh y) (Real.cosh_pos y).ne'
  refine h.congr_deriv ?_
  have hsq := Real.cosh_sq_sub_sinh_sq y
  field_simp [(Real.cosh_pos y).ne']; linarith

private lemma tanh_gt_cubic {a : ℝ} (h0 : 0 < a) :
    a - a ^ 3 / 3 < Real.tanh a := by
  have htanh_lt : ∀ x : ℝ, 0 < x → Real.tanh x < x := by
    intro x hx
    have hmono : StrictMonoOn (fun y => y - Real.tanh y) (Set.Icc 0 x) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc 0 x)
        (continuous_id.sub continuous_tanh_aux).continuousOn fun y hy => ?_
      rw [interior_Icc] at hy
      rw [((hasDerivAt_id' y).fun_sub (hasDerivAt_tanh_aux y)).deriv]
      have hsq := Real.cosh_sq_sub_sinh_sq y
      have hsh : 0 < Real.sinh y := Real.sinh_pos_iff.mpr hy.1
      have hch : 0 < Real.cosh y := Real.cosh_pos y
      rw [sub_pos, div_lt_one (sq_pos_of_pos hch)]
      nlinarith
    have := hmono (Set.left_mem_Icc.mpr hx.le) (Set.right_mem_Icc.mpr hx.le) hx
    have h0v : (0 : ℝ) - Real.tanh 0 = 0 := by simp
    dsimp only at this
    linarith [this, h0v]
  have hmono : StrictMonoOn (fun y => Real.tanh y - y + y ^ 3 / 3) (Set.Icc 0 a) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 a)
      ((continuous_tanh_aux.sub continuous_id).add
        ((continuous_pow 3).div_const 3)).continuousOn fun y hy => ?_
    rw [interior_Icc] at hy
    have hd_tanh : HasDerivAt Real.tanh (1 - (Real.tanh y) ^ 2) y := by
      refine (hasDerivAt_tanh_aux y).congr_deriv ?_
      rw [Real.tanh_eq_sinh_div_cosh]
      have hsq := Real.cosh_sq_sub_sinh_sq y
      field_simp [(Real.cosh_pos y).ne']; linarith
    have hd : HasDerivAt (fun z => Real.tanh z - z + z ^ 3 / 3)
        (y ^ 2 - (Real.tanh y) ^ 2) y := by
      have := (hd_tanh.fun_sub (hasDerivAt_id' y)).fun_add ((hasDerivAt_pow 3 y).div_const 3)
      refine this.congr_deriv ?_; ring
    rw [hd.deriv]
    have hlt := htanh_lt y hy.1
    have hpos : 0 < Real.tanh y := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_pos (Real.sinh_pos_iff.mpr hy.1) (Real.cosh_pos y)
    nlinarith
  have := hmono (Set.left_mem_Icc.mpr h0.le) (Set.right_mem_Icc.mpr h0.le) h0
  simp at this; linarith

private lemma hyp_crit_pos {a : ℝ} (h0 : 0 < a) :
    0 < 3 * (Real.sinh a) ^ 2 * Real.cosh a + a * Real.sinh a - 4 * a ^ 2 * Real.cosh a := by
  have hsh := sinh_gt_cubic h0
  have hth := tanh_gt_cubic h0
  have hch : 0 < Real.cosh a := Real.cosh_pos a
  have h1 : 3 * (a + a ^ 3 / 6) ^ 2 < 3 * (Real.sinh a) ^ 2 := by
    have : 0 < a + a ^ 3 / 6 := by positivity
    nlinarith
  have h2 : a * (a - a ^ 3 / 3) < a * Real.tanh a := by nlinarith
  have h3 : 4 * a ^ 2 < 3 * (Real.sinh a) ^ 2 + a * Real.tanh a := by
    have : 4 * a ^ 2 < 3 * (a + a ^ 3 / 6) ^ 2 + a * (a - a ^ 3 / 3) := by
      have : 0 < a ^ 4 := by positivity
      have : 0 < a ^ 6 := by positivity
      nlinarith
    linarith
  have h4 := mul_lt_mul_of_pos_right h3 hch
  have hth_eq : Real.tanh a * Real.cosh a = Real.sinh a := by
    rw [Real.tanh_eq_sinh_div_cosh, div_mul_cancel₀ _ hch.ne']
  nlinarith [hth_eq]

private noncomputable def geodProfile (lam A B s : ℝ) : ℝ :=
  let Lam := 1 + (lam ^ 2 - 1) * s ^ 2
  s * (A * (1 - s ^ 2) + B * s ^ 2) / (Lam * Real.sqrt Lam)

private lemma geodProfile_lam_pos {lam s : ℝ} (hlam : 0 < lam) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    0 < 1 + (lam ^ 2 - 1) * s ^ 2 := by
  have : 1 + (lam ^ 2 - 1) * s ^ 2 = (1 - s ^ 2) + lam ^ 2 * s ^ 2 := by ring
  rw [this]
  have h1 : 0 ≤ 1 - s ^ 2 := by nlinarith
  by_cases hs : s = 0
  · subst hs; norm_num
  · have h2 : 0 < lam ^ 2 * s ^ 2 := mul_pos (sq_pos_of_pos hlam) (sq_pos_of_ne_zero hs)
    linarith

private lemma continuousOn_geodProfile {lam A B : ℝ} (hlam : 0 < lam) :
    ContinuousOn (geodProfile lam A B) (Set.Icc 0 1) := by
  unfold geodProfile
  refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
  intro s hs
  have hL := geodProfile_lam_pos hlam hs.1 hs.2
  exact (mul_pos hL (Real.sqrt_pos.mpr hL)).ne'

private lemma hasDerivAt_geodProfile {lam A B s : ℝ} (hlam : 0 < lam)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    let Lam := 1 + (lam ^ 2 - 1) * s ^ 2
    HasDerivAt (geodProfile lam A B)
      (((1 - s ^ 2) * A + s ^ 2 * (3 * B - 2 * A * lam ^ 2)) / (Lam ^ 2 * Real.sqrt Lam)) s := by
  intro Lam
  have hLam_pos : 0 < 1 + (lam ^ 2 - 1) * s ^ 2 := geodProfile_lam_pos hlam hs0 hs1
  have hrt_pos : 0 < Real.sqrt (1 + (lam ^ 2 - 1) * s ^ 2) := Real.sqrt_pos.mpr hLam_pos
  have hsq : Real.sqrt (1 + (lam ^ 2 - 1) * s ^ 2) ^ 2 = 1 + (lam ^ 2 - 1) * s ^ 2 :=
    Real.sq_sqrt hLam_pos.le
  have hLam_d : HasDerivAt (fun x : ℝ => 1 + (lam ^ 2 - 1) * x ^ 2)
      (2 * (lam ^ 2 - 1) * s) s := by
    have := (hasDerivAt_const s (1 : ℝ)).fun_add ((hasDerivAt_pow 2 s).const_mul (lam ^ 2 - 1))
    refine this.congr_deriv ?_; ring
  have hrt_d : HasDerivAt (fun x : ℝ => Real.sqrt (1 + (lam ^ 2 - 1) * x ^ 2))
      (2 * (lam ^ 2 - 1) * s / (2 * Real.sqrt (1 + (lam ^ 2 - 1) * s ^ 2))) s :=
    hLam_d.sqrt hLam_pos.ne'
  have hden_d : HasDerivAt
      (fun x : ℝ => (1 + (lam ^ 2 - 1) * x ^ 2) * Real.sqrt (1 + (lam ^ 2 - 1) * x ^ 2))
      (3 * (lam ^ 2 - 1) * s * Real.sqrt (1 + (lam ^ 2 - 1) * s ^ 2)) s := by
    have := hLam_d.fun_mul hrt_d
    refine this.congr_deriv ?_
    field_simp [hrt_pos.ne']
    rw [hsq]; ring
  have hnum_d : HasDerivAt (fun x : ℝ => x * (A * (1 - x ^ 2) + B * x ^ 2))
      (A + 3 * (B - A) * s ^ 2) s := by
    have hq : HasDerivAt (fun x : ℝ => A * (1 - x ^ 2) + B * x ^ 2)
        (2 * (B - A) * s) s := by
      have h1 := ((hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_pow 2 s)).const_mul A
      have h2 := (hasDerivAt_pow 2 s).const_mul B
      refine (h1.fun_add h2).congr_deriv ?_; ring
    have := (hasDerivAt_id' s).fun_mul hq
    refine this.congr_deriv ?_; ring
  have hq := hnum_d.fun_div hden_d (mul_pos hLam_pos hrt_pos).ne'
  refine hq.congr_deriv ?_
  dsimp only [Lam]
  field_simp [hLam_pos.ne', hrt_pos.ne']
  ring

private lemma sphereGeodCurv_eq_profile (a β : ℝ) :
    sphereGeodCurv a β =
      geodProfile (sphereLam a) (2 * sphereLamDeriv a) (sphereLam a * sphereMu a) |Real.sin β| := by
  unfold sphereGeodCurv geodProfile
  dsimp only
  have hc2 : (Real.cos β) ^ 2 = 1 - |Real.sin β| ^ 2 := by
    rw [sq_abs]; linarith [Real.sin_sq_add_cos_sq β]
  have hs2 : (Real.sin β) ^ 2 = |Real.sin β| ^ 2 := (sq_abs _).symm
  rw [hc2, hs2]
  have hL : 1 - |Real.sin β| ^ 2 + (sphereLam a) ^ 2 * |Real.sin β| ^ 2 =
      1 + ((sphereLam a) ^ 2 - 1) * |Real.sin β| ^ 2 := by ring
  rw [hL]

private lemma hypGeodCurv_eq_profile (a β : ℝ) :
    hypGeodCurv a β =
      geodProfile (hypLam a) (-(2 * hypLamDeriv a)) (-(hypLam a * hypMu a)) |Real.sin β| := by
  unfold hypGeodCurv geodProfile
  dsimp only
  have hc2 : (Real.cos β) ^ 2 = 1 - |Real.sin β| ^ 2 := by
    rw [sq_abs]; linarith [Real.sin_sq_add_cos_sq β]
  have hs2 : (Real.sin β) ^ 2 = |Real.sin β| ^ 2 := (sq_abs _).symm
  rw [hc2, hs2]
  have hL : 1 - |Real.sin β| ^ 2 + (hypLam a) ^ 2 * |Real.sin β| ^ 2 =
      1 + ((hypLam a) ^ 2 - 1) * |Real.sin β| ^ 2 := by ring
  rw [hL]

private lemma hyp_geod_max (a : ℝ) (ha : 0 < a) (β : ℝ) :
    hypGeodCurv a β ≤ hypGeodCurv a (Real.pi / 2) ∧
      (|Real.sin β| < 1 → hypGeodCurv a β < hypGeodCurv a (Real.pi / 2)) := by
  have hsh : 0 < Real.sinh a := Real.sinh_pos_iff.mpr ha
  have hlam : 0 < hypLam a := div_pos ha hsh
  have hA : 0 < -(2 * hypLamDeriv a) := by
    unfold hypLamDeriv
    have h1 := mul_cosh_sub_sinh_pos ha
    have h2 : -(2 * ((Real.sinh a - a * Real.cosh a) / (Real.sinh a) ^ 2)) =
        2 * (a * Real.cosh a - Real.sinh a) / (Real.sinh a) ^ 2 := by ring
    rw [h2]; positivity
  have hD : 0 < 3 * (-(hypLam a * hypMu a)) - 2 * (-(2 * hypLamDeriv a)) * (hypLam a) ^ 2 := by
    unfold hypLam hypLamDeriv hypMu
    have hcrit := hyp_crit_pos ha
    have heq : 3 * -(a / Real.sinh a * ((a - Real.sinh a * Real.cosh a) / (Real.sinh a) ^ 2)) -
        2 * -(2 * ((Real.sinh a - a * Real.cosh a) / (Real.sinh a) ^ 2)) *
          (a / Real.sinh a) ^ 2 =
        a * (3 * (Real.sinh a) ^ 2 * Real.cosh a + a * Real.sinh a -
          4 * a ^ 2 * Real.cosh a) / (Real.sinh a) ^ 4 := by
      field_simp [hsh.ne']; ring
    rw [heq]; positivity
  have hmono : StrictMonoOn
      (geodProfile (hypLam a) (-(2 * hypLamDeriv a)) (-(hypLam a * hypMu a))) (Set.Icc 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) (continuousOn_geodProfile hlam) fun s hs => ?_
    rw [interior_Icc] at hs
    rw [(hasDerivAt_geodProfile hlam hs.1.le hs.2.le).deriv]
    have hL := geodProfile_lam_pos hlam hs.1.le hs.2.le
    have hnum : 0 < (1 - s ^ 2) * -(2 * hypLamDeriv a) +
        s ^ 2 * (3 * -(hypLam a * hypMu a) - 2 * -(2 * hypLamDeriv a) * (hypLam a) ^ 2) := by
      have h1 : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
      have h2 : 0 ≤ s ^ 2 := sq_nonneg s
      nlinarith
    exact div_pos hnum (mul_pos (sq_pos_of_pos hL) (Real.sqrt_pos.mpr hL))
  rw [hypGeodCurv_eq_profile a β, hypGeodCurv_eq_profile a (Real.pi / 2)]
  have hpi2 : |Real.sin (Real.pi / 2)| = 1 := by simp [Real.sin_pi_div_two]
  rw [hpi2]
  have hs0 : 0 ≤ |Real.sin β| := abs_nonneg _
  have hs1 : |Real.sin β| ≤ 1 := Real.abs_sin_le_one β
  constructor
  · exact hmono.monotoneOn ⟨hs0, hs1⟩ ⟨zero_le_one, le_rfl⟩ hs1
  · intro hlt
    exact hmono ⟨hs0, hs1⟩ ⟨zero_le_one, le_rfl⟩ hlt

/-! ### Section 6: Exact Critical Distance `aStar` and Phase Transition on `S^n` -/

private noncomputable def gCrit (a : ℝ) : ℝ :=
  4 * a ^ 2 * Real.cos a - a * Real.sin a - 3 * (Real.sin a) ^ 2 * Real.cos a

private noncomputable def kCrit (a : ℝ) : ℝ :=
  4 * a ^ 2 - a * Real.tan a - 3 * (Real.sin a) ^ 2

private noncomputable def kCrit' (a : ℝ) : ℝ :=
  8 * a - Real.tan a - a / (Real.cos a) ^ 2 - 6 * Real.sin a * Real.cos a

private noncomputable def wCrit (a : ℝ) : ℝ :=
  6 * (Real.cos a) ^ 2 - 1 - 2 * a / Real.sin (2 * a)

private lemma hasDerivAt_kCrit {a : ℝ} (hcos : Real.cos a ≠ 0) :
    HasDerivAt kCrit (kCrit' a) a := by
  unfold kCrit kCrit'
  have h1 : HasDerivAt (fun x : ℝ => 4 * x ^ 2) (8 * a) a := by
    have := (hasDerivAt_pow 2 a).const_mul 4
    refine this.congr_deriv ?_; ring
  have htan : HasDerivAt Real.tan (1 / (Real.cos a) ^ 2) a := Real.hasDerivAt_tan hcos
  have h2 : HasDerivAt (fun x : ℝ => x * Real.tan x) (Real.tan a + a / (Real.cos a) ^ 2) a := by
    have := (hasDerivAt_id' a).fun_mul htan
    refine this.congr_deriv ?_; ring
  have h3 : HasDerivAt (fun x : ℝ => 3 * (Real.sin x) ^ 2) (6 * Real.sin a * Real.cos a) a := by
    have := ((Real.hasDerivAt_sin a).pow 2).const_mul 3
    refine this.congr_deriv ?_; ring
  refine ((h1.fun_sub h2).fun_sub h3).congr_deriv ?_; ring

private lemma hasDerivAt_kCrit' {a : ℝ} (h0 : 0 < a) (hpi2 : a < Real.pi / 2) :
    HasDerivAt kCrit' (2 * (Real.tan a) ^ 2 * wCrit a) a := by
  unfold kCrit' wCrit
  have hcos : 0 < Real.cos a := Real.cos_pos_of_mem_Ioo ⟨by linarith, hpi2⟩
  have hsin : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have h1 : HasDerivAt (fun x : ℝ => 8 * x) 8 a := by
    simpa using (hasDerivAt_id' a).const_mul 8
  have h2 : HasDerivAt Real.tan (1 / (Real.cos a) ^ 2) a := Real.hasDerivAt_tan hcos.ne'
  have hcos2 : HasDerivAt (fun x : ℝ => (Real.cos x) ^ 2) (-2 * Real.cos a * Real.sin a) a := by
    have := (Real.hasDerivAt_cos a).pow 2
    refine this.congr_deriv ?_; ring
  have h3 : HasDerivAt (fun x : ℝ => x / (Real.cos x) ^ 2)
      ((1 * (Real.cos a) ^ 2 - a * (-2 * Real.cos a * Real.sin a)) / ((Real.cos a) ^ 2) ^ 2) a :=
    (hasDerivAt_id' a).fun_div hcos2 (sq_pos_of_pos hcos).ne'
  have h4 : HasDerivAt (fun x : ℝ => 6 * Real.sin x * Real.cos x)
      (6 * ((Real.cos a) ^ 2 - (Real.sin a) ^ 2)) a := by
    have := ((Real.hasDerivAt_sin a).const_mul 6).fun_mul (Real.hasDerivAt_cos a)
    refine this.congr_deriv ?_; ring
  refine (((h1.fun_sub h2).fun_sub h3).fun_sub h4).congr_deriv ?_
  rw [Real.tan_eq_sin_div_cos, Real.sin_two_mul]
  have hs2 : (Real.sin a) ^ 2 = 1 - (Real.cos a) ^ 2 := by linarith [Real.sin_sq_add_cos_sq a]
  field_simp [hcos.ne', hsin.ne']
  ring_nf
  simp only [hs2]
  ring

private lemma strictAntiOn_wCrit : StrictAntiOn wCrit (Set.Ioo 0 (Real.pi / 2)) := by
  have hcont : ContinuousOn wCrit (Set.Ioo 0 (Real.pi / 2)) := by
    unfold wCrit
    refine ContinuousOn.sub (by fun_prop) ?_
    refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
    intro x hx
    exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2])).ne'
  refine strictAntiOn_of_deriv_neg (convex_Ioo 0 (Real.pi / 2)) hcont fun x hx => ?_
  rw [interior_Ioo] at hx
  have h2x0 : 0 < 2 * x := by linarith [hx.1]
  have h2xpi : 2 * x < Real.pi := by linarith [hx.2]
  have hsin2 : 0 < Real.sin (2 * x) := Real.sin_pos_of_pos_of_lt_pi h2x0 h2xpi
  have hsin : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2])
  have hcos : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1], hx.2⟩
  have h1 : HasDerivAt (fun y : ℝ => 6 * (Real.cos y) ^ 2 - 1)
      (-12 * Real.cos x * Real.sin x) x := by
    have := (((Real.hasDerivAt_cos x).pow 2).const_mul 6).sub_const 1
    refine this.congr_deriv ?_; ring
  have hsin2d : HasDerivAt (fun y : ℝ => Real.sin (2 * y)) (2 * Real.cos (2 * x)) x := by
    have := (Real.hasDerivAt_sin (2 * x)).comp x ((hasDerivAt_id' x).const_mul 2)
    refine this.congr_deriv ?_; ring
  have h2 : HasDerivAt (fun y : ℝ => 2 * y / Real.sin (2 * y))
      (2 * (Real.sin (2 * x) - 2 * x * Real.cos (2 * x)) / (Real.sin (2 * x)) ^ 2) x := by
    have := ((hasDerivAt_id' x).const_mul 2).fun_div hsin2d hsin2.ne'
    refine this.congr_deriv ?_; ring
  have hd : HasDerivAt wCrit
      (-12 * Real.cos x * Real.sin x -
        2 * (Real.sin (2 * x) - 2 * x * Real.cos (2 * x)) / (Real.sin (2 * x)) ^ 2) x :=
    h1.fun_sub h2
  rw [hd.deriv]
  have hp1 : 0 < 12 * Real.cos x * Real.sin x := by positivity
  have hp2 : 0 < 2 * (Real.sin (2 * x) - 2 * x * Real.cos (2 * x)) / (Real.sin (2 * x)) ^ 2 := by
    have := sin_sub_mul_cos_pos h2x0 h2xpi
    positivity
  linarith

private lemma exists_unique_aStar_gCrit :
    ∃ aStar : ℝ, 0 < aStar ∧ aStar < Real.pi / 2 ∧
      gCrit aStar = 0 ∧
      (∀ a : ℝ, 0 < a → a < aStar → 0 < gCrit a) ∧
      (∀ a : ℝ, aStar < a → a < Real.pi → gCrit a < 0) := by
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hcos_pos : ∀ x ∈ Set.Ioo (0 : ℝ) (Real.pi / 2), 0 < Real.cos x :=
    fun x hx => Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1], hx.2⟩
  have hcos_pos_Ico : ∀ x ∈ Set.Ico (0 : ℝ) (Real.pi / 2), 0 < Real.cos x :=
    fun x hx => Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1], hx.2⟩
  have hcont_k : ContinuousOn kCrit (Set.Ico 0 (Real.pi / 2)) := by
    unfold kCrit
    refine ContinuousOn.sub (ContinuousOn.sub (by fun_prop) ?_) (by fun_prop)
    refine ContinuousOn.mul continuousOn_id ?_
    intro x hx
    exact (Real.continuousAt_tan.mpr (hcos_pos_Ico x hx).ne').continuousWithinAt
  have hcont_k' : ContinuousOn kCrit' (Set.Ico 0 (Real.pi / 2)) := by
    unfold kCrit'
    refine ContinuousOn.sub (ContinuousOn.sub (ContinuousOn.sub (by fun_prop) ?_) ?_) (by fun_prop)
    · intro x hx; exact (Real.continuousAt_tan.mpr (hcos_pos_Ico x hx).ne').continuousWithinAt
    · refine ContinuousOn.div continuousOn_id (by fun_prop) ?_
      intro x hx; exact (sq_pos_of_pos (hcos_pos_Ico x hx)).ne'
  have hcont_w : ContinuousOn wCrit (Set.Ioo 0 (Real.pi / 2)) := by
    unfold wCrit
    refine ContinuousOn.sub (by fun_prop) (ContinuousOn.div (by fun_prop) (by fun_prop) ?_)
    intro x hx
    exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2])).ne'
  have hw_pi4 : 0 < wCrit (Real.pi / 4) := by
    unfold wCrit
    rw [Real.cos_pi_div_four, show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    have hsq : (Real.sqrt 2 / 2) ^ 2 = (1 / 2 : ℝ) := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [hsq]; linarith
  have hw_pi3 : wCrit (Real.pi / 3) < 0 := by
    unfold wCrit
    rw [Real.cos_pi_div_three, show 2 * (Real.pi / 3) = Real.pi - Real.pi / 3 by ring,
        Real.sin_pi_sub, Real.sin_pi_div_three]
    have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hs3_lt : Real.sqrt 3 < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hfrac : (1 : ℝ) < (Real.pi - Real.pi / 3) / (Real.sqrt 3 / 2) := by
      rw [one_lt_div (by positivity)]; linarith
    linarith
  have ha2_ex : ∃ a2 ∈ Set.Icc (Real.pi / 4) (Real.pi / 3), wCrit a2 = 0 := by
    have hsub : Set.Icc (Real.pi / 4) (Real.pi / 3) ⊆ Set.Ioo 0 (Real.pi / 2) :=
      fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
    exact intermediate_value_Icc' (by linarith) (hcont_w.mono hsub) ⟨hw_pi3.le, hw_pi4.le⟩
  obtain ⟨a2, ha2_mem, hw_a2⟩ := ha2_ex
  have ha2_pos : 0 < a2 := by linarith [ha2_mem.1]
  have ha2_lt : a2 < Real.pi / 2 := by linarith [ha2_mem.2]
  have hk'_inc : StrictMonoOn kCrit' (Set.Icc 0 a2) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 a2)
      (hcont_k'.mono fun x hx => ⟨hx.1, lt_of_le_of_lt hx.2 ha2_lt⟩) fun x hx => ?_
    rw [interior_Icc] at hx
    rw [(hasDerivAt_kCrit' hx.1 (lt_trans hx.2 ha2_lt)).deriv]
    have htan_pos : 0 < Real.tan x :=
      Real.tan_pos_of_pos_of_lt_pi_div_two hx.1 (lt_trans hx.2 ha2_lt)
    have hw_pos : 0 < wCrit x := by
      rw [← hw_a2]
      exact strictAntiOn_wCrit ⟨hx.1, lt_trans hx.2 ha2_lt⟩ ⟨ha2_pos, ha2_lt⟩ hx.2
    positivity
  have hk'_dec : StrictAntiOn kCrit' (Set.Ico a2 (Real.pi / 2)) := by
    refine strictAntiOn_of_deriv_neg (convex_Ico a2 (Real.pi / 2))
      (hcont_k'.mono fun x hx => ⟨le_trans ha2_pos.le hx.1, hx.2⟩) fun x hx => ?_
    rw [interior_Ico] at hx
    rw [(hasDerivAt_kCrit' (lt_trans ha2_pos hx.1) hx.2).deriv]
    have htan_pos : 0 < Real.tan x :=
      Real.tan_pos_of_pos_of_lt_pi_div_two (lt_trans ha2_pos hx.1) hx.2
    have hw_neg : wCrit x < 0 := by
      rw [← hw_a2]
      exact strictAntiOn_wCrit ⟨ha2_pos, ha2_lt⟩ ⟨lt_trans ha2_pos hx.1, hx.2⟩ hx.1
    have htan2 : 0 < 2 * (Real.tan x) ^ 2 := by positivity
    nlinarith
  have hk'_zero : kCrit' 0 = 0 := by unfold kCrit'; simp
  have hk_zero : kCrit 0 = 0 := by unfold kCrit; simp
  have hk'_pos_Ioc : ∀ x ∈ Set.Ioc 0 a2, 0 < kCrit' x := by
    intro x hx
    rw [← hk'_zero]
    exact hk'_inc (Set.left_mem_Icc.mpr ha2_pos.le) ⟨hx.1.le, hx.2⟩ hx.1
  have hk_inc0 : StrictMonoOn kCrit (Set.Icc 0 a2) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 a2)
      (hcont_k.mono fun x hx => ⟨hx.1, lt_of_le_of_lt hx.2 ha2_lt⟩) fun x hx => ?_
    rw [interior_Icc] at hx
    rw [(hasDerivAt_kCrit (hcos_pos x ⟨hx.1, lt_trans hx.2 ha2_lt⟩).ne').deriv]
    exact hk'_pos_Ioc x ⟨hx.1, hx.2.le⟩
  have hk_a2_pos : 0 < kCrit a2 := by
    rw [← hk_zero]
    exact hk_inc0 (Set.left_mem_Icc.mpr ha2_pos.le) (Set.right_mem_Icc.mpr ha2_pos.le) ha2_pos
  have hg_pi2 : gCrit (Real.pi / 2) < 0 := by
    unfold gCrit; rw [Real.cos_pi_div_two, Real.sin_pi_div_two]; linarith
  have hg_cont : Continuous gCrit := by unfold gCrit; fun_prop
  have ha0_ex : ∃ a0, a2 < a0 ∧ a0 < Real.pi / 2 ∧ kCrit a0 < 0 := by
    have hev : ∀ᶠ x in nhds (Real.pi / 2), gCrit x < 0 :=
      hg_cont.continuousAt.eventually (Iio_mem_nhds hg_pi2)
    rw [Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ, hball⟩ := hev
    let a0 := Real.pi / 2 - min (δ / 2) ((Real.pi / 2 - a2) / 2)
    have hmin_pos : 0 < min (δ / 2) ((Real.pi / 2 - a2) / 2) :=
      lt_min (by linarith) (by linarith)
    have ha0_gt : a2 < a0 := by
      dsimp only [a0]; linarith [min_le_right (δ / 2) ((Real.pi / 2 - a2) / 2)]
    have ha0_lt : a0 < Real.pi / 2 := by dsimp only [a0]; linarith
    have hdist : dist a0 (Real.pi / 2) < δ := by
      rw [Real.dist_eq, abs_of_neg (by linarith)]
      dsimp only [a0]
      linarith [min_le_left (δ / 2) ((Real.pi / 2 - a2) / 2)]
    have hg_neg : gCrit a0 < 0 := hball hdist
    have hca0 : 0 < Real.cos a0 := hcos_pos a0 ⟨lt_trans ha2_pos ha0_gt, ha0_lt⟩
    have hgk : gCrit a0 = Real.cos a0 * kCrit a0 := by
      unfold gCrit kCrit; rw [Real.tan_eq_sin_div_cos]; field_simp [hca0.ne']
    have hk_neg : kCrit a0 < 0 := by nlinarith
    exact ⟨a0, ha0_gt, ha0_lt, hk_neg⟩
  obtain ⟨a0, ha2_lt_a0, ha0_lt_pi2, hk_a0_neg⟩ := ha0_ex
  have hc_mvt : ∃ c ∈ Set.Ioo a2 a0, kCrit' c < 0 := by
    have hmvt := exists_hasDerivAt_eq_slope kCrit kCrit' ha2_lt_a0
      (hcont_k.mono fun x hx => ⟨le_trans ha2_pos.le hx.1, lt_of_le_of_lt hx.2 ha0_lt_pi2⟩)
      (fun x hx =>
        hasDerivAt_kCrit (hcos_pos x ⟨lt_trans ha2_pos hx.1, lt_trans hx.2 ha0_lt_pi2⟩).ne')
    obtain ⟨c, hc, hslope⟩ := hmvt
    refine ⟨c, hc, ?_⟩
    rw [hslope]
    exact div_neg_of_neg_of_pos (by linarith) (by linarith)
  obtain ⟨c, hc_mem, hk'_c_neg⟩ := hc_mvt
  have hk'_a2_pos : 0 < kCrit' a2 := hk'_pos_Ioc a2 ⟨ha2_pos, le_rfl⟩
  have ha1_ex : ∃ a1 ∈ Set.Icc a2 c, kCrit' a1 = 0 := by
    have hsub : Set.Icc a2 c ⊆ Set.Ico 0 (Real.pi / 2) :=
      fun x hx => ⟨le_trans ha2_pos.le hx.1, lt_trans (lt_of_le_of_lt hx.2 hc_mem.2) ha0_lt_pi2⟩
    exact intermediate_value_Icc' hc_mem.1.le (hcont_k'.mono hsub) ⟨hk'_c_neg.le, hk'_a2_pos.le⟩
  obtain ⟨a1, ha1_mem, hk'_a1⟩ := ha1_ex
  have ha1_gt_a2 : a2 < a1 := by
    rcases eq_or_lt_of_le ha1_mem.1 with rfl | h
    · linarith
    · exact h
  have ha1_lt_a0 : a1 < a0 := lt_of_le_of_lt ha1_mem.2 hc_mem.2
  have ha1_pos : 0 < a1 := lt_trans ha2_pos ha1_gt_a2
  have ha1_lt_pi2 : a1 < Real.pi / 2 := lt_trans ha1_lt_a0 ha0_lt_pi2
  have hk_inc1 : StrictMonoOn kCrit (Set.Icc 0 a1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 a1)
      (hcont_k.mono fun x hx => ⟨hx.1, lt_of_le_of_lt hx.2 ha1_lt_pi2⟩) fun x hx => ?_
    rw [interior_Icc] at hx
    rw [(hasDerivAt_kCrit (hcos_pos x ⟨hx.1, lt_trans hx.2 ha1_lt_pi2⟩).ne').deriv]
    by_cases hxa2 : x ≤ a2
    · exact hk'_pos_Ioc x ⟨hx.1, hxa2⟩
    · push Not at hxa2
      rw [← hk'_a1]
      exact hk'_dec ⟨hxa2.le, lt_trans hx.2 ha1_lt_pi2⟩ ⟨ha1_mem.1, ha1_lt_pi2⟩ hx.2
  have hk_dec1 : StrictAntiOn kCrit (Set.Ico a1 (Real.pi / 2)) := by
    refine strictAntiOn_of_deriv_neg (convex_Ico a1 (Real.pi / 2))
      (hcont_k.mono fun x hx => ⟨le_trans ha1_pos.le hx.1, hx.2⟩) fun x hx => ?_
    rw [interior_Ico] at hx
    rw [(hasDerivAt_kCrit (hcos_pos x ⟨lt_trans ha1_pos hx.1, hx.2⟩).ne').deriv]
    rw [← hk'_a1]
    exact hk'_dec ⟨ha1_mem.1, ha1_lt_pi2⟩ ⟨le_trans ha1_mem.1 hx.1.le, hx.2⟩ hx.1
  have hk_a1_pos : 0 < kCrit a1 := by
    rw [← hk_zero]
    exact hk_inc1 (Set.left_mem_Icc.mpr ha1_pos.le) (Set.right_mem_Icc.mpr ha1_pos.le) ha1_pos
  have haStar_ex : ∃ aStar ∈ Set.Icc a1 a0, kCrit aStar = 0 := by
    have hsub : Set.Icc a1 a0 ⊆ Set.Ico 0 (Real.pi / 2) :=
      fun x hx => ⟨le_trans ha1_pos.le hx.1, lt_of_le_of_lt hx.2 ha0_lt_pi2⟩
    exact intermediate_value_Icc' ha1_lt_a0.le (hcont_k.mono hsub) ⟨hk_a0_neg.le, hk_a1_pos.le⟩
  obtain ⟨aStar, haStar_mem, hk_aStar⟩ := haStar_ex
  have ha1_lt_aStar : a1 < aStar := by
    rcases eq_or_lt_of_le haStar_mem.1 with rfl | h
    · linarith
    · exact h
  have haStar_pos : 0 < aStar := lt_trans ha1_pos ha1_lt_aStar
  have haStar_lt_pi2 : aStar < Real.pi / 2 := lt_of_le_of_lt haStar_mem.2 ha0_lt_pi2
  have hgk_eq : ∀ a : ℝ, 0 < a → a < Real.pi / 2 → gCrit a = Real.cos a * kCrit a := by
    intro a h1 h2
    have hc := (hcos_pos a ⟨h1, h2⟩).ne'
    unfold gCrit kCrit; rw [Real.tan_eq_sin_div_cos]; field_simp [hc]
  refine ⟨aStar, haStar_pos, haStar_lt_pi2, ?_, ?_, ?_⟩
  · rw [hgk_eq aStar haStar_pos haStar_lt_pi2, hk_aStar, mul_zero]
  · intro a ha0 ha_lt
    have ha_lt_pi2 : a < Real.pi / 2 := lt_trans ha_lt haStar_lt_pi2
    rw [hgk_eq a ha0 ha_lt_pi2]
    have hca : 0 < Real.cos a := hcos_pos a ⟨ha0, ha_lt_pi2⟩
    have hka : 0 < kCrit a := by
      by_cases hle : a ≤ a1
      · rw [← hk_zero]
        exact hk_inc1 (Set.left_mem_Icc.mpr ha1_pos.le) ⟨ha0.le, hle⟩ ha0
      · push Not at hle
        rw [← hk_aStar]
        exact hk_dec1 ⟨hle.le, ha_lt_pi2⟩ ⟨ha1_lt_aStar.le, haStar_lt_pi2⟩ ha_lt
    exact mul_pos hca hka
  · intro a ha_gt ha_lt_pi
    by_cases hlt : a < Real.pi / 2
    · rw [hgk_eq a (lt_trans haStar_pos ha_gt) hlt]
      have hca : 0 < Real.cos a := hcos_pos a ⟨lt_trans haStar_pos ha_gt, hlt⟩
      have hka : kCrit a < 0 := by
        rw [← hk_aStar]
        exact hk_dec1 ⟨ha1_lt_aStar.le, haStar_lt_pi2⟩
          ⟨le_trans ha1_lt_aStar.le ha_gt.le, hlt⟩ ha_gt
      exact mul_neg_of_pos_of_neg hca hka
    · push Not at hlt
      unfold gCrit
      have hca : Real.cos a ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le hlt (by linarith)
      have hsa : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi (by linarith) ha_lt_pi
      have hs1 : (Real.sin a) ^ 2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq a]
      have hpos_coeff : 0 < 4 * a ^ 2 - 3 * (Real.sin a) ^ 2 := by nlinarith
      have hterm1 : (4 * a ^ 2 - 3 * (Real.sin a) ^ 2) * Real.cos a ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hpos_coeff.le hca
      have hterm2 : 0 < a * Real.sin a := mul_pos (by linarith) hsa
      linarith

private lemma sphere_geod_phase_transition :
    ∃! aStar : ℝ, 0 < aStar ∧ aStar < Real.pi ∧
      (∀ a : ℝ, 0 < a → a ≤ aStar → ∀ β : ℝ,
        sphereGeodCurv a β ≤ sphereGeodCurv a (Real.pi / 2) ∧
          (|Real.sin β| < 1 → sphereGeodCurv a β < sphereGeodCurv a (Real.pi / 2))) ∧
      (∀ a : ℝ, aStar < a → a < Real.pi →
        ∃ βStar : ℝ, 0 < βStar ∧ βStar < Real.pi / 2 ∧
          (∀ β : ℝ, sphereGeodCurv a β ≤ sphereGeodCurv a βStar) ∧
          sphereGeodCurv a (Real.pi / 2) < sphereGeodCurv a βStar) := by
  obtain ⟨aStar, haStar_pos, haStar_lt_pi2, hg_aStar, hg_pos, hg_neg⟩ := exists_unique_aStar_gCrit
  have hD_eq : ∀ a : ℝ, 0 < a → a < Real.pi →
      3 * (sphereLam a * sphereMu a) - 2 * (2 * sphereLamDeriv a) * (sphereLam a) ^ 2 =
        a * gCrit a / (Real.sin a) ^ 4 := by
    intro a h0 hpi
    have hsa : Real.sin a ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi h0 hpi).ne'
    unfold sphereLam sphereLamDeriv sphereMu gCrit
    field_simp [hsa]; ring
  have hA_pos : ∀ a : ℝ, 0 < a → a < Real.pi → 0 < 2 * sphereLamDeriv a := by
    intro a h0 hpi
    unfold sphereLamDeriv
    have h1 := sin_sub_mul_cos_pos h0 hpi
    have hsa := Real.sin_pos_of_pos_of_lt_pi h0 hpi
    positivity
  refine ⟨aStar, ⟨haStar_pos, by linarith, ?_, ?_⟩, ?_⟩
  · intro a h0 hle β
    have hpi : a < Real.pi := by linarith
    have hsa : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi h0 hpi
    have hlam : 0 < sphereLam a := div_pos h0 hsa
    have hA := hA_pos a h0 hpi
    have hg_nn : 0 ≤ gCrit a := by
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact hg_aStar.ge
      · exact (hg_pos a h0 hlt).le
    have hD_nn : 0 ≤ 3 * (sphereLam a * sphereMu a) -
        2 * (2 * sphereLamDeriv a) * (sphereLam a) ^ 2 := by
      rw [hD_eq a h0 hpi]; positivity
    have hmono : StrictMonoOn
        (geodProfile (sphereLam a) (2 * sphereLamDeriv a) (sphereLam a * sphereMu a))
        (Set.Icc 0 1) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc 0 1)
        (continuousOn_geodProfile hlam) fun s hs => ?_
      rw [interior_Icc] at hs
      rw [(hasDerivAt_geodProfile hlam hs.1.le hs.2.le).deriv]
      have hL := geodProfile_lam_pos hlam hs.1.le hs.2.le
      have h1 : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
      have h2 : 0 ≤ s ^ 2 := sq_nonneg s
      have hnum : 0 < (1 - s ^ 2) * (2 * sphereLamDeriv a) +
          s ^ 2 * (3 * (sphereLam a * sphereMu a) -
            2 * (2 * sphereLamDeriv a) * (sphereLam a) ^ 2) := by nlinarith
      exact div_pos hnum (mul_pos (sq_pos_of_pos hL) (Real.sqrt_pos.mpr hL))
    rw [sphereGeodCurv_eq_profile a β, sphereGeodCurv_eq_profile a (Real.pi / 2)]
    have hpi2 : |Real.sin (Real.pi / 2)| = 1 := by simp [Real.sin_pi_div_two]
    rw [hpi2]
    have hs0 : 0 ≤ |Real.sin β| := abs_nonneg _
    have hs1 : |Real.sin β| ≤ 1 := Real.abs_sin_le_one β
    exact ⟨hmono.monotoneOn ⟨hs0, hs1⟩ ⟨zero_le_one, le_rfl⟩ hs1,
           fun hlt => hmono ⟨hs0, hs1⟩ ⟨zero_le_one, le_rfl⟩ hlt⟩
  · intro a hgt hpi
    have h0 : 0 < a := lt_trans haStar_pos hgt
    have hsa : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi h0 hpi
    have hlam : 0 < sphereLam a := div_pos h0 hsa
    let A := 2 * sphereLamDeriv a
    let B := sphereLam a * sphereMu a
    let D := 3 * B - 2 * A * (sphereLam a) ^ 2
    have hA : 0 < A := hA_pos a h0 hpi
    have hD : D < 0 := by
      dsimp only [D, A, B]
      rw [hD_eq a h0 hpi]
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h0 (hg_neg a hgt hpi)) (by positivity)
    have hAD : 0 < A - D := by linarith
    let sStar := Real.sqrt (A / (A - D))
    have hsStar_sq : sStar ^ 2 = A / (A - D) := Real.sq_sqrt (div_pos hA hAD).le
    have hsStar_pos : 0 < sStar := Real.sqrt_pos.mpr (div_pos hA hAD)
    have hsStar_lt1 : sStar < 1 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_lt_sqrt (div_pos hA hAD).le ((div_lt_one hAD).mpr (by linarith))
    let βStar := Real.arcsin sStar
    have hβ_pos : 0 < βStar := Real.arcsin_pos.mpr hsStar_pos
    have hβ_lt : βStar < Real.pi / 2 := Real.arcsin_lt_pi_div_two.mpr hsStar_lt1
    have hsin_β : Real.sin βStar = sStar :=
      Real.sin_arcsin (by linarith) hsStar_lt1.le
    have habs_β : |Real.sin βStar| = sStar := by rw [hsin_β, abs_of_pos hsStar_pos]
    have hinc : StrictMonoOn (geodProfile (sphereLam a) A B) (Set.Icc 0 sStar) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc 0 sStar)
        ((continuousOn_geodProfile hlam).mono fun x hx => ⟨hx.1, le_trans hx.2 hsStar_lt1.le⟩)
        fun s hs => ?_
      rw [interior_Icc] at hs
      rw [(hasDerivAt_geodProfile hlam hs.1.le (le_trans hs.2.le hsStar_lt1.le)).deriv]
      have hL := geodProfile_lam_pos hlam hs.1.le (le_trans hs.2.le hsStar_lt1.le)
      have hs2_lt : s ^ 2 < A / (A - D) := by
        rw [← hsStar_sq]; exact sq_lt_sq' (by linarith [hs.1, hsStar_pos]) hs.2
      have hmul : s ^ 2 * (A - D) < A := (lt_div_iff₀ hAD).mp hs2_lt
      have hnum : 0 < (1 - s ^ 2) * A + s ^ 2 * D := by linarith
      exact div_pos hnum (mul_pos (sq_pos_of_pos hL) (Real.sqrt_pos.mpr hL))
    have hdec : StrictAntiOn (geodProfile (sphereLam a) A B) (Set.Icc sStar 1) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc sStar 1)
        ((continuousOn_geodProfile hlam).mono fun x hx => ⟨le_trans hsStar_pos.le hx.1, hx.2⟩)
        fun s hs => ?_
      rw [interior_Icc] at hs
      rw [(hasDerivAt_geodProfile hlam (le_trans hsStar_pos.le hs.1.le) hs.2.le).deriv]
      have hL := geodProfile_lam_pos hlam (le_trans hsStar_pos.le hs.1.le) hs.2.le
      have hs2_gt : A / (A - D) < s ^ 2 := by
        rw [← hsStar_sq]; exact sq_lt_sq' (by linarith [hs.1, hsStar_pos]) hs.1
      have hmul : A < s ^ 2 * (A - D) := (div_lt_iff₀ hAD).mp hs2_gt
      have hnum : (1 - s ^ 2) * A + s ^ 2 * D < 0 := by linarith
      exact div_neg_of_neg_of_pos hnum (mul_pos (sq_pos_of_pos hL) (Real.sqrt_pos.mpr hL))
    refine ⟨βStar, hβ_pos, hβ_lt, ?_, ?_⟩
    · intro β
      rw [sphereGeodCurv_eq_profile a β, sphereGeodCurv_eq_profile a βStar, habs_β]
      have hs0 : 0 ≤ |Real.sin β| := abs_nonneg _
      have hs1 : |Real.sin β| ≤ 1 := Real.abs_sin_le_one β
      by_cases hle : |Real.sin β| ≤ sStar
      · exact hinc.monotoneOn ⟨hs0, hle⟩ ⟨hsStar_pos.le, le_rfl⟩ hle
      · push Not at hle
        exact hdec.antitoneOn ⟨le_rfl, hsStar_lt1.le⟩ ⟨hle.le, hs1⟩ hle.le
    · rw [sphereGeodCurv_eq_profile a (Real.pi / 2), sphereGeodCurv_eq_profile a βStar, habs_β]
      have hpi2 : |Real.sin (Real.pi / 2)| = 1 := by simp [Real.sin_pi_div_two]
      rw [hpi2]
      exact hdec ⟨le_rfl, hsStar_lt1.le⟩ ⟨hsStar_lt1.le, le_rfl⟩ hsStar_lt1
  · intro a' ⟨ha'_pos, ha'_lt, hle', hgt'⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · let m := (a' + aStar) / 2
      have hm1 : a' < m := by dsimp only [m]; linarith
      have hm2 : m < aStar := by dsimp only [m]; linarith
      have hm_pos : 0 < m := by dsimp only [m]; linarith
      have hm_pi : m < Real.pi := by dsimp only [m]; linarith
      obtain ⟨βStar, _, _, _, hstrict⟩ := hgt' m hm1 hm_pi
      have hm_le : sphereGeodCurv m βStar ≤ sphereGeodCurv m (Real.pi / 2) := by
        have hsa : 0 < Real.sin m := Real.sin_pos_of_pos_of_lt_pi hm_pos hm_pi
        have hlam : 0 < sphereLam m := div_pos hm_pos hsa
        have hA := hA_pos m hm_pos hm_pi
        have hD_nn : 0 ≤ 3 * (sphereLam m * sphereMu m) -
            2 * (2 * sphereLamDeriv m) * (sphereLam m) ^ 2 := by
          rw [hD_eq m hm_pos hm_pi]; have := (hg_pos m hm_pos hm2).le; positivity
        have hmono : StrictMonoOn
            (geodProfile (sphereLam m) (2 * sphereLamDeriv m) (sphereLam m * sphereMu m))
            (Set.Icc 0 1) := by
          refine strictMonoOn_of_deriv_pos (convex_Icc 0 1)
            (continuousOn_geodProfile hlam) fun s hs => ?_
          rw [interior_Icc] at hs
          rw [(hasDerivAt_geodProfile hlam hs.1.le hs.2.le).deriv]
          have hL := geodProfile_lam_pos hlam hs.1.le hs.2.le
          have h1 : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
          have h2 : 0 ≤ s ^ 2 := sq_nonneg s
          have hnum : 0 < (1 - s ^ 2) * (2 * sphereLamDeriv m) +
              s ^ 2 * (3 * (sphereLam m * sphereMu m) -
                2 * (2 * sphereLamDeriv m) * (sphereLam m) ^ 2) := by nlinarith
          exact div_pos hnum (mul_pos (sq_pos_of_pos hL) (Real.sqrt_pos.mpr hL))
        rw [sphereGeodCurv_eq_profile m βStar, sphereGeodCurv_eq_profile m (Real.pi / 2)]
        have hpi2 : |Real.sin (Real.pi / 2)| = 1 := by simp [Real.sin_pi_div_two]
        rw [hpi2]
        exact hmono.monotoneOn ⟨abs_nonneg _, Real.abs_sin_le_one _⟩
          ⟨zero_le_one, le_rfl⟩ (Real.abs_sin_le_one _)
      linarith
    · let m := (aStar + a') / 2
      have hm1 : aStar < m := by dsimp only [m]; linarith
      have hm2 : m ≤ a' := by dsimp only [m]; linarith
      have hm_pos : 0 < m := by dsimp only [m]; linarith
      have hm_pi : m < Real.pi := by dsimp only [m]; linarith
      have hA := hA_pos m hm_pos hm_pi
      have hsa : 0 < Real.sin m := Real.sin_pos_of_pos_of_lt_pi hm_pos hm_pi
      have hlam : 0 < sphereLam m := div_pos hm_pos hsa
      let A := 2 * sphereLamDeriv m
      let B := sphereLam m * sphereMu m
      let D := 3 * B - 2 * A * (sphereLam m) ^ 2
      have hD : D < 0 := by
        dsimp only [D, A, B]; rw [hD_eq m hm_pos hm_pi]
        exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hm_pos (hg_neg m hm1 hm_pi))
          (by positivity)
      have hAD : 0 < A - D := by linarith
      let sStar := Real.sqrt (A / (A - D))
      have hsStar_sq : sStar ^ 2 = A / (A - D) := Real.sq_sqrt (div_pos hA hAD).le
      have hsStar_pos : 0 < sStar := Real.sqrt_pos.mpr (div_pos hA hAD)
      have hsStar_lt1 : sStar < 1 := by
        rw [show (1 : ℝ) = Real.sqrt 1 by simp]
        exact Real.sqrt_lt_sqrt (div_pos hA hAD).le ((div_lt_one hAD).mpr (by linarith))
      let βStar := Real.arcsin sStar
      have habs_β : |Real.sin βStar| = sStar := by
        rw [Real.sin_arcsin (by linarith) hsStar_lt1.le, abs_of_pos hsStar_pos]
      have hdec : StrictAntiOn (geodProfile (sphereLam m) A B) (Set.Icc sStar 1) := by
        refine strictAntiOn_of_deriv_neg (convex_Icc sStar 1)
          ((continuousOn_geodProfile hlam).mono fun x hx => ⟨le_trans hsStar_pos.le hx.1, hx.2⟩)
          fun s hs => ?_
        rw [interior_Icc] at hs
        rw [(hasDerivAt_geodProfile hlam (le_trans hsStar_pos.le hs.1.le) hs.2.le).deriv]
        have hL := geodProfile_lam_pos hlam (le_trans hsStar_pos.le hs.1.le) hs.2.le
        have hs2_gt : A / (A - D) < s ^ 2 := by
          rw [← hsStar_sq]; exact sq_lt_sq' (by linarith [hs.1, hsStar_pos]) hs.1
        have hmul : A < s ^ 2 * (A - D) := (div_lt_iff₀ hAD).mp hs2_gt
        have hnum : (1 - s ^ 2) * A + s ^ 2 * D < 0 := by linarith
        exact div_neg_of_neg_of_pos hnum (mul_pos (sq_pos_of_pos hL) (Real.sqrt_pos.mpr hL))
      have hstrict : sphereGeodCurv m (Real.pi / 2) < sphereGeodCurv m βStar := by
        rw [sphereGeodCurv_eq_profile m (Real.pi / 2), sphereGeodCurv_eq_profile m βStar, habs_β]
        have hpi2 : |Real.sin (Real.pi / 2)| = 1 := by simp [Real.sin_pi_div_two]
        rw [hpi2]
        exact hdec ⟨le_rfl, hsStar_lt1.le⟩ ⟨hsStar_lt1.le, le_rfl⟩ hsStar_lt1
      have hbound := (hle' m hm_pos hm2 βStar).1
      linarith

/-! ### Section 7: Universal Failure of Perpendicularity for Non-Geodesics (`S^2` and `H^2`) -/

private lemma nongeod_failure :
    (∀ a : ℝ, 0 < a → a < Real.pi →
      ∃ κg : ℝ, 0 < κg ∧
        sphereSignedCurv2D a (Real.pi / 2) κg = κg ∧
        0 < |sphereSignedCurv2D a 0 κg - κg|) ∧
    (∀ a : ℝ, 0 < a →
      ∃ κg : ℝ, 0 < κg ∧
        hypSignedCurv2D a (Real.pi / 2) κg = κg ∧
        0 < |hypSignedCurv2D a 0 κg - κg|) := by
  constructor
  · intro a h0 hpi
    have hsa : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi h0 hpi
    have hlam_gt1 : 1 < sphereLam a := by
      unfold sphereLam
      rw [one_lt_div hsa]
      exact Real.sin_lt h0
    have hlam_pos : 0 < sphereLam a := by linarith
    have hden_pos : 0 < (sphereLam a) ^ 2 - 1 := by nlinarith
    have hmu_pos : 0 < sphereMu a := by
      unfold sphereMu
      exact div_pos (sub_sin_mul_cos_pos h0 hpi) (sq_pos_of_pos hsa)
    let κg := sphereMu a / ((sphereLam a) ^ 2 - 1)
    have hκg : 0 < κg := div_pos hmu_pos hden_pos
    refine ⟨κg, hκg, ?_, ?_⟩
    · unfold sphereSignedCurv2D
      dsimp only
      rw [Real.cos_pi_div_two, Real.sin_pi_div_two]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add,
        one_pow, mul_one, one_mul, Real.sqrt_sq hlam_pos.le]
      dsimp only [κg]
      field_simp [hlam_pos.ne', hden_pos.ne']
      ring
    · unfold sphereSignedCurv2D
      dsimp only
      rw [Real.cos_zero, Real.sin_zero]
      simp only [one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        add_zero, zero_mul, Real.sqrt_one, mul_one, div_one]
      have hpos : 0 < (sphereLam a - 1) * κg := mul_pos (by linarith) hκg
      rw [show sphereLam a * κg - κg = (sphereLam a - 1) * κg by ring, abs_of_pos hpos]
      exact hpos
  · intro a h0
    have hsh : 0 < Real.sinh a := Real.sinh_pos_iff.mpr h0
    have hlam_lt1 : hypLam a < 1 := by
      unfold hypLam
      rw [div_lt_one hsh]
      have := sinh_gt_cubic h0
      have : 0 < a ^ 3 / 6 := by positivity
      linarith
    have hlam_pos : 0 < hypLam a := div_pos h0 hsh
    have hden_neg : (hypLam a) ^ 2 - 1 < 0 := by nlinarith
    have hmu_neg : hypMu a < 0 := by
      unfold hypMu
      have h := sinh_mul_cosh_sub_pos h0
      exact div_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos hsh)
    let κg := hypMu a / ((hypLam a) ^ 2 - 1)
    have hκg : 0 < κg := div_pos_of_neg_of_neg hmu_neg hden_neg
    refine ⟨κg, hκg, ?_, ?_⟩
    · unfold hypSignedCurv2D
      dsimp only
      rw [Real.cos_pi_div_two, Real.sin_pi_div_two]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add,
        one_pow, mul_one, one_mul, Real.sqrt_sq hlam_pos.le]
      dsimp only [κg]
      field_simp [hlam_pos.ne', hden_neg.ne]
      ring
    · unfold hypSignedCurv2D
      dsimp only
      rw [Real.cos_zero, Real.sin_zero]
      simp only [one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        add_zero, zero_mul, Real.sqrt_one, mul_one, div_one]
      have hneg : (hypLam a - 1) * κg < 0 := mul_neg_of_neg_of_pos (by linarith) hκg
      rw [show hypLam a * κg - κg = (hypLam a - 1) * κg by ring, abs_of_neg hneg]
      linarith

theorem solution_aux : type_of% @OMA.S_mo_338413.main :=
  ⟨sphere_curv_exact, hyp_curv_exact, spec_identities_2D,
    ⟨hyp_geod_max, sphere_geod_phase_transition⟩, nongeod_failure⟩

end OMA.P_mo_338413

theorem OMA.solution : type_of% @OMA.S_mo_338413.main :=
  OMA.P_mo_338413.solution_aux
