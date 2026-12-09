import OMAStatements.S_mo_503256
import Mathlib

open OMA.S_mo_503256

namespace OMA.P_mo_503256

/-- A continuous integer-valued function on the unit interval takes the same value at both ends. -/
theorem int_valued_const (G : unitInterval → ℝ) (hG : Continuous G)
    (hint : ∀ t, ∃ n : ℤ, G t = n) : G 0 = G 1 := by
  obtain ⟨n0, h0⟩ := hint 0
  obtain ⟨n1, h1⟩ := hint 1
  rcases lt_trichotomy n0 n1 with h | h | h
  · exfalso
    have hle : (n0 : ℝ) + 1 ≤ n1 := by exact_mod_cast h
    have hmem : (n0 : ℝ) + 1 / 2 ∈ Set.Icc (G 0) (G 1) := by
      rw [h0, h1]
      constructor <;> linarith
    obtain ⟨t, ht⟩ := intermediate_value_univ 0 1 hG hmem
    obtain ⟨m, hm⟩ := hint t
    rw [hm] at ht
    have h2 : ((2 * m : ℤ) : ℝ) = ((2 * n0 + 1 : ℤ) : ℝ) := by
      push_cast
      linarith
    have h3 : 2 * m = 2 * n0 + 1 := by exact_mod_cast h2
    omega
  · rw [h0, h1, h]
  · exfalso
    have hle : (n1 : ℝ) + 1 ≤ n0 := by exact_mod_cast h
    have hmem : (n1 : ℝ) + 1 / 2 ∈ Set.Icc (G 1) (G 0) := by
      rw [h0, h1]
      constructor <;> linarith
    obtain ⟨t, ht⟩ := intermediate_value_univ 1 0 hG hmem
    obtain ⟨m, hm⟩ := hint t
    rw [hm] at ht
    have h2 : ((2 * m : ℤ) : ℝ) = ((2 * n1 + 1 : ℤ) : ℝ) := by
      push_cast
      linarith
    have h3 : 2 * m = 2 * n1 + 1 := by exact_mod_cast h2
    omega

theorem im_int_mul (n : ℤ) : ((n : ℂ) * (2 * Real.pi * Complex.I)).im = 2 * Real.pi * n := by
  simp [Complex.mul_im]
  ring

/-- A continuous function `F` on the unit interval with `exp ∘ F = 1` is constant. -/
theorem exp_one_const (F : unitInterval → ℂ) (hF : Continuous F)
    (h1 : ∀ t, Complex.exp (F t) = 1) : F 0 = F 1 := by
  have hn : ∀ t, ∃ n : ℤ, F t = n * (2 * Real.pi * Complex.I) :=
    fun t => Complex.exp_eq_one_iff.mp (h1 t)
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have hG := int_valued_const (fun t => (F t).im / (2 * Real.pi))
    ((Complex.continuous_im.comp hF).div_const _) (fun t => by
      obtain ⟨n, hn⟩ := hn t
      refine ⟨n, ?_⟩
      simp only [hn, im_int_mul]
      field_simp)
  obtain ⟨n0, h0⟩ := hn 0
  obtain ⟨n1, h1'⟩ := hn 1
  simp only [h0, h1', im_int_mul] at hG
  have e : (n0 : ℝ) = n1 := by
    field_simp at hG
    linarith
  have e' : n0 = n1 := by exact_mod_cast e
  rw [h0, h1', e']

/-- Bounded holomorphic functions on `ℂ ∖ {0}` are constant. -/
theorem holo_const (s : ℂ → ℂ) (hs : DifferentiableOn ℂ s {0}ᶜ)
    (hb : ∀ z, z ≠ 0 → ‖s z‖ < 1) : ∀ z w : ℂ, z ≠ 0 → w ≠ 0 → s z = s w := by
  set g : ℂ → ℂ := Function.update s 0 ((nhdsWithin (0 : ℂ) {0}ᶜ).limUnder s) with hg
  have hd : DifferentiableOn ℂ g Set.univ := by
    apply Complex.differentiableOn_update_limUnder_of_bddAbove Filter.univ_mem
    · exact hs.mono fun z hz => hz.2
    · refine ⟨1, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      exact (hb z hz.2).le
  have hdiff : Differentiable ℂ g := differentiableOn_univ.mp hd
  have hbd : Bornology.IsBounded (Set.range g) := by
    refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := max 1 ‖g 0‖)).subset ?_
    rintro _ ⟨z, rfl⟩
    rw [mem_closedBall_zero_iff]
    by_cases hz : z = 0
    · rw [hz]
      exact le_max_right _ _
    · have : g z = s z := by
        rw [hg, Function.update_apply, if_neg hz]
      rw [this]
      exact (hb z hz).le.trans (le_max_left _ _)
  intro z w hz hw
  have := hdiff.apply_eq_apply_of_bounded hbd z w
  rwa [hg, Function.update_apply, if_neg hz, Function.update_apply, if_neg hw] at this

theorem norm_half (b : Base) : ‖(b : ℂ) / (2 * ‖(b : ℂ)‖)‖ = 1 / 2 := by
  have hb : ‖(b : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr b.2
  rw [norm_div, norm_mul, Complex.norm_real, norm_norm, Complex.norm_two]
  field_simp

theorem two_norm_ne (b : Base) : (2 * (‖(b : ℂ)‖ : ℂ)) ≠ 0 :=
  mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr b.2))

/-- The section winding once around the puncture. -/
noncomputable def sigW : C(Base, Tot) where
  toFun b := (b, ⟨(b : ℂ) / (2 * ‖(b : ℂ)‖), div_ne_zero b.2 (two_norm_ne b), by
    rw [norm_half]
    norm_num⟩)
  continuous_toFun := by
    refine continuous_id.prodMk (Continuous.subtype_mk ?_ _)
    exact continuous_subtype_val.div (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_norm.comp continuous_subtype_val))) two_norm_ne

theorem half_mem : ((1 / 2 : ℂ) ≠ 0) ∧ ‖(1 / 2 : ℂ)‖ < 1 := by
  refine ⟨by norm_num, ?_⟩
  rw [norm_div, norm_one, Complex.norm_two]
  norm_num

/-- The constant holomorphic section. -/
noncomputable def sig0 : C(Base, Tot) where
  toFun b := (b, ⟨1 / 2, half_mem⟩)
  continuous_toFun := continuous_id.prodMk continuous_const

theorem not_homotopic (c : Fib) (σ : C(Base, Tot)) (hc : ∀ b, (σ b).2 = c) :
    ¬ sigW.Homotopic σ := by
  rintro ⟨H⟩
  let ang : unitInterval → ℂ := fun θ => 2 * Real.pi * Complex.I * ((θ : ℝ) : ℂ)
  have hang : Continuous ang := by fun_prop
  let γ : unitInterval → Base := fun θ => ⟨Complex.exp (ang θ), Complex.exp_ne_zero _⟩
  have hγ : Continuous γ := (Complex.continuous_exp.comp hang).subtype_mk _
  let kf : unitInterval × unitInterval → {z : ℂ // z ≠ 0} :=
    fun q => ⟨((H (q.1, γ q.2)).2 : ℂ), (H (q.1, γ q.2)).2.2.1⟩
  have hkf : Continuous kf := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_subtype_val.comp (continuous_snd.comp
      (H.continuous.comp (continuous_fst.prodMk (hγ.comp continuous_snd))))
  let K : C(unitInterval × unitInterval, {z : ℂ // z ≠ 0}) := ⟨kf, hkf⟩
  let f0 : C(unitInterval, ℂ) := ⟨fun θ => ang θ - ((Real.log 2 : ℝ) : ℂ), hang.sub continuous_const⟩
  have H0 : ∀ θ, K (0, θ) = ⟨Complex.exp (f0 θ), Complex.exp_ne_zero _⟩ := by
    intro θ
    apply Subtype.ext
    show ((H (0, γ θ)).2 : ℂ) = Complex.exp (ang θ - ((Real.log 2 : ℝ) : ℂ))
    rw [H.apply_zero]
    show (γ θ : ℂ) / (2 * ‖(γ θ : ℂ)‖) = _
    have hn : ‖(γ θ : ℂ)‖ = 1 := by
      show ‖Complex.exp (ang θ)‖ = 1
      rw [Complex.norm_exp]
      simp [ang]
    rw [hn, Complex.exp_sub, ← Complex.ofReal_exp, Real.exp_log two_pos]
    show Complex.exp (ang θ) / (2 * ((1 : ℝ) : ℂ)) = Complex.exp (ang θ) / ((2 : ℝ) : ℂ)
    push_cast
    ring
  have cov := Complex.isCoveringMap_exp
  let L := cov.liftHomotopy K f0 H0
  have hL : ∀ q, Complex.exp (L q) = (K q : ℂ) := fun q =>
    congrArg Subtype.val (congrFun (cov.liftHomotopy_lifts K f0 H0) q)
  have hL0 : ∀ θ, L (0, θ) = f0 θ := cov.liftHomotopy_zero K f0 H0
  have hγ10 : γ 1 = γ 0 := by
    apply Subtype.ext
    show Complex.exp (ang 1) = Complex.exp (ang 0)
    simp [ang, Complex.exp_two_pi_mul_I]
  have hK10 : ∀ t, (K (t, 1) : ℂ) = (K (t, 0) : ℂ) := by
    intro t
    show ((H (t, γ 1)).2 : ℂ) = ((H (t, γ 0)).2 : ℂ)
    rw [hγ10]
  have hK1 : ∀ θ, (K (1, θ) : ℂ) = (c : ℂ) := by
    intro θ
    show ((H (1, γ θ)).2 : ℂ) = (c : ℂ)
    rw [H.apply_one, hc]
  have hLc : Continuous L := L.continuous
  -- the winding number along the homotopy
  have hF := exp_one_const (fun t => L (t, 1) - L (t, 0))
    ((hLc.comp (continuous_id.prodMk continuous_const)).sub
      (hLc.comp (continuous_id.prodMk continuous_const)))
    (fun t => by
      rw [Complex.exp_sub, hL, hL, hK10]
      exact div_self (K (t, 0)).2)
  -- the lift at time one is constant
  have hℓ := exp_one_const (fun θ => L (1, θ) - L (1, 0))
    ((hLc.comp (continuous_const.prodMk continuous_id)).sub continuous_const)
    (fun θ => by
      rw [Complex.exp_sub, hL, hL, hK1, hK1]
      exact div_self c.2.1)
  simp only [sub_self] at hℓ
  rw [hL0, hL0, ← hℓ] at hF
  have h2 : f0 1 - f0 0 = 2 * Real.pi * Complex.I := by
    show (ang 1 - _) - (ang 0 - _) = _
    simp [ang]
  rw [h2] at hF
  exact Complex.two_pi_I_ne_zero hF

theorem base_connected : ConnectedSpace Base := by
  have h := isConnected_compl_singleton_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two) (0 : ℂ)
  exact isConnected_iff_connectedSpace.mp h

theorem fib_connected : ConnectedSpace Fib := by
  have := base_connected
  let m : Base → Fib := fun z => ⟨((1 + ‖(z : ℂ)‖)⁻¹ : ℝ) • (z : ℂ), by
    refine ⟨smul_ne_zero (inv_ne_zero (by positivity)) z.2, ?_⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [inv_mul_lt_iff₀ (by positivity)]
    linarith⟩
  have hm : Continuous m := by
    refine Continuous.subtype_mk ?_ _
    exact ((continuous_const.add (continuous_norm.comp continuous_subtype_val)).inv₀
      (fun z => (by positivity : (0 : ℝ) < 1 + ‖(z : ℂ)‖).ne')).smul continuous_subtype_val
  have hsurj : Function.Surjective m := by
    rintro ⟨w, hw0, hw1⟩
    have hpos : 0 < 1 - ‖w‖ := by linarith
    have hz : ((1 - ‖w‖)⁻¹ : ℝ) • w ≠ 0 := smul_ne_zero (inv_ne_zero hpos.ne') hw0
    refine ⟨⟨((1 - ‖w‖)⁻¹ : ℝ) • w, hz⟩, ?_⟩
    apply Subtype.ext
    show ((1 + ‖((1 - ‖w‖)⁻¹ : ℝ) • w‖)⁻¹ : ℝ) • (((1 - ‖w‖)⁻¹ : ℝ) • w) = w
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), smul_smul]
    have : (1 + (1 - ‖w‖)⁻¹ * ‖w‖)⁻¹ * (1 - ‖w‖)⁻¹ = 1 := by
      field_simp
      ring
    rw [this, one_smul]
  exact hsurj.connectedSpace hm

end OMA.P_mo_503256

theorem OMA.solution : type_of% @OMA.S_mo_503256.main := by
  have := OMA.P_mo_503256.base_connected
  have := OMA.P_mo_503256.fib_connected
  refine ⟨inferInstance, inferInstance, ⟨OMA.P_mo_503256.sig0, fun _ => rfl, fun _ => 1 / 2,
    differentiableOn_const _, fun _ => rfl⟩, OMA.P_mo_503256.sigW, fun _ => rfl, ?_⟩
  rintro σ ⟨-, s, hs, hsσ⟩
  have hb : ∀ z, z ≠ 0 → ‖s z‖ < 1 := fun z hz => by
    rw [← hsσ ⟨z, hz⟩]
    exact (σ ⟨z, hz⟩).2.2.2
  have hconst := OMA.P_mo_503256.holo_const s hs hb
  apply OMA.P_mo_503256.not_homotopic (σ ⟨1, one_ne_zero⟩).2 σ
  intro b
  apply Subtype.ext
  rw [hsσ b, hsσ ⟨1, one_ne_zero⟩]
  exact hconst _ _ b.2 one_ne_zero
