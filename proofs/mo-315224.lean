import OMAStatements.S_mo_315224
import Mathlib

namespace OMA.P_mo_315224

open TopologicalSpace Set

/-- The punctured plane `ℝ² \ {0}` as an open subset of `EuclideanSpace ℝ (Fin 2)`. -/
private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private def puncturedPlane : Opens E2 :=
  ⟨{x : E2 | x ≠ 0}, isOpen_compl_singleton⟩

/-- The set of continuous maps `Circle → Circle` admitting a continuous real logarithm. -/
private def HasLog : Set C(Circle, Circle) :=
  {f | ∃ θ : C(Circle, ℝ), ∀ w : Circle, Circle.exp (θ w) = f w}

private lemma mem_slitPlane_of_ne_neg_one {z : Circle} (hz : (z : ℂ) ≠ -1) :
    (z : ℂ) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases him : (z : ℂ).im ≠ 0
  · exact Or.inr him
  · push_neg at him
    left
    have hnorm : ‖(z : ℂ)‖ = 1 := Circle.norm_coe z
    have hsq : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
      have hns := Complex.normSq_eq_norm_sq (z : ℂ)
      rw [Complex.normSq_apply, hnorm] at hns
      nlinarith
    rw [him] at hsq
    have hre1 : (z : ℂ).re = 1 ∨ (z : ℂ).re = -1 := by
      have : ((z : ℂ).re - 1) * ((z : ℂ).re + 1) = 0 := by nlinarith
      rcases mul_eq_zero.mp this with h | h <;> [left; right] <;> linarith
    rcases hre1 with h | h
    · linarith
    · exfalso
      apply hz
      apply Complex.ext
      · simpa using h
      · simpa using him

private lemma circle_exp_arg (z : Circle) : Circle.exp (Complex.arg (z : ℂ)) = z := by
  apply Subtype.ext
  change Complex.exp ((Complex.arg (z : ℂ) : ℂ) * Complex.I) = (z : ℂ)
  have h := Complex.norm_mul_exp_arg_mul_I (z : ℂ)
  rw [Circle.norm_coe z, Complex.ofReal_one, one_mul] at h
  exact h

private lemma hasLog_iff_of_dist_lt_two {f h : C(Circle, Circle)} (hd : dist h f < 2) :
    f ∈ HasLog ↔ h ∈ HasLog := by
  suffices hfwd : ∀ {a b : C(Circle, Circle)}, dist b a < 2 → a ∈ HasLog → b ∈ HasLog by
    exact ⟨hfwd hd, hfwd (by rwa [dist_comm])⟩
  intro a b hab ⟨θ, hθ⟩
  have hne : ∀ w : Circle, (((b * a⁻¹) w : Circle) : ℂ) ≠ -1 := by
    intro w heq
    have hdw : dist (b w) (a w) < 2 :=
      lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist w) hab
    have hba : (b w : ℂ) = -(a w : ℂ) := by
      have hmul : (b w : ℂ) * (a w : ℂ)⁻¹ = -1 := by
        simpa [Circle.coe_mul, Circle.coe_inv_eq_conj] using heq
      have hane : (a w : ℂ) ≠ 0 := Circle.coe_ne_zero (a w)
      calc (b w : ℂ) = (b w : ℂ) * (a w : ℂ)⁻¹ * (a w : ℂ) := by field_simp [hane]
        _ = (-1) * (a w : ℂ) := by rw [hmul]
        _ = -(a w : ℂ) := by ring
    have hnorm : dist (b w) (a w) = 2 := by
      change dist (b w : ℂ) (a w : ℂ) = 2
      rw [dist_eq_norm, hba]
      have hsub : -(a w : ℂ) - (a w : ℂ) = (-2 : ℂ) * (a w : ℂ) := by ring
      rw [hsub, norm_mul, Circle.norm_coe (a w), mul_one]
      norm_num
    linarith
  have harg_cont : Continuous (fun w : Circle => Complex.arg (((b * a⁻¹) w : Circle) : ℂ)) := by
    rw [continuous_iff_continuousAt]
    intro w
    have h1 : ContinuousAt Complex.arg (((b * a⁻¹) w : Circle) : ℂ) :=
      Complex.continuousAt_arg (mem_slitPlane_of_ne_neg_one (hne w))
    have h2 : Continuous (fun u : Circle => (((b * a⁻¹) u : Circle) : ℂ)) :=
      continuous_subtype_val.comp (b * a⁻¹).continuous
    exact h1.comp (f := fun u : Circle => (((b * a⁻¹) u : Circle) : ℂ)) (x := w) h2.continuousAt
  refine ⟨⟨fun w => θ w + Complex.arg (((b * a⁻¹) w : Circle) : ℂ),
    θ.continuous.add harg_cont⟩, fun w => ?_⟩
  change Circle.exp (θ w + Complex.arg (((b * a⁻¹) w : Circle) : ℂ)) = b w
  rw [Circle.exp_add, hθ w, circle_exp_arg ((b * a⁻¹) w)]
  change a w * (b w * (a w)⁻¹) = b w
  rw [mul_comm (a w), mul_assoc, inv_mul_cancel, mul_one]

private lemma isClopen_hasLog : IsClopen HasLog := by
  refine ⟨?_, ?_⟩
  · -- Closed: complement is open
    rw [← isOpen_compl_iff, Metric.isOpen_iff]
    intro f hf
    refine ⟨2, by norm_num, fun h hh => ?_⟩
    intro hlog
    exact hf ((hasLog_iff_of_dist_lt_two hh).mpr hlog)
  · -- Open
    rw [Metric.isOpen_iff]
    intro f hf
    refine ⟨2, by norm_num, fun h hh => ?_⟩
    exact (hasLog_iff_of_dist_lt_two hh).mp hf

private lemma one_mem_hasLog : (1 : C(Circle, Circle)) ∈ HasLog :=
  ⟨ContinuousMap.const Circle 0, fun _ => by simp⟩

private lemma id_notMem_hasLog : ContinuousMap.id Circle ∉ HasLog := by
  rintro ⟨θ, hθ⟩
  let φ : ℝ → ℝ := fun s => θ (Circle.exp s) - s
  have hφ_cont : Continuous φ :=
    (θ.continuous.comp Circle.exp.continuous).sub continuous_id
  have hφ_mult : ∀ s : ℝ, ∃ k : ℤ, φ s = k * (2 * Real.pi) := by
    intro s
    have hexp1 : Complex.exp ((φ s : ℂ) * Complex.I) = 1 := by
      dsimp only [φ]
      rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub]
      have h1 : Complex.exp ((θ (Circle.exp s) : ℂ) * Complex.I) =
          (Circle.exp s : ℂ) := by
        have := congrArg (fun z : Circle => (z : ℂ)) (hθ (Circle.exp s))
        exact this
      rw [h1]
      exact div_self (Circle.coe_ne_zero (Circle.exp s))
    rw [Complex.exp_eq_one_iff] at hexp1
    obtain ⟨k, hk⟩ := hexp1
    refine ⟨k, ?_⟩
    have hmul : (φ s : ℂ) * Complex.I = ((k * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
      push_cast; linear_combination hk
    exact Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero hmul)
  obtain ⟨k0, hk0⟩ := hφ_mult 0
  have hnot_add : φ 0 + Real.pi ∉ range φ := by
    rintro ⟨s, hs⟩
    obtain ⟨k, hk⟩ := hφ_mult s
    have heq : ((2 * k - 2 * k0 - 1 : ℤ) : ℝ) * Real.pi = 0 := by
      push_cast; linarith
    have hne0 : ((2 * k - 2 * k0 - 1 : ℤ) : ℝ) ≠ 0 := by
      exact_mod_cast (show (2 * k - 2 * k0 - 1 : ℤ) ≠ 0 by omega)
    exact (mul_ne_zero hne0 Real.pi_ne_zero) heq
  have hnot_sub : φ 0 - Real.pi ∉ range φ := by
    rintro ⟨s, hs⟩
    obtain ⟨k, hk⟩ := hφ_mult s
    have heq : ((2 * k - 2 * k0 + 1 : ℤ) : ℝ) * Real.pi = 0 := by
      push_cast; linarith
    have hne0 : ((2 * k - 2 * k0 + 1 : ℤ) : ℝ) ≠ 0 := by
      exact_mod_cast (show (2 * k - 2 * k0 + 1 : ℤ) ≠ 0 by omega)
    exact (mul_ne_zero hne0 Real.pi_ne_zero) heq
  -- By IVT, `φ (2 * π)` must lie strictly between `φ 0 - π` and `φ 0 + π`, hence equals `φ 0`!
  have h2pi_eq : φ (2 * Real.pi) = φ 0 := by
    have hlt1 : φ 0 - Real.pi < φ (2 * Real.pi) := by
      by_contra hle
      push_neg at hle
      have hmem : φ 0 - Real.pi ∈ Icc (φ (2 * Real.pi)) (φ 0) := ⟨hle, by linarith [Real.pi_pos]⟩
      have hsub := intermediate_value_Icc' (le_of_lt (by positivity : (0 : ℝ) < 2 * Real.pi))
        hφ_cont.continuousOn hmem
      exact hnot_sub ⟨hsub.choose, hsub.choose_spec.2⟩
    have hlt2 : φ (2 * Real.pi) < φ 0 + Real.pi := by
      by_contra hge
      push_neg at hge
      have hmem : φ 0 + Real.pi ∈ Icc (φ 0) (φ (2 * Real.pi)) := ⟨by linarith [Real.pi_pos], hge⟩
      have hsub := intermediate_value_Icc (le_of_lt (by positivity : (0 : ℝ) < 2 * Real.pi))
        hφ_cont.continuousOn hmem
      exact hnot_add ⟨hsub.choose, hsub.choose_spec.2⟩
    obtain ⟨k2, hk2⟩ := hφ_mult (2 * Real.pi)
    have hdiff : ((k2 - k0 : ℤ) : ℝ) * (2 * Real.pi) = φ (2 * Real.pi) - φ 0 := by
      push_cast; linarith
    have h1 : -Real.pi < ((k2 - k0 : ℤ) : ℝ) * (2 * Real.pi) := by linarith
    have h2 : ((k2 - k0 : ℤ) : ℝ) * (2 * Real.pi) < Real.pi := by linarith
    have hk_eq : k2 = k0 := by
      have hpi := Real.pi_pos
      have hlt : (k2 - k0 : ℤ) < 1 := by
        by_contra hc; push_neg at hc
        have : (1 : ℝ) ≤ ((k2 - k0 : ℤ) : ℝ) := by exact_mod_cast hc
        nlinarith
      have hgt : (-1 : ℤ) < k2 - k0 := by
        by_contra hc; push_neg at hc
        have : ((k2 - k0 : ℤ) : ℝ) ≤ -1 := by exact_mod_cast hc
        nlinarith
      omega
    rw [hk2, hk0, hk_eq]
  -- On the other hand, `Circle.exp (2 * π) = Circle.exp 0`, so `φ (2 * π) = φ 0 - 2 * π`!
  have hexp_per : Circle.exp (2 * Real.pi) = Circle.exp 0 := by
    apply Subtype.ext
    change Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = Complex.exp ((0 : ℂ) * Complex.I)
    simp [Complex.exp_two_pi_mul_I]
  dsimp only [φ] at h2pi_eq
  rw [hexp_per] at h2pi_eq
  linarith [Real.pi_pos]

theorem disproof :
    ¬ (∀ (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M]
        [SecondCountableTopology M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M],
        ∃ t : C(M, Circle), ∀ g : C(M, Circle), g * t ∈ connectedComponent t) := by
  intro h
  obtain ⟨t, ht⟩ := h 2 (puncturedPlane : Type)
  -- Radial projection `g : puncturedPlane → Circle`
  let toC : puncturedPlane → ℂ := fun x => (x.val 0 : ℂ) + (x.val 1 : ℂ) * Complex.I
  have htoC_cont : Continuous toC := by
    dsimp only [toC]
    have h0 : Continuous (fun x : puncturedPlane => x.val 0) :=
      (EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_subtype_val
    have h1 : Continuous (fun x : puncturedPlane => x.val 1) :=
      (EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_subtype_val
    exact (Complex.continuous_ofReal.comp h0).add
      ((Complex.continuous_ofReal.comp h1).mul continuous_const)
  have htoC_ne : ∀ x : puncturedPlane, toC x ≠ 0 := by
    intro x h0
    apply x.property
    have hre := congrArg Complex.re h0
    have him := congrArg Complex.im h0
    simp only [toC, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.zero_re,
      Complex.add_im, Complex.mul_im, zero_mul, add_zero, zero_add, Complex.zero_im] at hre him
    ext i
    fin_cases i <;> simpa using ‹_›
  have hg_mem : ∀ x : puncturedPlane, toC x / (‖toC x‖ : ℂ) ∈ Submonoid.unitSphere ℂ := by
    intro x
    change toC x / (‖toC x‖ : ℂ) ∈ Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (norm_pos_iff.mpr (htoC_ne x)), div_self (norm_ne_zero_iff.mpr (htoC_ne x))]
  let g : C(puncturedPlane, Circle) :=
    ⟨fun x => ⟨toC x / (‖toC x‖ : ℂ), hg_mem x⟩,
     Continuous.subtype_mk
      (htoC_cont.div (Complex.continuous_ofReal.comp htoC_cont.norm)
        (fun x => Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (htoC_ne x)))) hg_mem⟩
  -- Inclusion `γ : Circle → puncturedPlane`
  let γ_raw : Circle → E2 := fun w =>
    (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![(w : ℂ).re, (w : ℂ).im]
  have hγ_cont : Continuous γ_raw := by
    dsimp only [γ_raw]
    refine (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv.continuous.comp ?_
    rw [continuous_pi_iff]
    intro i
    fin_cases i
    · exact Complex.continuous_re.comp continuous_subtype_val
    · exact Complex.continuous_im.comp continuous_subtype_val
  have hγ_ne : ∀ w : Circle, γ_raw w ≠ 0 := by
    intro w h0
    have h00 : (γ_raw w) 0 = 0 := by rw [h0]; rfl
    have h01 : (γ_raw w) 1 = 0 := by rw [h0]; rfl
    have hw0 : (w : ℂ) = 0 := Complex.ext h00 h01
    exact Circle.coe_ne_zero w hw0
  let γ : C(Circle, puncturedPlane) :=
    ⟨fun w => ⟨γ_raw w, hγ_ne w⟩, hγ_cont.subtype_mk hγ_ne⟩
  -- Check `g.comp γ = ContinuousMap.id Circle`.
  have hgγ : g.comp γ = ContinuousMap.id Circle := by
    apply ContinuousMap.ext
    intro w
    apply Subtype.ext
    change (toC (γ w) / (‖toC (γ w)‖ : ℂ)) = (w : ℂ)
    have hto : toC (γ w) = (w : ℂ) := by
      have h0 : (γ w).val 0 = (w : ℂ).re := rfl
      have h1 : (γ w).val 1 = (w : ℂ).im := rfl
      apply Complex.ext <;> simp [toC, h0, h1]
    rw [hto, Circle.norm_coe w, Complex.ofReal_one, div_one]
  -- Map `Φ : C(puncturedPlane, Circle) → C(Circle, Circle)` sending `f ↦ (f * t⁻¹).comp γ`.
  let Φ : C(puncturedPlane, Circle) → C(Circle, Circle) := fun f => (f * t⁻¹).comp γ
  have hΦ_cont : Continuous Φ :=
    (ContinuousMap.continuous_precomp γ).comp (continuous_id.mul continuous_const)
  have hcomp_mem : Φ (g * t) ∈ connectedComponent (Φ t) :=
    hΦ_cont.mapsTo_connectedComponent t (ht g)
  have hΦt : Φ t = (1 : C(Circle, Circle)) := by
    apply ContinuousMap.ext
    intro w
    exact mul_inv_cancel (t (γ w))
  have hΦgt : Φ (g * t) = ContinuousMap.id Circle := by
    have hmul : g * t * t⁻¹ = g := by rw [mul_assoc, mul_inv_cancel, mul_one]
    change (g * t * t⁻¹).comp γ = ContinuousMap.id Circle
    rw [hmul, hgγ]
  rw [hΦt, hΦgt] at hcomp_mem
  have hsub : connectedComponent (1 : C(Circle, Circle)) ⊆ HasLog :=
    isClopen_hasLog.connectedComponent_subset one_mem_hasLog
  exact id_notMem_hasLog (hsub hcomp_mem)

end OMA.P_mo_315224

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_315224.main) :=
  OMA.P_mo_315224.disproof
