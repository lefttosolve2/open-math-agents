import OMAStatements.S_mo_241627
import Mathlib

/-! Disproof: for the dipole u(x,y) = 2XY/(X^2+Y^2)^2 with X = x - 1/2, Y = y + d (minus the
imaginary part of 1/(z - c)^2, c = 1/2 - d i, harmonic off c), the left side equals
2/d - 2d/(1/4+d^2) while the integral over [0,1]^4 is at most 2 (log(1/4+d^2) - log(d^2)). -/

namespace OMA.P_mo_241627

open MeasureTheory

lemma mono01 {f g : ℝ → ℝ} (hf : ∀ x ∈ Set.Icc (0:ℝ) 1, 0 ≤ f x)
    (hg : IntervalIntegrable g volume 0 1) (h : ∀ x ∈ Set.Icc (0:ℝ) 1, f x ≤ g x) :
    ∫ x in (0:ℝ)..1, f x ≤ ∫ x in (0:ℝ)..1, g x := by
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
  apply MeasureTheory.integral_mono_of_nonneg
  · exact ae_restrict_of_forall_mem measurableSet_Ioc
      (fun x hx => hf x (Set.Ioc_subset_Icc_self hx))
  · exact hg.1
  · exact ae_restrict_of_forall_mem measurableSet_Ioc
      (fun x hx => h x (Set.Ioc_subset_Icc_self hx))

lemma hasDerivAt_neg_div (a : ℝ) {D : ℝ → ℝ} {D' y : ℝ} (h : HasDerivAt D D' y)
    (hD : D y ≠ 0) : HasDerivAt (fun y => -a / D y) (a * D' / (D y) ^ 2) y :=
  ((hasDerivAt_const y (-a)).div h hD).congr_deriv (by ring)

/-- The dipole function. -/
noncomputable def g (δ x y : ℝ) : ℝ :=
  2 * (x - 1 / 2) * (y + δ) / ((x - 1 / 2) ^ 2 + (y + δ) ^ 2) ^ 2

noncomputable def B (δ x : ℝ) : ℝ := |x - 1 / 2| / ((x - 1 / 2) ^ 2 + δ ^ 2)

noncomputable def uu (δ : ℝ) (z : ℂ) : ℝ := -((((z - (Complex.mk (1 / 2) (-δ))) ^ 2)⁻¹).im)

lemma uu_eq (δ x y : ℝ) : uu δ ⟨x, y⟩ = g δ x y := by
  simp only [uu, g, Complex.inv_im, Complex.normSq_apply, pow_two, Complex.mul_re,
    Complex.mul_im, Complex.sub_re, Complex.sub_im]
  ring

lemma harm (δ : ℝ) (hδ : 0 < δ) : InnerProductSpace.HarmonicOnNhd (uu δ) OMA.S_mo_241627.square := by
  intro z hz
  have hz' : z - (Complex.mk (1 / 2) (-δ)) ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp at this
    have := hz.2.1
    linarith
  have ha : AnalyticAt ℂ (fun w : ℂ => ((w - (Complex.mk (1 / 2) (-δ))) ^ 2)⁻¹) z := by
    apply AnalyticAt.inv
    · fun_prop
    · exact pow_ne_zero 2 hz'
  exact ha.harmonicAt_im.neg

lemma g_cont_y (δ : ℝ) (hδ : 0 < δ) (x : ℝ) :
    ContinuousOn (fun y => g δ x y) (Set.Icc 0 1) := by
  unfold g
  apply ContinuousOn.div (by fun_prop) (by fun_prop)
  intro y hy
  have : 0 < y + δ := by linarith [hy.1]
  positivity

lemma B_cont (δ : ℝ) (hδ : 0 < δ) : Continuous (B δ) := by
  unfold B
  apply Continuous.div (by fun_prop) (by fun_prop)
  intro x
  positivity

lemma inner_bound (δ : ℝ) (hδ : 0 < δ) (x : ℝ) :
    ∫ y in (0:ℝ)..1, |g δ x y| ≤ B δ x := by
  have hc : ∀ y ∈ Set.uIcc (0:ℝ) 1, |g δ x y| =
      |x - 1 / 2| * (2 * (y + δ) / ((x - 1 / 2) ^ 2 + (y + δ) ^ 2) ^ 2) := by
    intro y hy
    rw [Set.uIcc_of_le zero_le_one] at hy
    have : 0 < y + δ := by linarith [hy.1]
    unfold g
    rw [abs_div, abs_mul, abs_mul, abs_of_pos this, abs_of_nonneg (by positivity :
      (0:ℝ) ≤ ((x - 1 / 2) ^ 2 + (y + δ) ^ 2) ^ 2)]
    norm_num
    ring
  rw [intervalIntegral.integral_congr hc]
  have hd : ∀ y ∈ Set.uIcc (0:ℝ) 1, HasDerivAt
      (fun y => -|x - 1 / 2| / ((x - 1 / 2) ^ 2 + (y + δ) ^ 2))
      (|x - 1 / 2| * (2 * (y + δ) / ((x - 1 / 2) ^ 2 + (y + δ) ^ 2) ^ 2)) y := by
    intro y hy
    rw [Set.uIcc_of_le zero_le_one] at hy
    have : 0 < y + δ := by linarith [hy.1]
    have hpos : (x - 1 / 2) ^ 2 + (y + δ) ^ 2 ≠ 0 := by positivity
    have h1 : HasDerivAt (fun y => (x - 1 / 2) ^ 2 + (y + δ) ^ 2) (2 * (y + δ)) y := by
      have := ((hasDerivAt_id y).add_const δ).pow 2
      simpa using this.const_add ((x - 1 / 2) ^ 2)
    exact (hasDerivAt_neg_div _ h1 hpos).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd]
  · unfold B
    have h3 : 0 ≤ |x - 1 / 2| / ((x - 1 / 2) ^ 2 + (1 + δ) ^ 2) := by positivity
    simp only [zero_add, neg_div]
    linarith
  · apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le zero_le_one]
    apply ContinuousOn.mul continuousOn_const
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro y hy
    have : 0 < y + δ := by linarith [hy.1]
    positivity

lemma hD (δ : ℝ) (x : ℝ) :
    HasDerivAt (fun x => (x - 1 / 2) ^ 2 + δ ^ 2) (2 * (x - 1 / 2)) x := by
  have := (((hasDerivAt_id x).sub_const (1 / 2)).pow 2).add_const (δ ^ 2)
  simpa using this

lemma IB_eq (δ : ℝ) (hδ : 0 < δ) :
    ∫ x in (0:ℝ)..1, B δ x = Real.log (1 / 4 + δ ^ 2) - Real.log (δ ^ 2) := by
  have hint : ∀ a b : ℝ, IntervalIntegrable (B δ) volume a b :=
    fun a b => (B_cont δ hδ).intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 (1 / 2)) (hint (1 / 2) 1)]
  have hpos : ∀ x : ℝ, (x - 1 / 2) ^ 2 + δ ^ 2 ≠ 0 := fun x => by positivity
  have e1 : ∫ x in (0:ℝ)..(1 / 2), B δ x =
      ∫ x in (0:ℝ)..(1 / 2), -(1 / 2) * (2 * (x - 1 / 2) / ((x - 1 / 2) ^ 2 + δ ^ 2)) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by norm_num)] at hx
    unfold B
    rw [abs_of_nonpos (by linarith [hx.2])]
    ring
  have e2 : ∫ x in (1 / 2 : ℝ)..1, B δ x =
      ∫ x in (1 / 2 : ℝ)..1, (1 / 2) * (2 * (x - 1 / 2) / ((x - 1 / 2) ^ 2 + δ ^ 2)) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by norm_num)] at hx
    unfold B
    rw [abs_of_nonneg (by linarith [hx.1])]
    ring
  have hcont : Continuous (fun x : ℝ => 2 * (x - 1 / 2) / ((x - 1 / 2) ^ 2 + δ ^ 2)) :=
    Continuous.div (by fun_prop) (by fun_prop) hpos
  have hlog : ∀ a b : ℝ, ∫ x in a..b, 2 * (x - 1 / 2) / ((x - 1 / 2) ^ 2 + δ ^ 2) =
      Real.log ((b - 1 / 2) ^ 2 + δ ^ 2) - Real.log ((a - 1 / 2) ^ 2 + δ ^ 2) := by
    intro a b
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro x _
      exact (hD δ x).log (hpos x)
    · exact hcont.intervalIntegrable a b
  rw [e1, e2, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    hlog, hlog]
  norm_num
  ring

lemma lhs_eq (δ : ℝ) (hδ : 0 < δ) :
    (∫ t in (0:ℝ)..(1 / 2), g δ t 0) - ∫ t in (1 / 2 : ℝ)..1, g δ t 0 =
      2 * δ / (1 / 4 + δ ^ 2) - 2 / δ := by
  have hpos : ∀ x : ℝ, (x - 1 / 2) ^ 2 + δ ^ 2 ≠ 0 := fun x => by positivity
  have hcont : Continuous (fun t => g δ t 0) := by
    unfold g
    apply Continuous.div (by fun_prop) (by fun_prop)
    intro x
    simp only [zero_add]
    exact pow_ne_zero 2 (hpos x)
  have hF : ∀ a b : ℝ, ∫ t in a..b, g δ t 0 =
      -δ / ((b - 1 / 2) ^ 2 + δ ^ 2) - -δ / ((a - 1 / 2) ^ 2 + δ ^ 2) := by
    intro a b
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro x _
      refine (hasDerivAt_neg_div δ (hD δ x) (hpos x)).congr_deriv ?_
      unfold g
      simp only [zero_add]
      ring
    · exact hcont.intervalIntegrable a b
  rw [hF, hF]
  have : δ ≠ 0 := hδ.ne'
  field_simp
  ring

lemma rhs_bound (δ : ℝ) (hδ : 0 < δ) :
    0 ≤ (∫ x₁ in (0 : ℝ)..1, ∫ x₂ in (0 : ℝ)..1, ∫ y₁ in (0 : ℝ)..1, ∫ y₂ in (0 : ℝ)..1,
        |g δ x₁ y₁ - g δ x₂ y₂|) ∧
    (∫ x₁ in (0 : ℝ)..1, ∫ x₂ in (0 : ℝ)..1, ∫ y₁ in (0 : ℝ)..1, ∫ y₂ in (0 : ℝ)..1,
        |g δ x₁ y₁ - g δ x₂ y₂|) ≤ 2 * ∫ x in (0:ℝ)..1, B δ x := by
  have h01 : (0:ℝ) ≤ 1 := zero_le_one
  have habs : ∀ x : ℝ, IntervalIntegrable (fun y => |g δ x y|) volume 0 1 := by
    intro x
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le h01]
    exact (g_cont_y δ hδ x).abs
  have hBi : ∀ c : ℝ, IntervalIntegrable (fun x => B δ x + c) volume 0 1 :=
    fun c => ((B_cont δ hδ).add continuous_const).intervalIntegrable 0 1
  have hBi' : ∀ c : ℝ, IntervalIntegrable (fun x => c + B δ x) volume 0 1 :=
    fun c => (continuous_const.add (B_cont δ hδ)).intervalIntegrable 0 1
  -- level 1
  have S1 : ∀ x₁ x₂ y₁, ∫ y₂ in (0 : ℝ)..1, |g δ x₁ y₁ - g δ x₂ y₂| ≤ |g δ x₁ y₁| + B δ x₂ := by
    intro x₁ x₂ y₁
    have := mono01 (f := fun y₂ => |g δ x₁ y₁ - g δ x₂ y₂|)
      (g := fun y₂ => |g δ x₁ y₁| + |g δ x₂ y₂|) (fun _ _ => abs_nonneg _)
      (intervalIntegrable_const.add (habs x₂)) (fun y₂ _ => abs_sub _ _)
    rw [intervalIntegral.integral_add intervalIntegrable_const (habs x₂),
      intervalIntegral.integral_const] at this
    have := inner_bound δ hδ x₂
    simp only [sub_zero, one_smul] at *
    linarith
  have N1 : ∀ x₁ x₂ y₁, 0 ≤ ∫ y₂ in (0 : ℝ)..1, |g δ x₁ y₁ - g δ x₂ y₂| :=
    fun _ _ _ => intervalIntegral.integral_nonneg h01 (fun _ _ => abs_nonneg _)
  have S2 : ∀ x₁ x₂, ∫ y₁ in (0 : ℝ)..1, ∫ y₂ in (0 : ℝ)..1, |g δ x₁ y₁ - g δ x₂ y₂| ≤
      B δ x₁ + B δ x₂ := by
    intro x₁ x₂
    have := mono01 (fun y₁ _ => N1 x₁ x₂ y₁) ((habs x₁).add intervalIntegrable_const)
      (fun y₁ _ => S1 x₁ x₂ y₁)
    rw [intervalIntegral.integral_add (habs x₁) intervalIntegrable_const,
      intervalIntegral.integral_const] at this
    have := inner_bound δ hδ x₁
    simp only [sub_zero, one_smul] at *
    linarith
  have N2 : ∀ x₁ x₂, 0 ≤ ∫ y₁ in (0 : ℝ)..1, ∫ y₂ in (0 : ℝ)..1, |g δ x₁ y₁ - g δ x₂ y₂| :=
    fun x₁ x₂ => intervalIntegral.integral_nonneg h01 (fun y₁ _ => N1 x₁ x₂ y₁)
  have S3 : ∀ x₁, ∫ x₂ in (0 : ℝ)..1, ∫ y₁ in (0 : ℝ)..1, ∫ y₂ in (0 : ℝ)..1,
      |g δ x₁ y₁ - g δ x₂ y₂| ≤ B δ x₁ + ∫ x in (0:ℝ)..1, B δ x := by
    intro x₁
    have := mono01 (fun x₂ _ => N2 x₁ x₂) (hBi' (B δ x₁)) (fun x₂ _ => S2 x₁ x₂)
    rw [intervalIntegral.integral_add intervalIntegrable_const
      ((B_cont δ hδ).intervalIntegrable 0 1), intervalIntegral.integral_const] at this
    simp only [sub_zero, one_smul] at *
    linarith
  have N3 : ∀ x₁, 0 ≤ ∫ x₂ in (0 : ℝ)..1, ∫ y₁ in (0 : ℝ)..1, ∫ y₂ in (0 : ℝ)..1,
      |g δ x₁ y₁ - g δ x₂ y₂| :=
    fun x₁ => intervalIntegral.integral_nonneg h01 (fun x₂ _ => N2 x₁ x₂)
  refine ⟨intervalIntegral.integral_nonneg h01 (fun x₁ _ => N3 x₁), ?_⟩
  have := mono01 (fun x₁ _ => N3 x₁) (hBi _) (fun x₁ _ => S3 x₁)
  rw [intervalIntegral.integral_add ((B_cont δ hδ).intervalIntegrable 0 1)
    intervalIntegrable_const, intervalIntegral.integral_const] at this
  simp only [sub_zero, one_smul] at *
  linarith

end OMA.P_mo_241627

open OMA.P_mo_241627

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_241627.main) := by
  rintro ⟨C, hC⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ, 4 * max C 0 + 3 ≤ (m : ℝ) := ⟨⌈4 * max C 0 + 3⌉₊, Nat.le_ceil _⟩
  have hC0 : 0 ≤ max C 0 := le_max_right _ _
  have hCC : C ≤ max C 0 := le_max_left _ _
  have hM : (3 : ℝ) ≤ m := by linarith
  have hMpos : (0 : ℝ) < m := by linarith
  set M : ℝ := (m : ℝ) with hMdef
  have hδ : 0 < 1 / M ^ 2 := by positivity
  have h := hC (uu (1 / M ^ 2)) (harm _ hδ)
  simp only [uu_eq] at h
  rw [lhs_eq _ hδ] at h
  obtain ⟨hR0, hR⟩ := rhs_bound _ hδ
  rw [IB_eq _ hδ] at hR
  set R := (∫ x₁ in (0 : ℝ)..1, ∫ x₂ in (0 : ℝ)..1, ∫ y₁ in (0 : ℝ)..1, ∫ y₂ in (0 : ℝ)..1,
        |g (1 / M ^ 2) x₁ y₁ - g (1 / M ^ 2) x₂ y₂|) with hRdef
  -- the logarithms
  have hl1 : Real.log (1 / 4 + (1 / M ^ 2) ^ 2) ≤ 0 := by
    apply Real.log_nonpos (by positivity)
    have : 1 / M ^ 2 ≤ 1 / 9 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    nlinarith
  have hl2 : Real.log ((1 / M ^ 2) ^ 2) = -(4 * Real.log M) := by
    rw [show (1 / M ^ 2) ^ 2 = (M ^ 4)⁻¹ by field_simp, Real.log_inv, Real.log_pow]
    push_cast
    ring
  have hl3 : Real.log M ≤ M - 1 := Real.log_le_sub_one_of_pos hMpos
  have hRle : R ≤ 8 * M := by nlinarith
  -- the left side
  have hL : 2 * M ^ 2 - 8 ≤
      |2 * (1 / M ^ 2) / (1 / 4 + (1 / M ^ 2) ^ 2) - 2 / (1 / M ^ 2)| := by
    rw [abs_sub_comm]
    refine le_trans ?_ (le_abs_self _)
    have e : 2 / (1 / M ^ 2) = 2 * M ^ 2 := by field_simp
    have h4 : 2 * (1 / M ^ 2) / (1 / 4 + (1 / M ^ 2) ^ 2) ≤ 8 := by
      rw [div_le_iff₀ (by positivity)]
      have : 1 / M ^ 2 ≤ 1 / 9 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      nlinarith [sq_nonneg (1 / M ^ 2)]
    rw [e]
    linarith
  have hCR : C * R ≤ max C 0 * (8 * M) := by
    calc C * R ≤ max C 0 * R := mul_le_mul_of_nonneg_right hCC hR0
      _ ≤ max C 0 * (8 * M) := mul_le_mul_of_nonneg_left hRle hC0
  nlinarith
