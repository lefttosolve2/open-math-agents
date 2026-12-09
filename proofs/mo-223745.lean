import OMAStatements.S_mo_223745

open OMA.S_mo_223745 MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

namespace MO223745

noncomputable section

lemma intg {f : Plane → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) : Integrable f :=
  hf.integrable_of_hasCompactSupport hc

lemma hcs_of {β : Type*} [Zero β] {f : Plane → ℝ} {g : Plane → β} (hf : HasCompactSupport f)
    (h : ∀ x, f x = 0 → g x = 0) : HasCompactSupport g :=
  hf.mono (fun x hx hfx => hx (h x hfx))

/-- The heat integral without its normalising factor. -/
def heatInt (u0 : Plane → ℝ) (x : Plane) (t : ℝ) : ℝ :=
  ∫ y, Real.exp (-(‖x - y‖ ^ 2) / (4 * t)) * u0 y

def Ui (u0 : Plane → ℝ) : ℝ := ∫ y, u0 y

def mvec (u0 : Plane → ℝ) : Plane := ∫ y, u0 y • y

def Vi (u0 : Plane → ℝ) : ℝ := ∫ y, ‖y‖ ^ 2 * u0 y

/-- The second order remainder of the heat integral. -/
def rho (u0 : Plane → ℝ) (t : ℝ) (x : Plane) : ℝ :=
  heatInt u0 x t - Ui u0 + (‖x‖ ^ 2 * Ui u0 - 2 * ⟪x, mvec u0⟫ + Vi u0) / (4 * t)

lemma Q_eq {u0 : Plane → ℝ} (hu0c : Continuous u0) (hu0s : HasCompactSupport u0) (x : Plane) :
    ∫ y, ‖x - y‖ ^ 2 * u0 y = ‖x‖ ^ 2 * Ui u0 - 2 * ⟪x, mvec u0⟫ + Vi u0 := by
  have h1 : ∀ y, ‖x - y‖ ^ 2 * u0 y
      = (‖x‖ ^ 2 * u0 y - 2 * ⟪x, u0 y • y⟫) + ‖y‖ ^ 2 * u0 y := by
    intro y
    rw [norm_sub_sq_real, real_inner_smul_right]
    ring
  have i1 : Integrable (fun y => ‖x‖ ^ 2 * u0 y) := (intg hu0c hu0s).const_mul _
  have i2 : Integrable (fun y => 2 * ⟪x, u0 y • y⟫) :=
    intg (by fun_prop) (hcs_of hu0s (fun y hy => by simp [hy]))
  have i3 : Integrable (fun y => ‖y‖ ^ 2 * u0 y) :=
    intg (by fun_prop) (hcs_of hu0s (fun y hy => by simp [hy]))
  have i4 : Integrable (fun y : Plane => u0 y • y) :=
    (by fun_prop : Continuous (fun y : Plane => u0 y • y)).integrable_of_hasCompactSupport
      (hcs_of hu0s (fun y hy => by simp [hy]))
  simp_rw [h1]
  rw [integral_add, integral_sub, integral_const_mul, integral_const_mul, integral_inner i4]
  · rfl
  all_goals first | exact i1 | exact i2 | exact i3 | exact i1.sub i2

lemma rho_eq {u0 : Plane → ℝ} (hu0c : Continuous u0) (hu0s : HasCompactSupport u0) {t : ℝ}
    (x : Plane) :
    rho u0 t x = ∫ y, (Real.exp (-(‖x - y‖ ^ 2) / (4 * t)) - 1 + ‖x - y‖ ^ 2 / (4 * t)) * u0 y := by
  have h1 : ∀ y, (Real.exp (-(‖x - y‖ ^ 2) / (4 * t)) - 1 + ‖x - y‖ ^ 2 / (4 * t)) * u0 y
      = (Real.exp (-(‖x - y‖ ^ 2) / (4 * t)) * u0 y - u0 y)
        + (1 / (4 * t)) * (‖x - y‖ ^ 2 * u0 y) := by
    intro y; ring
  have i1 : Integrable (fun y => Real.exp (-(‖x - y‖ ^ 2) / (4 * t)) * u0 y) :=
    intg (by fun_prop) (hcs_of hu0s (fun y hy => by simp [hy]))
  have i2 : Integrable u0 := intg hu0c hu0s
  have i3 : Integrable (fun y => (1 / (4 * t)) * (‖x - y‖ ^ 2 * u0 y)) :=
    intg (by fun_prop) (hcs_of hu0s (fun y hy => by simp [hy]))
  simp_rw [h1]
  rw [integral_add, integral_sub, integral_const_mul, Q_eq hu0c hu0s x]
  · unfold rho heatInt Ui; ring
  all_goals first | exact i1 | exact i2 | exact i3 | exact i1.sub i2

lemma exp_rem (r t : ℝ) (ht : 25 / 4 ≤ t) (hr0 : 0 ≤ r) (hr : r ≤ 25) :
    |Real.exp (-r / (4 * t)) - 1 + r / (4 * t)| ≤ (25 / (4 * t)) ^ 2 := by
  have ht0 : 0 < 4 * t := by linarith
  have hs0 : 0 ≤ r / (4 * t) := div_nonneg hr0 ht0.le
  have hs1 : r / (4 * t) ≤ 25 / (4 * t) := by gcongr
  have h25 : 25 / (4 * t) ≤ 1 := by rw [div_le_one ht0]; linarith
  have habs : |(-(r / (4 * t)))| ≤ 1 := by rw [abs_neg, abs_of_nonneg hs0]; linarith
  have key := Real.abs_exp_sub_one_sub_id_le habs
  have e : -r / (4 * t) = -(r / (4 * t)) := neg_div _ _
  rw [e]
  have e2 : Real.exp (-(r / (4 * t))) - 1 + r / (4 * t)
      = Real.exp (-(r / (4 * t))) - 1 - (-(r / (4 * t))) := by ring
  rw [e2]
  calc _ ≤ (-(r / (4 * t))) ^ 2 := key
    _ = (r / (4 * t)) ^ 2 := by ring
    _ ≤ (25 / (4 * t)) ^ 2 := by gcongr

lemma rho_bound {u0 : Plane → ℝ} (hu0c : Continuous u0) (hu0s : HasCompactSupport u0)
    (hu0n : ∀ y, 0 ≤ u0 y) (husupp : ∀ y, u0 y ≠ 0 → ‖y‖ ≤ 2) {t : ℝ} (ht : 25 / 4 ≤ t)
    (x : Plane) (hx : ‖x‖ ≤ 3) :
    |rho u0 t x| ≤ (25 / (4 * t)) ^ 2 * Ui u0 := by
  rw [rho_eq hu0c hu0s x, ← Real.norm_eq_abs]
  have hb : ∀ y, ‖(Real.exp (-(‖x - y‖ ^ 2) / (4 * t)) - 1 + ‖x - y‖ ^ 2 / (4 * t)) * u0 y‖
      ≤ (25 / (4 * t)) ^ 2 * u0 y := by
    intro y
    by_cases hy : u0 y = 0
    · simp [hy]
    have hy2 := husupp y hy
    have hxy : ‖x - y‖ ≤ 5 := by linarith [norm_sub_le x y]
    have hr : ‖x - y‖ ^ 2 ≤ 25 := by nlinarith [norm_nonneg (x - y)]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hu0n y)]
    exact mul_le_mul_of_nonneg_right (exp_rem _ _ ht (sq_nonneg _) hr) (hu0n y)
  calc ‖∫ y, (Real.exp (-(‖x - y‖ ^ 2) / (4 * t)) - 1 + ‖x - y‖ ^ 2 / (4 * t)) * u0 y‖
      ≤ ∫ y, (25 / (4 * t)) ^ 2 * u0 y :=
        norm_integral_le_of_norm_le ((intg hu0c hu0s).const_mul _) (ae_of_all _ hb)
    _ = (25 / (4 * t)) ^ 2 * Ui u0 := integral_const_mul _ _

lemma kernel_le (x y : Plane) {t : ℝ} (ht : 0 < t) :
    Real.exp (-(‖x - y‖ ^ 2) / (4 * t)) ≤ 1 := by
  rw [Real.exp_le_one_iff]
  have : 0 ≤ ‖x - y‖ ^ 2 / (4 * t) := by positivity
  rw [neg_div]; linarith

lemma kernel_norm_le {u0 : Plane → ℝ} (hu0n : ∀ y, 0 ≤ u0 y) (x y : Plane) {t : ℝ}
    (ht : 0 < t) : ‖Real.exp (-(‖x - y‖ ^ 2) / (4 * t)) * u0 y‖ ≤ u0 y := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hu0n y), Real.abs_exp]
  exact mul_le_of_le_one_left (hu0n y) (kernel_le x y ht)

lemma heatInt_cont {u0 : Plane → ℝ} (hu0c : Continuous u0) (hu0s : HasCompactSupport u0)
    (hu0n : ∀ y, 0 ≤ u0 y) {t : ℝ} (ht : 0 < t) : Continuous (fun x => heatInt u0 x t) := by
  unfold heatInt
  exact continuous_of_dominated
    (fun x => (by fun_prop :
      Continuous (fun y => Real.exp (-(‖x - y‖ ^ 2) / (4 * t)) * u0 y)).aestronglyMeasurable)
    (fun x => ae_of_all _ (fun y => kernel_norm_le hu0n x y ht)) (intg hu0c hu0s)
    (ae_of_all _ (fun y => by fun_prop))

lemma heatInt_abs_le {u0 : Plane → ℝ} (hu0c : Continuous u0) (hu0s : HasCompactSupport u0)
    (hu0n : ∀ y, 0 ≤ u0 y) {t : ℝ} (ht : 0 < t) (x : Plane) : |heatInt u0 x t| ≤ Ui u0 := by
  rw [← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le (intg hu0c hu0s)
    (ae_of_all _ (fun y => kernel_norm_le hu0n x y ht))

lemma integral_odd {h : Plane → ℝ} (hodd : ∀ x, h (-x) = -h x) : ∫ x, h x = 0 := by
  have e := Measure.integral_comp_smul (volume : Measure Plane) h (-1)
  have e2 : ∫ x, h ((-1 : ℝ) • x) = -∫ x, h x := by
    simp_rw [neg_one_smul, hodd]
    exact integral_neg _
  rw [e2, finrank_euclideanSpace_fin] at e
  norm_num at e
  linarith

lemma integral_half {f : Plane → ℝ} : ∫ x, f ((1 / 2 : ℝ) • x) = 4 * ∫ x, f x := by
  rw [Measure.integral_comp_smul, finrank_euclideanSpace_fin]
  norm_num

/-- The main estimate: second order expansion of the heat pairing for large times. -/
lemma key {a u0 : Plane → ℝ} (hac : Continuous a) (has : HasCompactSupport a)
    (hae : ∀ x, a (-x) = a x) (ha0 : ∫ x, a x = 0) (hasupp : ∀ x, a x ≠ 0 → ‖x‖ ≤ 3)
    (hu0c : Continuous u0) (hu0s : HasCompactSupport u0) (hu0n : ∀ y, 0 ≤ u0 y)
    (husupp : ∀ y, u0 y ≠ 0 → ‖y‖ ≤ 2) {t : ℝ} (ht : 25 / 4 ≤ t) :
    ∫ x, a x * heatInt u0 x t ≤
      -(Ui u0 * ∫ x, a x * ‖x‖ ^ 2) / (4 * t) + (25 / (4 * t)) ^ 2 * Ui u0 * ∫ x, |a x| := by
  have ht0 : 0 < t := by linarith
  have hIc := heatInt_cont hu0c hu0s hu0n ht0
  have hrc : Continuous (fun x => rho u0 t x) := by unfold rho; fun_prop
  have hdec : ∀ x, a x * heatInt u0 x t = Ui u0 * a x + (-(Ui u0) / (4 * t)) * (a x * ‖x‖ ^ 2)
      + (2 / (4 * t)) * (a x * ⟪x, mvec u0⟫) + (-(Vi u0) / (4 * t)) * a x
      + a x * rho u0 t x := by
    intro x; unfold rho; ring
  have i1 : Integrable (fun x => Ui u0 * a x) := (intg hac has).const_mul _
  have i2 : Integrable (fun x => (-(Ui u0) / (4 * t)) * (a x * ‖x‖ ^ 2)) :=
    intg (by fun_prop) (hcs_of has (fun x hx => by simp [hx]))
  have i3 : Integrable (fun x => (2 / (4 * t)) * (a x * ⟪x, mvec u0⟫)) :=
    intg (by fun_prop) (hcs_of has (fun x hx => by simp [hx]))
  have i4 : Integrable (fun x => (-(Vi u0) / (4 * t)) * a x) := (intg hac has).const_mul _
  have i5 : Integrable (fun x => a x * rho u0 t x) :=
    intg (hac.mul hrc) (hcs_of has (fun x hx => by simp [hx]))
  have hodd : ∫ x, a x * ⟪x, mvec u0⟫ = 0 :=
    integral_odd (fun x => by simp only [hae, inner_neg_left]; ring)
  have hrem : ∫ x, a x * rho u0 t x ≤ (25 / (4 * t)) ^ 2 * Ui u0 * ∫ x, |a x| := by
    have hb : ∀ x, ‖a x * rho u0 t x‖ ≤ (25 / (4 * t)) ^ 2 * Ui u0 * |a x| := by
      intro x
      by_cases hx : a x = 0
      · simp [hx]
      rw [Real.norm_eq_abs, abs_mul]
      have := rho_bound hu0c hu0s hu0n husupp ht x (hasupp x hx)
      calc |a x| * |rho u0 t x| ≤ |a x| * ((25 / (4 * t)) ^ 2 * Ui u0) :=
            mul_le_mul_of_nonneg_left this (abs_nonneg _)
        _ = (25 / (4 * t)) ^ 2 * Ui u0 * |a x| := by ring
    calc ∫ x, a x * rho u0 t x ≤ ‖∫ x, a x * rho u0 t x‖ := Real.le_norm_self _
      _ ≤ ∫ x, (25 / (4 * t)) ^ 2 * Ui u0 * |a x| :=
          norm_integral_le_of_norm_le ((intg hac has).abs.const_mul _) (ae_of_all _ hb)
      _ = (25 / (4 * t)) ^ 2 * Ui u0 * ∫ x, |a x| := integral_const_mul _ _
  simp_rw [hdec]
  rw [integral_add, integral_add, integral_add, integral_add]
  · simp only [integral_const_mul]
    rw [ha0, hodd]
    have : (-(Ui u0) / (4 * t)) * ∫ x, a x * ‖x‖ ^ 2
        = -(Ui u0 * ∫ x, a x * ‖x‖ ^ 2) / (4 * t) := by ring
    linarith
  all_goals first
    | exact i1
    | exact i2
    | exact i3
    | exact i4
    | exact i5
    | exact i1.add i2
    | exact (i1.add i2).add i3
    | exact ((i1.add i2).add i3).add i4

lemma g_eq (a u0 : Plane → ℝ) (t : ℝ) :
    ∫ x, a x * heatSol u0 x t = (1 / (4 * Real.pi * t)) * ∫ x, a x * heatInt u0 x t := by
  have : ∀ x, a x * heatSol u0 x t = (1 / (4 * Real.pi * t)) * (a x * heatInt u0 x t) := by
    intro x; unfold heatSol heatInt; ring
  simp_rw [this]
  exact integral_const_mul _ _

lemma pair_abs_le {a u0 : Plane → ℝ} (hac : Continuous a) (has : HasCompactSupport a)
    (hu0c : Continuous u0) (hu0s : HasCompactSupport u0) (hu0n : ∀ y, 0 ≤ u0 y)
    {t : ℝ} (ht : 0 < t) :
    |∫ x, a x * heatInt u0 x t| ≤ Ui u0 * ∫ x, |a x| := by
  rw [← Real.norm_eq_abs]
  have hb : ∀ x, ‖a x * heatInt u0 x t‖ ≤ Ui u0 * |a x| := by
    intro x
    rw [Real.norm_eq_abs, abs_mul]
    calc |a x| * |heatInt u0 x t| ≤ |a x| * Ui u0 :=
          mul_le_mul_of_nonneg_left (heatInt_abs_le hu0c hu0s hu0n ht x) (abs_nonneg _)
      _ = Ui u0 * |a x| := by ring
  calc ‖∫ x, a x * heatInt u0 x t‖ ≤ ∫ x, Ui u0 * |a x| :=
        norm_integral_le_of_norm_le ((intg hac has).abs.const_mul _) (ae_of_all _ hb)
    _ = Ui u0 * ∫ x, |a x| := integral_const_mul _ _

/-! ## The explicit example -/

def φ0 : ContDiffBump (0 : Plane) := ⟨1, 3 / 2, by norm_num, by norm_num⟩

def cpt : Plane := EuclideanSpace.single 0 (7 / 4 : ℝ)

def ψ0 : ContDiffBump cpt := ⟨1 / 16, 1 / 8, by norm_num, by norm_num⟩

def aF (x : Plane) : ℝ := 1 / 4 * φ0 ((1 / 2 : ℝ) • x) - φ0 x

lemma φ0_zero {x : Plane} (hx : 3 / 2 ≤ ‖x‖) : φ0 x = 0 :=
  φ0.zero_of_le_dist (by rw [dist_zero_right]; exact hx)

lemma φ0_one {x : Plane} (hx : ‖x‖ ≤ 1) : φ0 x = 1 :=
  φ0.one_of_mem_closedBall (by rw [mem_closedBall, dist_zero_right]; exact hx)

lemma norm_half (x : Plane) : ‖(1 / 2 : ℝ) • x‖ = ‖x‖ / 2 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  ring

lemma ψ0_supp {x : Plane} (hx : ψ0 x ≠ 0) : 13 / 8 ≤ ‖x‖ ∧ ‖x‖ ≤ 15 / 8 := by
  have hmem : x ∈ Function.support ψ0 := hx
  rw [ψ0.support_eq, mem_ball, dist_eq_norm] at hmem
  have hr : ψ0.rOut = 1 / 8 := rfl
  rw [hr] at hmem
  have hc : ‖cpt‖ = 7 / 4 := by norm_num [cpt]
  constructor
  · have := norm_sub_norm_le cpt x
    rw [norm_sub_rev] at this
    linarith
  · have := norm_add_le (x - cpt) cpt
    rw [sub_add_cancel] at this
    linarith

lemma aF_psi (x : Plane) : aF x * ψ0 x = 1 / 4 * ψ0 x := by
  by_cases h : ψ0 x = 0
  · simp [h]
  obtain ⟨h1, h2⟩ := ψ0_supp h
  have e1 : φ0 x = 0 := φ0_zero (by linarith)
  have e2 : φ0 ((1 / 2 : ℝ) • x) = 1 := φ0_one (by rw [norm_half]; linarith)
  unfold aF
  rw [e1, e2]
  ring

lemma aF_supp {x : Plane} (hx : aF x ≠ 0) : ‖x‖ ≤ 3 := by
  by_contra h
  apply hx
  have h' : 3 < ‖x‖ := not_le.mp h
  have e1 : φ0 x = 0 := φ0_zero (by linarith)
  have e2 : φ0 ((1 / 2 : ℝ) • x) = 0 := φ0_zero (by rw [norm_half]; linarith)
  unfold aF
  rw [e1, e2]
  ring

lemma aF_cont : Continuous aF := by
  unfold aF
  exact (continuous_const.mul (φ0.continuous.comp (continuous_const_smul _))).sub φ0.continuous

lemma aF_smooth : ContDiff ℝ ∞ aF := by
  unfold aF
  exact (contDiff_const.mul (φ0.contDiff.comp (contDiff_const_smul _))).sub φ0.contDiff

lemma aF_hcs : HasCompactSupport aF :=
  HasCompactSupport.intro (isCompact_closedBall (0 : Plane) 3) (fun x hx => by
    by_contra h
    exact hx (by rw [mem_closedBall, dist_zero_right]; exact aF_supp h))

lemma aF_even (x : Plane) : aF (-x) = aF x := by
  unfold aF
  rw [smul_neg, φ0.neg, φ0.neg]

lemma φ0_half_int : Integrable (fun x : Plane => φ0 ((1 / 2 : ℝ) • x)) :=
  intg (φ0.continuous.comp (continuous_const_smul _))
    (φ0.hasCompactSupport.comp_smul (by norm_num))

lemma aF_int0 : ∫ x, aF x = 0 := by
  have h := integral_half (f := fun z => φ0 z)
  unfold aF
  rw [integral_sub (φ0_half_int.const_mul _) φ0.integrable, integral_const_mul, h]
  ring

lemma I2_pos : 0 < ∫ x, φ0 x * ‖x‖ ^ 2 := by
  have hc : Continuous (fun x : Plane => φ0 x * ‖x‖ ^ 2) :=
    φ0.continuous.mul (continuous_norm.pow 2)
  have hn : ‖(EuclideanSpace.single 0 (1 / 2 : ℝ) : Plane)‖ = 1 / 2 := by norm_num
  refine hc.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (x := EuclideanSpace.single 0 (1 / 2 : ℝ))
    (hcs_of φ0.hasCompactSupport (fun x hx => by simp [hx]))
    (by intro x; simp only [Pi.zero_apply]; exact mul_nonneg (φ0.nonneg' x) (sq_nonneg _)) ?_
  rw [φ0_one (by rw [hn]; norm_num), hn]
  norm_num

lemma A2_eq : ∫ x, aF x * ‖x‖ ^ 2 = 3 * ∫ x, φ0 x * ‖x‖ ^ 2 := by
  have hs : ∫ x, φ0 ((1 / 2 : ℝ) • x) * ‖x‖ ^ 2 = 16 * ∫ x, φ0 x * ‖x‖ ^ 2 := by
    have e : ∀ x : Plane, φ0 ((1 / 2 : ℝ) • x) * ‖x‖ ^ 2
        = 4 * (φ0 ((1 / 2 : ℝ) • x) * ‖(1 / 2 : ℝ) • x‖ ^ 2) := by
      intro x; rw [norm_half]; ring
    have h := integral_half (f := fun z => φ0 z * ‖z‖ ^ 2)
    simp_rw [e]
    rw [integral_const_mul, h]
    ring
  have e2 : ∀ x : Plane, aF x * ‖x‖ ^ 2
      = 1 / 4 * (φ0 ((1 / 2 : ℝ) • x) * ‖x‖ ^ 2) - φ0 x * ‖x‖ ^ 2 := by
    intro x; unfold aF; ring
  have j1 : Integrable (fun x : Plane => 1 / 4 * (φ0 ((1 / 2 : ℝ) • x) * ‖x‖ ^ 2)) :=
    intg (by
      have := φ0.continuous.comp (continuous_const_smul (1 / 2 : ℝ) : Continuous
        (fun x : Plane => (1 / 2 : ℝ) • x))
      exact continuous_const.mul (this.mul (continuous_norm.pow 2)))
      (hcs_of (φ0.hasCompactSupport.comp_smul (by norm_num : (1 / 2 : ℝ) ≠ 0))
        (fun x hx => by simp only [hx, zero_mul, mul_zero]))
  have j2 : Integrable (fun x : Plane => φ0 x * ‖x‖ ^ 2) :=
    intg (φ0.continuous.mul (continuous_norm.pow 2))
      (hcs_of φ0.hasCompactSupport (fun x hx => by simp [hx]))
  simp_rw [e2]
  rw [integral_sub j1 j2, integral_const_mul, hs]
  ring

lemma A2_pos : 0 < ∫ x, aF x * ‖x‖ ^ 2 := by
  rw [A2_eq]
  linarith [I2_pos]

lemma aF2_pos : 0 < ∫ x, aF x ^ 2 := by
  have hc : Continuous (fun x => aF x ^ 2) := aF_cont.pow 2
  have h0 : aF 0 = -3 / 4 := by
    unfold aF
    rw [smul_zero, φ0_one (by simp)]
    norm_num
  refine hc.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 0)
    (hcs_of aF_hcs (fun x hx => by simp [hx]))
    (by intro x; simp only [Pi.zero_apply]; positivity) ?_
  rw [h0]
  norm_num

def lam : ℝ := 4 * (∫ x, aF x ^ 2) / ∫ x, ψ0 x

def u0F (x : Plane) : ℝ := lam * ψ0 x

lemma ψ0_int_pos : 0 < ∫ x, ψ0 x := ψ0.integral_pos

lemma lam_pos : 0 < lam := by
  unfold lam
  have := aF2_pos
  have := ψ0_int_pos
  positivity

lemma u0F_cont : Continuous u0F := continuous_const.mul ψ0.continuous

lemma u0F_hcs : HasCompactSupport u0F :=
  hcs_of ψ0.hasCompactSupport (fun x hx => by simp [u0F, hx])

lemma u0F_nonneg (x : Plane) : 0 ≤ u0F x := mul_nonneg lam_pos.le (ψ0.nonneg' x)

lemma u0F_supp (y : Plane) (hy : u0F y ≠ 0) : ‖y‖ ≤ 2 := by
  have : ψ0 y ≠ 0 := by
    intro h
    apply hy
    simp [u0F, h]
  linarith [(ψ0_supp this).2]

lemma Ui_pos : 0 < Ui u0F := by
  unfold Ui u0F
  rw [integral_const_mul]
  exact mul_pos lam_pos ψ0_int_pos

lemma au0 : ∫ x, aF x * u0F x = ∫ x, aF x ^ 2 := by
  have e : ∀ x, aF x * u0F x = lam / 4 * ψ0 x := by
    intro x
    unfold u0F
    calc aF x * (lam * ψ0 x) = lam * (aF x * ψ0 x) := by ring
      _ = lam * (1 / 4 * ψ0 x) := by rw [aF_psi]
      _ = lam / 4 * ψ0 x := by ring
  simp_rw [e]
  rw [integral_const_mul]
  unfold lam
  have := ψ0_int_pos
  field_simp

/-- The final bookkeeping, purely on the real line. -/
lemma final_step (g J : ℝ → ℝ) (U A2 N : ℝ) (hU : 0 < U) (hA : 0 < A2) (hN : 0 ≤ N)
    (hgJ : ∀ t, g t = 1 / (4 * Real.pi * t) * J t)
    (hkey : ∀ t, 25 / 4 ≤ t → J t ≤ -(U * A2) / (4 * t) + (25 / (4 * t)) ^ 2 * U * N)
    (hbd : ∀ t, 0 < t → |J t| ≤ U * N) :
    ∃ t1 t2 : ℝ, 0 < t1 ∧ t1 < t2 ∧ g t1 < 0 ∧ g t1 < g t2 := by
  have hpi := Real.pi_pos
  obtain ⟨t1, ht1a, ht1b⟩ : ∃ t1 : ℝ, 25 / 4 ≤ t1 ∧ 625 * N < 4 * t1 * A2 := by
    refine ⟨25 / 4 + 625 * N / (4 * A2) + 1, ?_, ?_⟩
    · have : 0 ≤ 625 * N / (4 * A2) := div_nonneg (by linarith) (by linarith)
      linarith
    · have e1 : 4 * (25 / 4 + 625 * N / (4 * A2) + 1) * A2
          = 29 * A2 + 4 * (625 * N / (4 * A2)) * A2 := by ring
      have e2 : 4 * (625 * N / (4 * A2)) * A2 = 625 * N := by field_simp
      rw [e1, e2]
      linarith
  have ht1 : 0 < t1 := by linarith
  have hk := hkey t1 ht1a
  have hneg : -(U * A2) / (4 * t1) + (25 / (4 * t1)) ^ 2 * U * N < 0 := by
    have e : -(U * A2) / (4 * t1) + (25 / (4 * t1)) ^ 2 * U * N
        = U / (16 * t1 ^ 2) * (625 * N - 4 * t1 * A2) := by
      field_simp
      ring
    rw [e]
    exact mul_neg_of_pos_of_neg (by positivity) (by linarith)
  have hJ1 : J t1 < 0 := lt_of_le_of_lt hk hneg
  have hg1 : g t1 < 0 := by
    rw [hgJ]
    exact mul_neg_of_pos_of_neg (by positivity) hJ1
  have hpos : 0 < 4 * Real.pi * (-g t1) := by
    have : 0 < -g t1 := by linarith
    positivity
  have hq : 0 ≤ U * N / (4 * Real.pi * (-g t1)) := div_nonneg (by positivity) hpos.le
  obtain ⟨t2, ht2⟩ : ∃ t2 : ℝ, t2 = t1 + U * N / (4 * Real.pi * (-g t1)) + 1 := ⟨_, rfl⟩
  have ht12 : t1 < t2 := by rw [ht2]; linarith
  have h1 : U * N / (4 * Real.pi * (-g t1)) < t2 := by rw [ht2]; linarith
  refine ⟨t1, t2, ht1, ht12, hg1, ?_⟩
  have ht2p : 0 < t2 := by linarith
  have hbound := hbd t2 ht2p
  have h2 : U * N < t2 * (4 * Real.pi * (-g t1)) := (div_lt_iff₀ hpos).mp h1
  have h3 : 0 < 4 * Real.pi * t2 := by positivity
  have hsmall : 1 / (4 * Real.pi * t2) * (U * N) < -g t1 := by
    rw [div_mul_eq_mul_div, one_mul, div_lt_iff₀ h3]
    linarith
  have hg2 : -(1 / (4 * Real.pi * t2) * (U * N)) ≤ g t2 := by
    rw [hgJ t2]
    have h4 : 0 < 1 / (4 * Real.pi * t2) := by positivity
    have habs := abs_le.mp hbound
    have := mul_le_mul_of_nonneg_left habs.1 h4.le
    linarith
  linarith

end

end MO223745

open MO223745 in
theorem OMA.solution : type_of% @OMA.S_mo_223745.main := by
  refine ⟨u0F, aF, contDiff_const.mul ψ0.contDiff, u0F_hcs, u0F_nonneg, aF_smooth, aF_hcs,
    aF_int0, aF2_pos, au0, ?_⟩
  exact final_step (fun t => ∫ x, aF x * heatSol u0F x t) (fun t => ∫ x, aF x * heatInt u0F x t)
    (Ui u0F) (∫ x, aF x * ‖x‖ ^ 2) (∫ x, |aF x|) Ui_pos A2_pos
    (integral_nonneg (fun x => abs_nonneg _)) (fun t => g_eq aF u0F t)
    (fun t ht => key aF_cont aF_hcs aF_even aF_int0 (fun x hx => aF_supp hx) u0F_cont u0F_hcs
      u0F_nonneg u0F_supp ht)
    (fun t ht => pair_abs_le aF_cont aF_hcs u0F_cont u0F_hcs u0F_nonneg ht)
