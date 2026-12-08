import OMAStatements.S_mo_437108

open MeasureTheory Set Filter
open scoped ENNReal Topology ENat
open OMA.S_mo_437108
namespace OMA.MoPulses

abbrev dom (b : ℝ) : TopologicalSpace.Opens ℝ := ⟨Ioo 0 b, isOpen_Ioo⟩

theorem weak {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {b : ℝ} (hb : 0 < b) {f g : ℝ → E} (hd : ∀ x, HasDerivAt f (g x) x)
    (hg : Continuous g) : HasWeakDerivOn (dom b) f g := by
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  refine ⟨hf.locallyIntegrable.locallyIntegrableOn _, hg.locallyIntegrable.locallyIntegrableOn _, ?_⟩
  intro φ
  have hc : Continuous (deriv φ.toFun) := φ.contDiff.continuous_deriv (by simp)
  have h0 : φ.toFun 0 = 0 := by
    by_contra h
    exact (lt_irrefl 0) (φ.tsupport_subset (subset_tsupport _ h)).1
  have h1 : φ.toFun b = 0 := by
    by_contra h
    exact (lt_irrefl b) (φ.tsupport_subset (subset_tsupport _ h)).2
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x => φ.toFun x • f x) (a := 0) (b := b)
    (fun x _ => (φ.contDiff.differentiable (by simp) x).hasDerivAt.smul (hd x))
    (((φ.contDiff.continuous.smul hg).add (hc.smul hf)).intervalIntegrable 0 b)
  rw [h0, h1, zero_smul, zero_smul, sub_zero, intervalIntegral.integral_of_le hb.le] at H
  change (∫ x in Ioo 0 b, deriv φ.toFun x • f x) = -(∫ x in Ioo 0 b, φ.toFun x • g x)
  rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo]
  have hi₁ : Integrable (fun x => φ.toFun x • g x) (volume.restrict (Ioc 0 b)) := (φ.contDiff.continuous.smul hg).integrableOn_Ioc
  have hi₂ : Integrable (fun x => deriv φ.toFun x • f x) (volume.restrict (Ioc 0 b)) := (hc.smul hf).integrableOn_Ioc
  have HH := (integral_add hi₁ hi₂).symm.trans (show (∫ x in Ioc 0 b, φ.toFun x • g x + deriv φ.toFun x • f x) = 0 from H)
  rw [add_comm] at HH
  exact eq_neg_of_add_eq_zero_left HH

theorem weakCongr {b : ℝ} {f g f' g' : ℝ → ℝ} (h : HasWeakDerivOn (dom b) f g)
    (hf : f =ᵐ[spaceMeasure (dom b)] f') (hg : g =ᵐ[spaceMeasure (dom b)] g') :
    HasWeakDerivOn (dom b) f' g' := by
  refine ⟨h.1.congr hf, h.2.1.congr hg, fun φ => ?_⟩
  change (∫ x, deriv φ.toFun x • f' x ∂(spaceMeasure (dom b))) = -∫ x, φ.toFun x • g' x ∂(spaceMeasure (dom b))
  rw [← integral_congr_ae (hf.mono fun x hx => congrArg (deriv φ.toFun x • ·) hx),
    ← integral_congr_ae (hg.mono fun x hx => congrArg (φ.toFun x • ·) hx)]
  exact h.2.2 φ

noncomputable abbrev X := Lp ℝ 2 (spaceMeasure (dom 1))
instance : IsFiniteMeasure (spaceMeasure (dom 1)) := by
  constructor
  simp [spaceMeasure, Real.volume_Ioo]

theorem emem (k : ℝ) : MemLp (fun x : ℝ => Real.exp (k*x)) 2 (spaceMeasure (dom 1)) := by
  apply MemLp.of_bound (by fun_prop) (Real.exp |k|)
  change ∀ᵐ x ∂(volume.restrict (Ioo 0 1)), ‖Real.exp (k*x)‖ ≤ Real.exp |k|
  apply (ae_restrict_iff' measurableSet_Ioo).2
  exact Filter.Eventually.of_forall fun x hx => by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    calc
      k*x ≤ |k| * x := mul_le_mul_of_nonneg_right (le_abs_self _) hx.1.le
      _ ≤ |k| := mul_le_of_le_one_right (abs_nonneg _) hx.2.le

noncomputable def raw (k : ℝ) : X := (emem k).toLp _
noncomputable def mode (k : ℝ) : X := ‖raw k‖⁻¹ • raw k

theorem zero_ae : (fun x => (0 : X) x) =ᵐ[spaceMeasure (dom 1)] (fun _ => (0 : ℝ)) :=
  Lp.coeFn_zero (E := ℝ) (p := 2) (μ := spaceMeasure (dom 1))

theorem raw_ne (k : ℝ) : raw k ≠ 0 := by
  intro h
  have H := (emem k).coeFn_toLp
  change (fun x => (raw k) x) =ᵐ[_] _ at H
  rw [h] at H
  have z : ∀ᵐ x ∂(spaceMeasure (dom 1)), False := (zero_ae.symm.trans H).mono fun x hx => (Real.exp_pos (k*x)).ne' hx.symm
  have hz : (spaceMeasure (dom 1)) univ = 0 := by simpa only [ae_iff, not_false_eq_true, Set.ofPred_true] using z
  norm_num [spaceMeasure, Real.volume_Ioo] at hz

@[simp] theorem mode_norm (k : ℝ) : ‖mode k‖ = 1 := by
  rw [mode, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr (raw_ne k))]

theorem mode_ae (c k : ℝ) : (fun x => (c • mode k) x) =ᵐ[spaceMeasure (dom 1)]
    (fun x => c * ‖raw k‖⁻¹ * Real.exp (k*x)) := by
  change (fun x => (c • (‖raw k‖⁻¹ • raw k)) x) =ᵐ[_] _
  filter_upwards [Lp.coeFn_smul c (‖raw k‖⁻¹ • raw k), Lp.coeFn_smul (‖raw k‖⁻¹) (raw k), (emem k).coeFn_toLp] with x h1 h2 h3
  rw [h1]
  change c * (‖raw k‖⁻¹ • raw k) x = _
  rw [h2]
  change c * (‖raw k‖⁻¹ * (raw k) x) = _
  rw [show (raw k) x = _ from h3, mul_assoc]

theorem const_ae (a : ℝ) : (fun x => (a • raw 0) x) =ᵐ[spaceMeasure (dom 1)] (fun _ => a) := by
  filter_upwards [Lp.coeFn_smul a (raw 0), (emem 0).coeFn_toLp] with x h₁ h₂
  rw [h₁]
  change a * (raw 0) x = a
  rw [show (raw 0) x = Real.exp (0*x) from h₂]
  simp

theorem mode_weak (c k : ℝ) : HasWeakDerivOn (dom 1)
    (fun x => (c • mode k) x) (fun x => ((c*k) • mode k) x) := by
  apply weakCongr _ (mode_ae c k).symm (mode_ae (c*k) k).symm
  apply weak (b := 1) (by norm_num)
  · intro x
    have hm : HasDerivAt (fun y : ℝ => k*y) k x := by simpa using (hasDerivAt_id x).const_mul k
    have H := ((Real.hasDerivAt_exp (k*x)).comp x hm).const_mul (c * ‖raw k‖⁻¹)
    rw [show c*‖raw k‖⁻¹*(Real.exp (k*x)*k) = (c*k)*‖raw k‖⁻¹*Real.exp (k*x) by ring] at H
    exact H
  · fun_prop

theorem mode_pair (a b k : ℝ) (h : b = a*k) : HasWeakDerivOn (dom 1)
    (fun x => (a • mode k) x) (fun x => (b • mode k) x) := by rw [h]; exact mode_weak a k

theorem const_weak (a : ℝ) : HasWeakDerivOn (dom 1) (fun x => (a • raw 0) x) (fun x => (0 : X) x) := by
  apply weakCongr _ (const_ae a).symm zero_ae.symm
  exact weak (b := 1) (by norm_num) (fun x => hasDerivAt_const x a) continuous_const

theorem unique {f : ℝ → ℝ} {g g' : X}
    (hg : HasWeakDerivOn (dom 1) f (fun x => g x))
    (hg' : HasWeakDerivOn (dom 1) f (fun x => g' x)) : g = g' := by
  apply Lp.ext
  apply (ae_restrict_iff' (μ := volume) (p := fun x : ℝ => g x = g' x) measurableSet_Ioo).2
  have H := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (hg.2.1.sub hg'.2.1) (fun p hp hs ht => ?_)
  · filter_upwards [H] with x hx hxx
    exact sub_eq_zero.mp (hx hxx)
  · let φ : TestFunction (dom 1) ℝ ⊤ := ⟨p, hp, hs, ht⟩
    have he : (∫ x in Ioo 0 1, p x • g x) = ∫ x in Ioo 0 1, p x • g' x :=
      neg_injective ((hg.2.2 φ).symm.trans (hg'.2.2 φ))
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo 0 1)]
    · have hi (z : X) : Integrable (fun x => p x • z x) (volume.restrict (Ioo 0 1)) := by
        obtain ⟨C,hC⟩ := (isCompact_Icc.image hp.continuous.norm : IsCompact ((fun x => ‖p x‖) '' Icc (0:ℝ) 1)).bddAbove
        have hz : Integrable (fun x => z x) (spaceMeasure (dom 1)) := (Lp.memLp z).integrable (by norm_num)
        apply hz.bdd_smul C hp.continuous.aestronglyMeasurable
        filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo : MeasurableSet (Ioo (0:ℝ) 1))] with x hx
        exact hC ⟨x, Ioo_subset_Icc_self hx, rfl⟩
      simp only [Pi.sub_apply, smul_sub]
      exact (integral_sub (hi g) (hi g')).trans (sub_eq_zero.mpr he)
    · intro x hx
      have hz : p x = 0 := by
        by_contra h
        exact hx (ht (subset_tsupport _ h))
      simp [hz]

noncomputable def r (n : ℕ) : ℝ := (1/2)^n
noncomputable def d (n : ℕ) : ℝ := r n ^ 6 / 4
noncomputable def c (n : ℕ) : ℝ := 1 + r n
noncomputable def q (n : ℕ) (t : ℝ) : ℝ := (t - c n) / d n
noncomputable def I (n : ℕ) : Set ℝ := Ioo (c n - d n) (c n + d n)
noncomputable def k (n : ℕ) : ℝ := (r n ^ 4)⁻¹

theorem r_pos (n : ℕ) : 0 < r n := by unfold r; positivity
theorem r_le (n : ℕ) : r n ≤ 1 := by unfold r; exact pow_le_one₀ (by norm_num) (by norm_num)
theorem d_pos (n : ℕ) : 0 < d n := by unfold d; positivity [r_pos n]
theorem k_pos (n : ℕ) : 0 < k n := by unfold k; positivity [r_pos n]
theorem k_ge (n : ℕ) : 1 ≤ k n := by
  rw [k, one_le_inv₀ (by positivity [r_pos n])]
  exact pow_le_one₀ (r_pos n).le (r_le n)
theorem geom (C : ℝ) : Summable (fun n => C * r n) :=
  (summable_geometric_of_lt_one (by norm_num : 0 ≤ (1:ℝ)/2) (by norm_num)).mul_left C

theorem d_le (n : ℕ) : d n ≤ r n / 4 := by
  have h : r n ^ 6 ≤ r n ^ 1 := pow_le_pow_of_le_one (r_pos n).le (r_le n) (by norm_num)
  simp only [pow_one] at h
  unfold d
  linarith

theorem memI {n t} : t ∈ I n ↔ |q n t| < 1 := by
  rw [abs_lt, q, lt_div_iff₀ (d_pos n), div_lt_iff₀ (d_pos n)]
  change c n - d n < t ∧ t < c n + d n ↔ _
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

theorem insideI {n t} (h : t ∈ I n) : t ∈ Ioo 1 3 := by
  change c n - d n < t ∧ t < c n + d n at h
  unfold c at h
  exact ⟨by linarith [h.1, d_le n, r_pos n], by linarith [h.2, d_le n, r_le n]⟩

theorem uniqI {n m t} (hn : t ∈ I n) (hm : t ∈ I m) : n = m := by
  have H : ∀ {a b : ℕ}, a < b → c b + d b < c a - d a := by
    intro a b hab
    have h : r b ≤ r a / 2 := by
      have H : r b ≤ r (a+1) := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      simpa [r, pow_succ, div_eq_mul_inv] using H
    unfold c
    linarith [d_le a, d_le b, r_pos a]
  rcases lt_trichotomy n m with h | h | h
  · exact False.elim (not_lt_of_ge (le_of_lt ((H h).trans hn.1)) hm.2)
  · exact h
  · exact False.elim (not_lt_of_ge (le_of_lt ((H h).trans hm.1)) hn.2)

theorem sum_at {E : Type*} [AddCommMonoid E] [TopologicalSpace E] [T2Space E]
    (f : ℕ → ℝ → E) (hf : ∀ n t, t ∉ I n → f n t = 0) {n t} (hn : t ∈ I n) :
    (∑' m, f m t) = f n t := tsum_eq_single n fun m hm => hf m t (fun h => hm (uniqI h hn))

theorem sum_off {E : Type*} [AddCommMonoid E] [TopologicalSpace E] [T2Space E]
    (f : ℕ → ℝ → E) (hf : ∀ n t, t ∉ I n → f n t = 0) {t} (ht : ∀ n, t ∉ I n) :
    (∑' m, f m t) = 0 := by simp [fun n => hf n t (ht n)]

noncomputable def bump : ContDiffBump (0 : ℝ) := ⟨1/2, 1, by norm_num, by norm_num⟩
noncomputable def F (x : ℝ) : ℝ := bump x ^ 2
noncomputable def G (x : ℝ) : ℝ := 2 * bump x * deriv (fun y => bump y) x
noncomputable def K (n : ℕ) (t : ℝ) : ℝ := G (q n t) / (F (q n t) + r n ^ 2)

theorem boundF (x : ℝ) : ‖F x‖ ≤ 1 := by
  rw [F, norm_pow, Real.norm_eq_abs, abs_of_nonneg bump.nonneg]
  exact pow_le_one₀ bump.nonneg bump.le_one

theorem bDiff : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => bump x) := bump.contDiff (n := ⊤)
theorem hFG (x : ℝ) : HasDerivAt F (G x) x := by
  have H := (bDiff.differentiable (by simp) x).hasDerivAt.pow 2
  have hf : ((fun y : ℝ => bump y) ^ (2:ℕ)) = F := by
    funext y
    rfl
  rw [hf] at H
  simpa [G] using H

theorem conB' : Continuous (deriv fun x => bump x) := bDiff.continuous_deriv (by simp)
theorem conG : Continuous G := (continuous_const.mul bump.continuous).mul conB'
theorem conF : Continuous F := bump.continuous.pow 2
theorem conQ (n : ℕ) : Continuous (q n) := by unfold q; fun_prop

theorem den_pos (n : ℕ) (t : ℝ) : 0 < F (q n t) + r n ^ 2 := by unfold F; positivity [r_pos n]
theorem kCont (n : ℕ) : Continuous (K n) :=
  (conG.comp (conQ n)).div ((conF.comp (conQ n)).add continuous_const) (fun t => (den_pos n t).ne')

theorem bOff {x : ℝ} (hx : ¬ |x| < 1) : bump x = 0 := by
  apply bump.zero_of_le_dist
  simpa [bump, Real.dist_eq] using le_of_not_gt hx

theorem fgOff {n t} (ht : t ∉ I n) : F (q n t) = 0 ∧ G (q n t) = 0 := by
  have h := bOff (mt memI.mpr ht)
  simp [F, G, h]

theorem exists_G : ∃ x, |x| < 1 ∧ G x ≠ 0 := by
  by_contra! h
  have hz : ∀ x, deriv F x = 0 := by
    intro x
    rw [(hFG x).deriv]
    by_cases hx : |x| < 1
    · exact h x hx
    · simp [G, bOff hx]
  have H : F 0 = F 1 := is_const_of_deriv_eq_zero (fun x => (hFG x).differentiableAt) hz 0 1
  have hb1 := bOff (x := 1) (by norm_num)
  have hb0 : bump 0 = 1 := bump.one_of_mem_closedBall (by norm_num [bump, Metric.mem_closedBall])
  norm_num [F, hb0, hb1] at H

theorem boundB' : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖deriv (fun x => bump x) x‖ ≤ C := by
  have hs : HasCompactSupport (deriv fun x => bump x) := bump.hasCompactSupport.deriv
  obtain ⟨C,hC⟩ := (hs.image conB'.norm).bddAbove
  refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
  by_cases hx : x ∈ tsupport (deriv fun x => bump x)
  · exact (hC ⟨x,hx,rfl⟩).trans (le_max_left _ _)
  · have hz : deriv (fun x => bump x) x = 0 := by
      by_contra h
      exact hx (subset_tsupport _ h)
    simp [hz]

theorem boundG {C : ℝ} (hC : ∀ x, ‖deriv (fun x => bump x) x‖ ≤ C) (x : ℝ) : ‖G x‖ ≤ 2*C := by
  rw [G, norm_mul, norm_mul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2), Real.norm_eq_abs, abs_of_nonneg bump.nonneg]
  linarith [mul_le_mul_of_nonneg_right (bump.le_one (x := x)) (norm_nonneg (deriv (fun x => bump x) x)), hC x]

theorem boundK {C : ℝ} (hC : 0 ≤ C) (h : ∀ x, ‖deriv (fun x => bump x) x‖ ≤ C)
    (n : ℕ) (t : ℝ) : ‖K n t‖ ≤ C / r n := by
  rw [K, norm_div, Real.norm_eq_abs (F _ + _), abs_of_pos (den_pos n t), div_le_div_iff₀ (den_pos n t) (r_pos n)]
  rw [G, norm_mul, norm_mul]
  have hB : ‖bump (q n t)‖ = bump (q n t) := abs_of_nonneg bump.nonneg
  rw [show ‖(2:ℝ)‖ = 2 by norm_num, hB]
  have hmul := mul_le_mul_of_nonneg_right (h (q n t)) (show 0 ≤ 2 * bump (q n t) * r n by positivity [bump.nonneg (x := q n t), r_pos n])
  have hsq : 2 * bump (q n t) * r n ≤ F (q n t) + r n ^ 2 := by unfold F; nlinarith [sq_nonneg (bump (q n t) - r n)]
  linarith [mul_le_mul_of_nonneg_left hsq hC]

noncomputable def P (n j : ℕ) (t : ℝ) : X := (d n * (F (q n t) * r n ^ 4 * k n ^ j)) • mode (k n)
noncomputable def V (n j : ℕ) (t : ℝ) : X := (G (q n t) * r n ^ 4 * k n ^ j) • mode (k n)
noncomputable def R (n j : ℕ) (t : ℝ) : X := (r n ^ 2 * K n t * (r n ^ 4 * k n ^ j)) • mode (k n)
noncomputable def A (n : ℕ) (t : ℝ) : ℝ := 4 * r n ^ 2 * K n t
noncomputable def uJ (j : ℕ) (t : ℝ) : X := ∑' n, P n j t
noncomputable def vJ (j : ℕ) (t : ℝ) : X := ∑' n, V n j t
noncomputable def aJ (j : ℕ) (t : ℝ) : X := ∑' n, R n j t
noncomputable def aC (t : ℝ) : ℝ := ∑' n, A n t

theorem pOff (j n t) (h : t ∉ I n) : P n j t = 0 := by simp [P, (fgOff h).1]
theorem vOff (j n t) (h : t ∉ I n) : V n j t = 0 := by simp [V, (fgOff h).2]
theorem rOff (j n t) (h : t ∉ I n) : R n j t = 0 := by simp [R, K, (fgOff h).2]
theorem aOff (n t) (h : t ∉ I n) : A n t = 0 := by simp [A, K, (fgOff h).2]

theorem pBound {n j t m} (hj : j ≤ m) : ‖P n j t‖ ≤ d n * (r n ^ 4 * k n ^ m) := by
  rw [P, norm_smul, mode_norm, mul_one, norm_mul, norm_mul, norm_mul]
  rw [Real.norm_of_nonneg (d_pos n).le, Real.norm_of_nonneg (by positivity [r_pos n] : 0 ≤ r n ^ 4),
    Real.norm_of_nonneg (by positivity [k_pos n] : 0 ≤ k n ^ j)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (mul_le_of_le_one_left (by positivity [r_pos n]) (boundF _))
      (pow_le_pow_right₀ (k_ge n) hj) (by positivity [k_pos n]) (by positivity [r_pos n])) (d_pos n).le

theorem pBound2 {n j t} (hj : j ≤ 2) : ‖P n j t‖ ≤ r n := by
  refine (pBound hj).trans ?_
  have h : d n * (r n ^ 4 * k n ^ 2) = r n ^ 2 / 4 := by unfold d k; field_simp [(r_pos n).ne']
  rw [h]
  have H := mul_le_mul_of_nonneg_left (r_le n) (r_pos n).le
  nlinarith [r_pos n]

theorem vBound0 {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x, ‖deriv (fun x => bump x) x‖ ≤ C) (n : ℕ) (t : ℝ) : ‖V n 0 t‖ ≤ (2*C)*r n := by
  rw [V, pow_zero, mul_one, norm_smul, mode_norm, mul_one, norm_mul,
    Real.norm_of_nonneg (by positivity [r_pos n] : 0 ≤ r n ^ 4)]
  apply mul_le_mul (boundG h _) _ (by positivity [r_pos n]) (by positivity)
  calc
    r n ^ 4 ≤ r n ^ 1 := pow_le_pow_of_le_one (r_pos n).le (r_le n) (by norm_num)
    _ = _ := pow_one _

theorem derP (n j : ℕ) (t : ℝ) : HasDerivAt (P n j) (V n j t) t := by
  have hq : HasDerivAt (q n) (1 / d n) t := (hasDerivAt_id t |>.sub_const (c n)).div_const (d n)
  have H := (((hFG (q n t)).comp t hq).mul_const (r n ^ 4)).mul_const (k n ^ j)
  have H' := (H.const_mul (d n)).smul_const (mode (k n))
  have he : d n * (G (q n t) * (1 / d n) * r n ^ 4 * k n ^ j) = G (q n t) * r n ^ 4 * k n ^ j := by
    field_simp [(d_pos n).ne']
  rw [he] at H'
  exact H'

theorem pCont (n j : ℕ) : Continuous (P n j) := continuous_iff_continuousAt.mpr fun t => (derP n j t).continuousAt
theorem uCont {j : ℕ} (hj : j ≤ 2) : Continuous (uJ j) :=
  continuous_tsum (fun n => pCont n j) ((geom 1).congr fun _ => one_mul _) (fun _ _ => pBound2 hj)

theorem vCont : Continuous (vJ 0) := by
  obtain ⟨C,hC,h⟩ := boundB'
  exact continuous_tsum (fun n => (((conG.comp (conQ n)).mul continuous_const).mul continuous_const).smul continuous_const)
    (geom (2*C)) (vBound0 hC h)

theorem uDer (t : ℝ) : HasDerivAt (uJ 0) (vJ 0 t) t := by
  obtain ⟨C,hC,h⟩ := boundB'
  exact hasDerivAt_tsum (y₀ := 0) (geom (2*C)) (fun n x => derP n 0 x) (vBound0 hC h)
    (((geom 1).congr (fun _ => one_mul _)).of_norm_bounded (fun _ => pBound2 (by decide : 0 ≤ 2))) t

theorem aBound {C : ℝ} (hC : 0 ≤ C) (h : ∀ x, ‖deriv (fun x => bump x) x‖ ≤ C) (n : ℕ) (t : ℝ) :
    ‖A n t‖ ≤ (4*C)*r n := by
  rw [A, norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ 4 * r n ^ 2)]
  calc
    _ ≤ 4 * r n ^ 2 * (C / r n) := mul_le_mul_of_nonneg_left (boundK hC h n t) (by positivity)
    _ = _ := by field_simp [(r_pos n).ne']

theorem aCont : Continuous aC := by
  obtain ⟨C,hC,h⟩ := boundB'
  exact continuous_tsum (fun n => continuous_const.mul (kCont n)) (geom (4*C)) (aBound hC h)

theorem rBound {C : ℝ} (hC : 0 ≤ C) (h : ∀ x, ‖deriv (fun x => bump x) x‖ ≤ C)
    {n j t} (hj : j ≤ 1) : ‖R n j t‖ ≤ C*r n := by
  have hpow : r n ^ 4 * k n ^ j ≤ 1 := calc
    _ ≤ r n ^ 4 * k n ^ 1 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (k_ge n) hj) (by positivity)
    _ = 1 := by simp [k, mul_inv_cancel₀ (pow_ne_zero 4 (r_pos n).ne')]
  rw [R, norm_smul, mode_norm, mul_one, norm_mul, norm_mul,
    Real.norm_of_nonneg (by positivity : 0 ≤ r n ^ 2),
    Real.norm_of_nonneg (by positivity [k_pos n] : 0 ≤ r n ^ 4 * k n ^ j)]
  calc
    _ ≤ r n ^ 2 * (C / r n) * 1 := mul_le_mul (mul_le_mul_of_nonneg_left (boundK hC h n t) (by positivity)) hpow (by positivity [k_pos n]) (by positivity [r_pos n])
    _ = _ := by field_simp [(r_pos n).ne']

theorem rCont {j : ℕ} (hj : j ≤ 1) : Continuous (aJ j) := by
  obtain ⟨C,hC,h⟩ := boundB'
  exact continuous_tsum (fun n => ((continuous_const.mul (kCont n)).mul continuous_const).smul continuous_const)
    (geom C) (fun _ _ => rBound hC h hj)

theorem memU {j : ℕ} (hj : j ≤ 3) : MemLp (uJ j) 2 (timeMeasure 3) := by
  refine ⟨(StronglyMeasurable.tsum fun n => (pCont n j).stronglyMeasurable).aestronglyMeasurable, ?_⟩
  let B : ℕ → ℝ := fun n => (r n ^ 2)⁻¹ / 4
  let W : ℕ → ℝ → ℝ≥0∞ := fun n => (I n).indicator (fun _ => ENNReal.ofReal (B n ^ 2))
  have hw (n : ℕ) : Measurable (W n) := measurable_const.indicator measurableSet_Ioo
  have hb {n t} : ‖P n j t‖ ≤ B n := by
    refine (pBound hj).trans_eq ?_
    unfold B d k
    field_simp [(r_pos n).ne']
  have hpoint (t : ℝ) : ‖uJ j t‖ₑ ^ (2:ℝ) ≤ ∑' n, W n t := by
    by_cases H : ∃ n, t ∈ I n
    · obtain ⟨n,hn⟩ := H
      rw [uJ, sum_at _ (pOff j) hn]
      refine le_trans ?_ (ENNReal.le_tsum (f := fun m => W m t) n)
      rw [show W n t = _ from indicator_of_mem hn _, ← ofReal_norm, ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hb _)
    · rw [uJ, sum_off _ (pOff j) (fun n hn => H ⟨n,hn⟩)]
      simp
  have hvol (n : ℕ) : volume (I n) = ENNReal.ofReal (2*d n) := by rw [I, Real.volume_Ioo]; congr 1; ring
  have hsum : (∫⁻ t, ∑' n, W n t ∂volume) < ⊤ := by
    rw [lintegral_tsum (fun n => (hw n).aemeasurable)]
    have he (n : ℕ) : (∫⁻ t, W n t ∂volume) = ENNReal.ofReal (r n ^ 2 / 32) := by
      have hI : MeasurableSet (I n) := measurableSet_Ioo
      change (∫⁻ t, (I n).indicator (fun _ => ENNReal.ofReal (B n ^ 2)) t ∂volume) = _
      rw [lintegral_indicator_const hI, hvol, ← ENNReal.ofReal_mul (sq_nonneg _)]
      congr 1
      unfold B d
      field_simp [(r_pos n).ne']
      ring
    simp only [he]
    have hs : Summable (fun n => r n ^ 2 / 32) := by
      apply (geom (1/32)).of_nonneg_of_le (fun n => by positivity)
      intro n
      have H := mul_le_mul_of_nonneg_left (r_le n) (r_pos n).le
      nlinarith
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs]
    exact ENNReal.ofReal_lt_top
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  apply ENNReal.rpow_lt_top_of_nonneg (by positivity)
  exact ne_of_lt ((lintegral_mono_fn' Measure.restrict_le_self (fun t => by simpa using hpoint t)).trans_lt hsum)

noncomputable def U (m : ℕ) (t : ℝ) (j : Fin (m+1)) : X := uJ j t
noncomputable def coeff (i : Fin 5) (t : ℝ) (j : Fin 2) : X :=
  if i = 0 then if j = 0 then aC t • raw 0 else 0 else if i = 4 then aJ j t else 0

theorem weakZero : HasWeakDerivOn (dom 1) (fun x => (0 : X) x) (fun x => (0 : X) x) := by simpa using const_weak 0

set_option maxHeartbeats 1200000 in
theorem SobU (m : ℕ) (t : ℝ) : IsSobolevTuple (dom 1) m (U m t) := by
  intro j
  change HasWeakDerivOn (dom 1) (fun x => (uJ j t) x) (fun x => (uJ (j.val+1) t) x)
  by_cases H : ∃ n, t ∈ I n
  · obtain ⟨n, hn⟩ := H
    rw [uJ, sum_at _ (pOff j.val) hn, uJ, sum_at _ (pOff (j.val+1)) hn]
    unfold P
    apply mode_pair
    rw [pow_succ]
    ring
  · rw [uJ, sum_off _ (pOff j.val) (fun n h => H ⟨n,h⟩), uJ, sum_off _ (pOff (j.val+1)) (fun n h => H ⟨n,h⟩)]
    exact weakZero

set_option maxHeartbeats 1200000 in
theorem weakV (t : ℝ) : HasWeakDerivOn (dom 1) (fun x => (vJ 0 t) x) (fun x => (vJ 1 t) x) := by
  by_cases H : ∃ n, t ∈ I n
  · obtain ⟨n,hn⟩ := H
    rw [vJ, sum_at _ (vOff 0) hn, vJ, sum_at _ (vOff 1) hn]
    unfold V
    apply mode_pair
    ring
  · rw [vJ, sum_off _ (vOff 0) (fun n h => H ⟨n,h⟩), vJ, sum_off _ (vOff 1) (fun n h => H ⟨n,h⟩)]
    exact weakZero

set_option maxHeartbeats 1200000 in
theorem weakR (t : ℝ) : HasWeakDerivOn (dom 1) (fun x => (aJ 0 t) x) (fun x => (aJ 1 t) x) := by
  by_cases H : ∃ n, t ∈ I n
  · obtain ⟨n,hn⟩ := H
    rw [aJ, sum_at _ (rOff 0) hn, aJ, sum_at _ (rOff 1) hn]
    unfold R
    apply mode_pair
    ring
  · rw [aJ, sum_off _ (rOff 0) (fun n h => H ⟨n,h⟩), aJ, sum_off _ (rOff 1) (fun n h => H ⟨n,h⟩)]
    exact weakZero

set_option maxHeartbeats 1200000 in
theorem coeff_cont (i : Fin 5) : ContinuousSobolevOn (Ω := dom 1) (k := 1) (coeff i) (Ioo 0 3) := by
  constructor
  · refine (continuous_pi fun j => ?_).continuousOn
    fin_cases i <;> fin_cases j <;> simp [coeff] <;>
      first | exact aCont.smul continuous_const | exact rCont (by decide) | exact continuous_const
  · intro t _ j
    fin_cases i <;> fin_cases j <;> simp [coeff] <;>
      first | exact const_weak _ | exact weakR _ | exact weakZero

theorem pulsePDE (t : ℝ) : ∀ᵐ x ∂(spaceMeasure (dom 1)),
    (vJ 0 t) x = (aC t • raw 0) x * (uJ 2 t) x + (aJ 0 t) x := by
  by_cases H : ∃ n, t ∈ I n
  · obtain ⟨n,hn⟩ := H
    rw [vJ, sum_at _ (vOff 0) hn, aC, sum_at _ aOff hn,
      uJ, sum_at _ (pOff 2) hn, aJ, sum_at _ (rOff 0) hn]
    simp only [V, P, R, pow_zero, mul_one]
    filter_upwards [mode_ae (G (q n t) * r n ^ 4) (k n), const_ae (A n t),
      mode_ae (d n * (F (q n t) * r n ^ 4 * k n ^ 2)) (k n),
      mode_ae (r n ^ 2 * K n t * r n ^ 4) (k n)] with x hv ha hu hr
    rw [hv, ha, hu, hr]
    unfold A K d k
    field_simp [(r_pos n).ne', (den_pos n t).ne']
  · have h (n : ℕ) : t ∉ I n := fun hn => H ⟨n,hn⟩
    rw [vJ, sum_off _ (vOff 0) h, aC, sum_off _ aOff h,
      uJ, sum_off _ (pOff 2) h, aJ, sum_off _ (rOff 0) h, zero_smul]
    filter_upwards [zero_ae] with x hx
    rw [hx]
    simp

theorem ae_time {E : Type*} [TopologicalSpace E] [T2Space E] {f g : ℝ → E}
    (hf : ContinuousOn f (Ioo 0 3)) (hg : ContinuousOn g (Ioo 0 3))
    (h : f =ᵐ[timeMeasure 3] g) : EqOn f g (Ioo 0 3) := by
  let s := Ioo (0:ℝ) 3
  let D := {t | t ∈ s ∧ f t ≠ g t}
  have ho : IsOpen D := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    have hs : s ∈ 𝓝 t := isOpen_Ioo.mem_nhds ht.1
    have hp := ((hf t ht.1).continuousAt hs).prodMk ((hg t ht.1).continuousAt hs)
    have hne : (f t, g t) ∈ (diagonal E)ᶜ := ht.2
    exact Filter.Eventually.and hs (hp.eventually (isClosed_diagonal.isOpen_compl.mem_nhds hne))
  have hh := (ae_restrict_iff' (p := fun t => f t = g t) (μ := volume) measurableSet_Ioo).1 h
  have H : volume D = 0 := by
    rw [ae_iff] at hh
    simpa only [D, s, Classical.not_imp] using hh
  intro t ht
  by_contra hn
  exact (ho.measure_pos volume ⟨t, ht, hn⟩).ne' H

set_option maxHeartbeats 1200000 in
theorem noW (w : ℝ → Fin 2 → X) (hw : ContinuousSobolevOn (Ω := dom 1) (k := 1) w (Ioo 0 3))
    (he : ∀ᵐ t ∂(timeMeasure 3), w t 0 = vJ 0 t) : False := by
  have wc (j : Fin 2) : ContinuousOn (fun t => w t j) (Ioo 0 3) := (continuous_apply j).comp_continuousOn hw.1
  have w0 := ae_time (wc 0) vCont.continuousOn he
  have w1 (t : ℝ) (ht : t ∈ Ioo 0 3) : w t 1 = vJ 1 t := by
    apply unique (f := fun x => (vJ 0 t) x) _ (weakV t)
    have HH := hw.2 t ht (0 : Fin 1)
    change HasWeakDerivOn (dom 1) (fun x => (w t 0) x) (fun x => (w t 1) x) at HH
    have hz : w t 0 = vJ 0 t := w0 ht
    rw [hz] at HH
    exact HH
  have h1 : w 1 1 = 0 := by
    rw [w1 1 (by norm_num), vJ, sum_off _ (vOff 1)]
    exact fun _ hn => (lt_irrefl 1) (insideI hn).1
  obtain ⟨x,hx,hg⟩ := exists_G
  let s (n : ℕ) := c n + d n * x
  have hq n : q n (s n) = x := by unfold q s; rw [add_sub_cancel_left, mul_div_cancel_left₀ _ (d_pos n).ne']
  have hs n : s n ∈ I n := memI.mpr (by rw [hq]; exact hx)
  have hs' (n : ℕ) : s n ∈ Ioo 0 3 := ⟨by linarith [(insideI (hs n)).1], (insideI (hs n)).2⟩
  have hr : Tendsto r atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hd : Tendsto d atTop (𝓝 0) := by
    change Tendsto (fun n => r n ^ 6 / 4) atTop (𝓝 0)
    simpa using (hr.pow 6).div_const (4:ℝ)
  have ht : Tendsto s atTop (𝓝 1) := by
    simpa [s, c] using ((tendsto_const_nhds (x := (1:ℝ))).add hr).add (hd.mul_const x)
  have hc : Tendsto (fun n => ‖w (s n) 1‖) atTop (𝓝 0) := by
    have hin : (1:ℝ) ∈ Ioo 0 3 := by norm_num
    have H := (wc 1 1 hin).continuousAt (isOpen_Ioo.mem_nhds hin)
    simpa [h1, Function.comp_def] using (H.tendsto.comp ht).norm
  have hconst (n : ℕ) : ‖w (s n) 1‖ = ‖G x‖ := by
    rw [w1 _ (hs' n), vJ, sum_at _ (vOff 1) (hs n), V, hq, norm_smul, mode_norm, mul_one, pow_one]
    rw [mul_assoc, k, mul_inv_cancel₀ (pow_ne_zero _ (r_pos n).ne'), mul_one]
  have hz := tendsto_nhds_unique hc (show Tendsto (fun n => ‖w (s n) 1‖) atTop (𝓝 ‖G x‖) by simpa only [hconst] using tendsto_const_nhds)
  exact hg (norm_eq_zero.mp hz.symm)

set_option maxHeartbeats 1200000 in
theorem pdeAll : ∀ᵐ t ∂(volume.restrict (Icc (0:ℝ) 3)), ∀ᵐ x ∂(spaceMeasure (dom 1)),
      (vJ 0 t) x = (coeff 0 t 0) x * (U 2 t 2) x + (coeff 1 t 0) x * (U 2 t 1) x +
        (coeff 2 t 0) x * (U 2 t 0) x + (coeff 3 t 0) x * ((U 2 t 0) x)^2 + (coeff 4 t 0) x := by
  apply Filter.Eventually.of_forall
  intro t
  filter_upwards [pulsePDE t, zero_ae] with x h₁ h₀
  change (vJ 0 t) x = (aC t • raw 0) x * (uJ 2 t) x + (0 : X) x * (uJ 1 t) x +
      (0 : X) x * (uJ 0 t) x + (0 : X) x * ((uJ 0 t) x)^2 + (aJ 0 t) x
  rw [h₀]
  simpa only [zero_mul, add_zero] using h₁

end OMA.MoPulses

open OMA.MoPulses

set_option maxHeartbeats 4000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_437108.main) := by
  intro h
  have hc : Continuous (U 2) := by
    apply continuous_pi
    intro j
    exact uCont (show j.val ≤ 2 by omega)
  have hu : ContinuousSobolevOn (Ω := dom 1) (k := 2) (U 2) (Ioo 0 3) :=
    ⟨hc.continuousOn, fun t _ => SobU 2 t⟩
  have hu3 : MemLp (U 3) 2 (timeMeasure 3) := memLp_pi_iff.mpr (fun j => memU (by omega : j.val ≤ 3))
  have conn : IsConnected ((dom 1 : TopologicalSpace.Opens ℝ) : Set ℝ) :=
    (convex_Ioo (0:ℝ) 1).isConnected ⟨1/2, by norm_num⟩
  have bd : Bornology.IsBounded ((dom 1 : TopologicalSpace.Opens ℝ) : Set ℝ) := Metric.isBounded_Ioo (0:ℝ) 1
  have hT : 0 < (3:ℝ) := by norm_num
  have hv : HasWeakDerivOn (dom 3) (uJ 0) (vJ 0) := weak hT uDer vCont
  obtain ⟨w, hw, he⟩ := h (dom 1) conn bd 3 hT (U 2) coeff (vJ 0) hu
    ⟨U 3, hu3, Filter.Eventually.of_forall fun t => ⟨SobU 3 t, fun j => rfl⟩⟩ coeff_cont hv pdeAll
  exact noW w hw he
