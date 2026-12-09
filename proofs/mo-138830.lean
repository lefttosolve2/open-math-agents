import OMAStatements.S_mo_138830

open OMA.S_mo_138830
open Filter MeasureTheory Topology

/-- generic termwise derivative of a power series with a summability hypothesis -/
lemma powser_hasDerivAt (c : ℕ → ℝ)
    (hc : ∀ R : ℝ, 0 ≤ R → Summable (fun n : ℕ => |c (n + 1)| * ((n : ℝ) + 1) * R ^ n)) (s : ℝ) :
    HasDerivAt (fun x => ∑' n, c n * x ^ n) (∑' n, c (n + 1) * ((n : ℝ) + 1) * s ^ n) s := by
  set R : ℝ := |s| + 1 with hR
  have hR0 : 0 ≤ R := by positivity
  have hu : Summable (fun n : ℕ => |c n| * (n : ℝ) * R ^ (n - 1)) := by
    rw [← summable_nat_add_iff 1]
    simpa using hc R hR0
  have hs : s ∈ Metric.ball (0 : ℝ) R := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]; linarith
  have h := hasDerivAt_tsum_of_isPreconnected (g := fun (n : ℕ) (x : ℝ) => c n * x ^ n)
    (g' := fun (n : ℕ) (x : ℝ) => c n * ((n : ℝ) * x ^ (n - 1))) (u := fun n : ℕ => |c n| * (n : ℝ) * R ^ (n - 1))
    (t := Metric.ball (0 : ℝ) R) (y₀ := 0) hu Metric.isOpen_ball (convex_ball (0 : ℝ) R).isPreconnected
    (fun n y _ => (hasDerivAt_pow n y).const_mul (c n))
    (fun n y hy => by
      have hy' : |y| ≤ R := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hy; exact hy.le
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, Nat.abs_cast, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      exact pow_le_pow_left₀ (abs_nonneg _) hy' _)
    (Metric.mem_ball_self (by rw [hR]; positivity)) (by
      refine summable_of_ne_finset_zero (s := {0}) ?_
      intro b hb
      have : b ≠ 0 := by simpa using hb
      simp [this]) hs
  refine h.congr_deriv ?_
  have hsum : Summable (fun n : ℕ => c n * ((n : ℝ) * s ^ (n - 1))) := by
    refine Summable.of_norm_bounded hu (fun n => ?_)
    have hy' : |s| ≤ R := by rw [hR]; linarith
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, Nat.abs_cast, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    exact pow_le_pow_left₀ (abs_nonneg _) hy' _
  rw [Summable.tsum_eq_zero_add hsum]
  simp [mul_assoc]


/-- coefficient family: `e_j(n) = q^(n+j) / (n! (n+j)!)` -/
noncomputable def eC (q : ℝ) (j n : ℕ) : ℝ := q ^ (n + j) / ((n.factorial : ℝ) * ((n + j).factorial : ℝ))

noncomputable def Fs (q : ℝ) (j : ℕ) (s : ℝ) : ℝ := ∑' n, eC q j n * s ^ n

lemma eC_succ (q : ℝ) (j n : ℕ) : eC q j (n + 1) * ((n : ℝ) + 1) = eC q (j + 1) n := by
  unfold eC
  have h1 : (n + 1 + j) = (n + j) + 1 := by omega
  have h2 : (n + (j + 1)) = (n + j) + 1 := by omega
  rw [h1, h2, Nat.factorial_succ n, Nat.factorial_succ (n + j)]
  have hn : (n.factorial : ℝ) ≠ 0 := by positivity
  have hnj : ((n + j).factorial : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp

lemma eC_abs_le (q : ℝ) (hq : 0 ≤ q) (j n : ℕ) :
    |eC q j n| ≤ q ^ j * (q ^ n / (n.factorial : ℝ)) := by
  unfold eC
  have hn : (0 : ℝ) < n.factorial := by positivity
  have hnj : (1 : ℝ) ≤ ((n + j).factorial : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [abs_of_nonneg (by positivity), pow_add]
  have : q ^ n * q ^ j / (↑n.factorial * ↑(n + j).factorial) =
      q ^ j * (q ^ n / ↑n.factorial) / ((n + j).factorial : ℝ) := by
    field_simp
  rw [this]
  have hpos : 0 ≤ q ^ j * (q ^ n / (n.factorial : ℝ)) := by positivity
  exact div_le_self hpos hnj

lemma eC_summable (q : ℝ) (hq : 0 ≤ q) (j : ℕ) (s : ℝ) : Summable (fun n => eC q j n * s ^ n) := by
  have hs : Summable (fun n : ℕ => q ^ j * ((q * |s|) ^ n / (n.factorial : ℝ))) :=
    (Real.summable_pow_div_factorial (q * |s|)).mul_left _
  refine Summable.of_norm_bounded hs (fun n => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  have := eC_abs_le q hq j n
  calc |eC q j n| * |s| ^ n ≤ (q ^ j * (q ^ n / (n.factorial : ℝ))) * |s| ^ n :=
        mul_le_mul_of_nonneg_right this (by positivity)
    _ = q ^ j * ((q * |s|) ^ n / (n.factorial : ℝ)) := by rw [mul_pow]; ring

lemma Fs_hasDerivAt (q : ℝ) (hq : 0 ≤ q) (j : ℕ) (s : ℝ) :
    HasDerivAt (Fs q j) (Fs q (j + 1) s) s := by
  have h := powser_hasDerivAt (eC q j) (fun R _hR => by
    have hs : Summable (fun n : ℕ => q ^ (j + 1) * ((q * R) ^ n / (n.factorial : ℝ))) :=
      (Real.summable_pow_div_factorial (q * R)).mul_left _
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hs
    have e := eC_succ q j n
    have hnn : 0 ≤ eC q j (n + 1) := by unfold eC; positivity
    have habs : |eC q j (n + 1)| * ((n : ℝ) + 1) = eC q (j + 1) n := by
      rw [← e, abs_of_nonneg hnn]
    rw [habs]
    have := eC_abs_le q hq (j + 1) n
    rw [abs_of_nonneg (by unfold eC; positivity)] at this
    calc eC q (j + 1) n * R ^ n ≤ (q ^ (j + 1) * (q ^ n / (n.factorial : ℝ))) * R ^ n :=
          mul_le_mul_of_nonneg_right this (by positivity)
      _ = q ^ (j + 1) * ((q * R) ^ n / (n.factorial : ℝ)) := by rw [mul_pow]; ring) s
  have e : (fun n : ℕ => eC q j (n + 1) * ((n : ℝ) + 1) * s ^ n) = fun n => eC q (j + 1) n * s ^ n := by
    funext n; rw [eC_succ]
  rw [e] at h
  exact h

lemma Fs_deriv (q : ℝ) (hq : 0 ≤ q) (j : ℕ) : deriv (Fs q j) = Fs q (j + 1) := by
  funext s; exact (Fs_hasDerivAt q hq j s).deriv

lemma Fs_contDiff (q : ℝ) (hq : 0 ≤ q) : ∀ n : ℕ, ∀ j : ℕ, ContDiff ℝ n (Fs q j) := by
  intro n
  induction n with
  | zero =>
    intro j
    have hc : Continuous (Fs q j) := continuous_iff_continuousAt.mpr
      (fun s => (Fs_hasDerivAt q hq j s).continuousAt)
    rw [Nat.cast_zero]
    exact contDiff_zero.mpr hc
  | succ n ih =>
    intro j
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨fun s => (Fs_hasDerivAt q hq j s).differentiableAt, fun h => by simp at h, ?_⟩
    rw [Fs_deriv q hq j]
    exact ih (j + 1)


lemma eC_rel (q : ℝ) (n : ℕ) : eC q 2 n + eC q 1 (n + 1) = q * eC q 0 (n + 1) := by
  unfold eC
  have h1 : (n + 2) = (n + 1) + 1 := by omega
  have h2 : (n + 1 + 1) = (n + 1) + 1 := rfl
  have h3 : (n + 1 + 0) = n + 1 := by omega
  rw [h3, h1, Nat.factorial_succ (n + 1), Nat.factorial_succ n]
  have hn : (n.factorial : ℝ) ≠ 0 := by positivity
  push_cast
  have hn2 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hn3 : ((n : ℝ) + 1 + 1) ≠ 0 := by positivity
  field_simp
  ring

lemma Fs_ode (q : ℝ) (hq : 0 ≤ q) (s : ℝ) : s * Fs q 2 s + Fs q 1 s = q * Fs q 0 s := by
  unfold Fs
  have s0 := (eC_summable q hq 0 s).tsum_eq_zero_add
  have s1 := (eC_summable q hq 1 s).tsum_eq_zero_add
  rw [s0, s1, ← tsum_mul_left]
  have a2 : Summable (fun n : ℕ => s * (eC q 2 n * s ^ n)) := (eC_summable q hq 2 s).mul_left s
  have a1 : Summable (fun n : ℕ => eC q 1 (n + 1) * s ^ (n + 1)) :=
    (summable_nat_add_iff 1).mpr (eC_summable q hq 1 s)
  have a0 : Summable (fun n : ℕ => eC q 0 (n + 1) * s ^ (n + 1)) :=
    (summable_nat_add_iff 1).mpr (eC_summable q hq 0 s)
  have e0 : eC q 1 0 = q * eC q 0 0 := by simp [eC]
  have key : ∀ n : ℕ, s * (eC q 2 n * s ^ n) + eC q 1 (n + 1) * s ^ (n + 1)
      = q * (eC q 0 (n + 1) * s ^ (n + 1)) := by
    intro n
    have := eC_rel q n
    rw [pow_succ]
    calc s * (eC q 2 n * s ^ n) + eC q 1 (n + 1) * (s ^ n * s) = (eC q 2 n + eC q 1 (n + 1)) * (s ^ n * s) := by ring
      _ = _ := by rw [this]; ring
  have : ∑' n : ℕ, s * (eC q 2 n * s ^ n) + (eC q 1 0 * s ^ 0 + ∑' n : ℕ, eC q 1 (n + 1) * s ^ (n + 1))
      = (∑' n : ℕ, s * (eC q 2 n * s ^ n) + ∑' n : ℕ, eC q 1 (n + 1) * s ^ (n + 1)) + eC q 1 0 * s ^ 0 := by ring
  rw [this, ← Summable.tsum_add a2 a1]
  simp_rw [key]
  rw [tsum_mul_left, e0]
  simp
  ring


noncomputable def VV (q : ℝ) (x : R2) : ℝ := Fs q 0 (‖x‖ ^ 2)

lemma VV_hasFDerivAt (q : ℝ) (hq : 0 ≤ q) (x : R2) :
    HasFDerivAt (VV q) (Fs q 1 (‖x‖ ^ 2) • ((2 : ℕ) • (innerSL ℝ x))) x := by
  have h1 := hasStrictFDerivAt_norm_sq (F := R2) x
  have h2 := (Fs_hasDerivAt q hq 0 (‖x‖ ^ 2)).comp_hasFDerivAt x h1.hasFDerivAt
  exact h2

lemma VV_partial (q : ℝ) (hq : 0 ≤ q) (i : Fin 2) :
    partialDeriv i (VV q) = fun x => 2 * Fs q 1 (‖x‖ ^ 2) * x i := by
  funext x
  unfold partialDeriv basisVec
  rw [(VV_hasFDerivAt q hq x).fderiv]
  simp [innerSL_apply_apply ℝ, EuclideanSpace.inner_single_right]
  ring

lemma VV_partial2 (q : ℝ) (hq : 0 ≤ q) (i : Fin 2) (x : R2) :
    partialDeriv i (partialDeriv i (VV q)) x = 4 * Fs q 2 (‖x‖ ^ 2) * (x i) ^ 2 + 2 * Fs q 1 (‖x‖ ^ 2) := by
  rw [VV_partial q hq i]
  unfold partialDeriv basisVec
  have h1 := hasStrictFDerivAt_norm_sq (F := R2) x
  have h2 := (Fs_hasDerivAt q hq 1 (‖x‖ ^ 2)).comp_hasFDerivAt x h1.hasFDerivAt
  have h3 : HasFDerivAt (fun y : R2 => 2 * Fs q 1 (‖y‖ ^ 2) * y i) _ x :=
    (h2.const_mul 2).mul ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt (x := x))
  rw [h3.fderiv]
  simp [innerSL_apply_apply ℝ, EuclideanSpace.inner_single_right]
  ring

lemma VV_laplacian (q : ℝ) (hq : 0 ≤ q) (x : R2) :
    laplacian2D (VV q) x = 4 * q * VV q x := by
  unfold laplacian2D
  simp_rw [VV_partial2 q hq]
  have hn : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]
  have := Fs_ode q hq (‖x‖ ^ 2)
  rw [Fin.sum_univ_two]
  unfold VV
  have e : 4 * Fs q 2 (‖x‖ ^ 2) * x 0 ^ 2 + 2 * Fs q 1 (‖x‖ ^ 2) + (4 * Fs q 2 (‖x‖ ^ 2) * x 1 ^ 2 + 2 * Fs q 1 (‖x‖ ^ 2))
      = 4 * (‖x‖ ^ 2 * Fs q 2 (‖x‖ ^ 2) + Fs q 1 (‖x‖ ^ 2)) := by
    rw [hn]; ring
  rw [e, this]; ring

lemma VV_contDiff (q : ℝ) (hq : 0 ≤ q) : ContDiff ℝ 2 (VV q) :=
  (Fs_contDiff q hq 2 0).comp (contDiff_norm_sq ℝ)


lemma VV_normal (q : ℝ) (hq : 0 ≤ q) (a : ℝ) (ha : 0 < a) (x : R2) (hx : ‖x‖ = a) :
    outwardNormalDeriv a (VV q) x = 2 * a * Fs q 1 (a ^ 2) := by
  unfold outwardNormalDeriv
  rw [(VV_hasFDerivAt q hq x).fderiv]
  simp [innerSL_apply_apply ℝ, hx]
  field_simp

lemma Fs_pos (q : ℝ) (hq : 0 < q) (j : ℕ) (s : ℝ) (hs : 0 ≤ s) : 0 < Fs q j s := by
  unfold Fs
  refine (eC_summable q hq.le j s).tsum_pos (fun n => ?_) 0 ?_
  · unfold eC; positivity
  · unfold eC; positivity

lemma besselI0_eq (k r : ℝ) : besselI0 (k * r) = Fs ((k / 2) ^ 2) 0 (r ^ 2) := by
  unfold besselI0 Fs
  congr 1
  funext n
  unfold eC
  have h : (k * r / 2) ^ (2 * n) = ((k / 2) ^ 2) ^ n * (r ^ 2) ^ n := by
    rw [pow_mul, ← mul_pow]; congr 1; ring
  rw [h, Nat.add_zero]
  have hn : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp

lemma besselI1_eq (k a : ℝ) (hk : 0 < k) :
    besselI1 (k * a) = (2 * a / k) * Fs ((k / 2) ^ 2) 1 (a ^ 2) := by
  unfold besselI1 Fs
  rw [← tsum_mul_left]
  congr 1
  funext n
  unfold eC
  have hn : (n.factorial : ℝ) ≠ 0 := by positivity
  have hn1 : ((n + 1).factorial : ℝ) ≠ 0 := by positivity
  have e1 : (k * a / 2) ^ (2 * n + 1) = (k / 2) ^ (2 * n + 1) * a ^ (2 * n + 1) := by
    rw [show k * a / 2 = (k / 2) * a by ring, mul_pow]
  have e2 : ((k / 2) ^ 2) ^ (n + 1) = (k / 2) ^ (2 * n + 1) * (k / 2) := by
    rw [← pow_mul, ← pow_succ]; ring_nf
  have e3 : (a ^ 2) ^ n = a ^ (2 * n) := by rw [← pow_mul]
  rw [e1, e2, e3, pow_succ a (2 * n)]
  field_simp

lemma VV_robin (a k : ℝ) (ha : 0 < a) (hk : 0 < k) (x : R2) (hx : ‖x‖ = a) :
    VV ((k / 2) ^ 2) x - resonantRobinLength a k * outwardNormalDeriv a (VV ((k / 2) ^ 2)) x = 0 := by
  have hq : 0 < (k / 2) ^ 2 := by positivity
  rw [VV_normal _ hq.le a ha x hx]
  unfold VV resonantRobinLength
  rw [hx, besselI0_eq, besselI1_eq k a hk]
  have hp := Fs_pos _ hq 1 (a ^ 2) (by positivity)
  generalize Fs ((k / 2) ^ 2) 0 (a ^ 2) = I0
  generalize Fs ((k / 2) ^ 2) 1 (a ^ 2) = F1 at hp ⊢
  field_simp
  ring

lemma VV_pos (q : ℝ) (hq : 0 < q) (x : R2) : 0 < VV q x := Fs_pos q hq 0 _ (by positivity)

lemma VV_lap_eq (k : ℝ) (x : R2) :
    laplacian2D (VV ((k / 2) ^ 2)) x - k ^ 2 * VV ((k / 2) ^ 2) x = 0 := by
  rw [VV_laplacian _ (by positivity)]
  ring


lemma deriv_scale (f : ℝ → ℝ) (hf : Differentiable ℝ f) (R z0 : ℝ) :
    deriv (fun z => f ((z - z0) / R)) = fun z => R⁻¹ * deriv f ((z - z0) / R) := by
  funext z
  have h1 : HasDerivAt (fun z : ℝ => (z - z0) / R) R⁻¹ z := by
    have := ((hasDerivAt_id z).sub_const z0).div_const R
    simpa using this
  have h2 := (hf ((z - z0) / R)).hasDerivAt.comp z h1
  have h3 : deriv (f ∘ fun z : ℝ => (z - z0) / R) z = _ := h2.deriv
  simp only [Function.comp_def] at h3
  rw [h3]
  ring

lemma integrable_dd (η : ℝ → ℝ) (h : ContDiff ℝ 2 η) (hc : HasCompactSupport η) :
    Integrable (deriv (deriv η)) := by
  have h2 : ContDiff ℝ (0 + 1 + 1) η := by rw [zero_add, one_add_one_eq_two]; exact h
  have h1 := (contDiff_succ_iff_deriv.mp h2).2.2
  have h0 := (contDiff_succ_iff_deriv.mp h1).2.2
  exact h0.continuous.integrable_of_hasCompactSupport hc.deriv.deriv

lemma test_family (z0 : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R → ∃ η : ℝ → ℝ, ContDiff ℝ 2 η ∧
    HasCompactSupport η ∧ η z0 = 1 ∧
    ∫ z, |deriv (deriv η) z| = C / R := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  let φ : ℝ → ℝ := fun x => b x
  have hφ : ContDiff ℝ 2 φ := b.contDiff
  have hφ1 : ContDiff ℝ (1 + 1) φ := by rw [one_add_one_eq_two]; exact hφ
  have hd1 : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have hdφ : ContDiff ℝ 1 (deriv φ) := (contDiff_succ_iff_deriv.mp hφ1).2.2
  have hd2 : Differentiable ℝ (deriv φ) := hdφ.differentiable (by norm_num)
  have hcs : HasCompactSupport φ := b.hasCompactSupport
  refine ⟨∫ y, |deriv (deriv φ) y|, integral_nonneg (fun y => abs_nonneg _), ?_⟩
  intro R hR
  have hR0 : R ≠ 0 := hR.ne'
  refine ⟨fun z => φ ((z - z0) / R), ?_, ?_, ?_, ?_⟩
  · exact hφ.comp ((contDiff_id.sub contDiff_const).div_const R)
  · refine HasCompactSupport.intro (isCompact_closedBall z0 (2 * R)) (fun z hz => ?_)
    rw [Metric.mem_closedBall, Real.dist_eq, not_le] at hz
    have : b.rOut ≤ dist ((z - z0) / R) 0 := by
      show (2 : ℝ) ≤ _
      rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hR, le_div_iff₀ hR]
      linarith
    exact b.zero_of_le_dist this
  · have : φ 0 = 1 := b.one_of_mem_closedBall (by simp [b])
    simpa using this
  · have e1 := deriv_scale φ hd1 R z0
    have e2 : deriv (deriv (fun z => φ ((z - z0) / R))) =
        fun z => R⁻¹ * (R⁻¹ * deriv (deriv φ) ((z - z0) / R)) := by
      rw [e1]
      funext z
      rw [deriv_const_mul_field', deriv_scale (deriv φ) hd2 R z0]
    rw [e2]
    have e3 : (fun z : ℝ => |R⁻¹ * (R⁻¹ * deriv (deriv φ) ((z - z0) / R))|) =
        fun z => (R⁻¹ * R⁻¹) * |deriv (deriv φ) ((z - z0) / R)| := by
      funext z
      rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hR)]
      ring
    rw [e3, integral_const_mul]
    have e4 := MeasureTheory.integral_sub_right_eq_self (μ := volume)
      (fun y : ℝ => |deriv (deriv φ) (y / R)|) z0
    have e5 := MeasureTheory.Measure.integral_comp_div (fun y : ℝ => |deriv (deriv φ) y|) R
    rw [e4, e5, abs_of_pos hR, smul_eq_mul]
    field_simp


lemma supp_bound (f : ℝ → ℝ) (hc : HasCompactSupport f) : ∃ T : ℝ, ∀ x : ℝ, T < |x| → f x = 0 := by
  obtain ⟨r, hr⟩ := hc.isCompact.isBounded.subset_closedBall (0 : ℝ)
  refine ⟨r, fun x hx => ?_⟩
  refine image_eq_zero_of_notMem_tsupport (fun hmem => ?_)
  have := hr hmem
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at this
  linarith

lemma eventually_zero_top (f : ℝ → ℝ) (hc : HasCompactSupport f) : ∀ᶠ x in atTop, f x = 0 := by
  obtain ⟨T, hT⟩ := supp_bound f hc
  filter_upwards [eventually_gt_atTop (max T 0)] with x hx
  apply hT
  rw [abs_of_pos (lt_of_le_of_lt (le_max_right _ _) hx)]
  exact lt_of_le_of_lt (le_max_left _ _) hx

lemma eventually_zero_bot (f : ℝ → ℝ) (hc : HasCompactSupport f) : ∀ᶠ x in atBot, f x = 0 := by
  obtain ⟨T, hT⟩ := supp_bound f hc
  filter_upwards [eventually_lt_atBot (min (-T) 0)] with x hx
  apply hT
  have hx0 : x < 0 := lt_of_lt_of_le hx (min_le_right _ _)
  rw [abs_of_neg hx0]
  have := lt_of_lt_of_le hx (min_le_left _ _)
  linarith

lemma green_core (γ D z0 : ℝ) (hγ : 0 < γ) (hD : 0 < D) (η : ℝ → ℝ) (hη : ContDiff ℝ 2 η)
    (hc : HasCompactSupport η) :
    Integrable (fun z : ℝ => (Real.exp (-γ * |z - z0|) / (2 * D * γ)) *
      (deriv (deriv η) z - γ ^ 2 * η z)) volume ∧
    ∫ z : ℝ, (Real.exp (-γ * |z - z0|) / (2 * D * γ)) * (deriv (deriv η) z - γ ^ 2 * η z)
      = -(1 / D) * η z0 := by
  have h2 : ContDiff ℝ (0 + 1 + 1) η := by rw [zero_add, one_add_one_eq_two]; exact hη
  have h1 := (contDiff_succ_iff_deriv.mp h2).2.2
  have h0 := (contDiff_succ_iff_deriv.mp h1).2.2
  have hdiff1 : Differentiable ℝ η := hη.differentiable (by norm_num)
  have hdiff2 : Differentiable ℝ (deriv η) := h1.differentiable (by norm_num)
  have hcont0 : Continuous (deriv (deriv η)) := h0.continuous
  have hcont : Continuous η := hη.continuous
  have hc1 : HasCompactSupport (deriv η) := hc.deriv
  have hc2 : HasCompactSupport (deriv (deriv η)) := hc.deriv.deriv
  -- the integrand without constant
  set E : ℝ → ℝ := fun z => Real.exp (-γ * |z - z0|) * (deriv (deriv η) z - γ ^ 2 * η z) with hE
  have hexc : Continuous (fun z : ℝ => Real.exp (-γ * |z - z0|)) := by fun_prop
  have hI1 : Integrable (fun z : ℝ => Real.exp (-γ * |z - z0|) * deriv (deriv η) z) :=
    (hexc.mul hcont0).integrable_of_hasCompactSupport (hc2.mul_left)
  have hI2 : Integrable (fun z : ℝ => Real.exp (-γ * |z - z0|) * η z) :=
    (hexc.mul hcont).integrable_of_hasCompactSupport (hc.mul_left)
  have hEint : Integrable E := by
    have := hI1.sub (hI2.const_mul (γ ^ 2))
    refine this.congr (Filter.Eventually.of_forall (fun z => ?_))
    simp only [hE, Pi.sub_apply]
    ring
  -- right half line
  have hright : ∫ x in Set.Ioi z0, E x = -(deriv η z0 + γ * η z0) := by
    have hd : ∀ x ∈ Set.Ici z0, HasDerivAt (fun x => Real.exp (-γ * (x - z0)) * (deriv η x + γ * η x)) (E x) x := by
      intro x hx
      have e1 : HasDerivAt (fun x : ℝ => Real.exp (-γ * (x - z0))) (Real.exp (-γ * (x - z0)) * (-γ * 1)) x :=
        (((hasDerivAt_id x).sub_const z0).const_mul (-γ)).exp
      have e2 : HasDerivAt (fun x => deriv η x + γ * η x) (deriv (deriv η) x + γ * deriv η x) x :=
        (hdiff2 x).hasDerivAt.add ((hdiff1 x).hasDerivAt.const_mul γ)
      refine HasDerivAt.congr_deriv (e1.mul e2) ?_
      simp only [hE]
      rw [abs_of_nonneg (sub_nonneg.mpr (Set.mem_Ici.mp hx))]
      ring
    have hlim : Tendsto (fun x => Real.exp (-γ * (x - z0)) * (deriv η x + γ * η x)) atTop (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_zero_top η hc, eventually_zero_top (deriv η) hc1] with x h1 h2
      rw [h1, h2]; simp
    have := integral_Ioi_of_hasDerivAt_of_tendsto' hd hEint.integrableOn hlim
    rw [this]
    simp
  have hleft : ∫ x in Set.Iic z0, E x = deriv η z0 - γ * η z0 := by
    have hd : ∀ x ∈ Set.Iic z0, HasDerivAt (fun x => Real.exp (γ * (x - z0)) * (deriv η x - γ * η x)) (E x) x := by
      intro x hx
      have e1 : HasDerivAt (fun x : ℝ => Real.exp (γ * (x - z0))) (Real.exp (γ * (x - z0)) * (γ * 1)) x :=
        (((hasDerivAt_id x).sub_const z0).const_mul γ).exp
      have e2 : HasDerivAt (fun x => deriv η x - γ * η x) (deriv (deriv η) x - γ * deriv η x) x :=
        (hdiff2 x).hasDerivAt.sub ((hdiff1 x).hasDerivAt.const_mul γ)
      refine HasDerivAt.congr_deriv (e1.mul e2) ?_
      simp only [hE]
      rw [abs_of_nonpos (sub_nonpos.mpr (Set.mem_Iic.mp hx))]
      have : Real.exp (-γ * -(x - z0)) = Real.exp (γ * (x - z0)) := by ring_nf
      rw [this]
      ring
    have hlim : Tendsto (fun x => Real.exp (γ * (x - z0)) * (deriv η x - γ * η x)) atBot (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_zero_bot η hc, eventually_zero_bot (deriv η) hc1] with x h1 h2
      rw [h1, h2]; simp
    have := integral_Iic_of_hasDerivAt_of_tendsto' hd hEint.integrableOn hlim
    rw [this]
    simp
  have htot : ∫ z, E z = -(2 * γ * η z0) := by
    rw [← intervalIntegral.integral_Iic_add_Ioi hEint.integrableOn hEint.integrableOn, hleft, hright]
    ring
  have hγD : (2 * D * γ) ≠ 0 := by positivity
  have hEq : (fun z : ℝ => (Real.exp (-γ * |z - z0|) / (2 * D * γ)) * (deriv (deriv η) z - γ ^ 2 * η z))
      = fun z => (2 * D * γ)⁻¹ * E z := by
    funext z
    simp only [hE]
    field_simp
  rw [hEq]
  refine ⟨hEint.const_mul _, ?_⟩
  rw [integral_const_mul, htot]
  field_simp


lemma no_bounded_m (m : ℝ → ℝ) (M c z0 : ℝ) (hc : 0 < c) (hM : ∀ z, |m z| ≤ M)
    (h : ∀ η : ℝ → ℝ, ContDiff ℝ 2 η → HasCompactSupport η →
      ∫ z, m z * deriv (deriv η) z = -c * η z0) : False := by
  obtain ⟨C, hC, hfam⟩ := test_family z0
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM 0)
  have hR : 0 < M * C / c + 1 := by positivity
  obtain ⟨η, h1, h2, h3, h4⟩ := hfam _ hR
  have hint := integrable_dd η h1 h2
  have e := h η h1 h2
  rw [h3, mul_one] at e
  have hle : ‖∫ z, m z * deriv (deriv η) z‖ ≤ ∫ z, M * |deriv (deriv η) z| := by
    refine norm_integral_le_of_norm_le (hint.norm.const_mul M) (Filter.Eventually.of_forall (fun z => ?_))
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hM z) (abs_nonneg _)
  rw [integral_const_mul, h4, e, Real.norm_eq_abs, abs_neg, abs_of_pos hc] at hle
  rw [← mul_div_assoc, le_div_iff₀ hR] at hle
  have hcR : c * (M * C / c + 1) = M * C + c := by field_simp
  linarith


lemma part1 (a k D : ℝ) (x₀ : R2) (z₀ : ℝ) (ha : 0 < a) (hk : 0 < k) (hD : 0 < D) (_hx₀ : x₀ ∈ disk a)
    (ψ : R2 → ℝ → ℝ) (hG : IsRobinCylinderGreen a k D (resonantRobinLength a k) x₀ z₀ ψ) :
    ¬ HasBoundedCrossSectionL1 a ψ := by
  rintro ⟨B, hB⟩
  have hq : 0 < (k / 2) ^ 2 := by positivity
  have hvc : Continuous (VV ((k / 2) ^ 2)) := (VV_contDiff _ hq.le).continuous
  obtain ⟨V, hV⟩ := (isCompact_closedBall (0 : R2) a).exists_bound_of_continuousOn hvc.continuousOn
  have hV0 : 0 ≤ V := le_trans (norm_nonneg _) (hV 0 (Metric.mem_closedBall_self ha.le))
  have hmeas : MeasurableSet (disk a) := measurableSet_ball
  have hbound : ∀ z : ℝ, |∫ x in disk a, ψ x z * VV ((k / 2) ^ 2) x| ≤ V * B := by
    intro z
    obtain ⟨hi, hz⟩ := hB z
    have h1 : ‖∫ x in disk a, ψ x z * VV ((k / 2) ^ 2) x‖ ≤ ∫ x in disk a, V * ‖ψ x z‖ := by
      refine norm_integral_le_of_norm_le (hi.norm.const_mul V) ?_
      refine (ae_restrict_iff' hmeas).mpr (Filter.Eventually.of_forall (fun x hx => ?_))
      have := hV x (Metric.ball_subset_closedBall hx)
      rw [norm_mul]
      calc ‖ψ x z‖ * ‖VV ((k / 2) ^ 2) x‖ ≤ ‖ψ x z‖ * V := mul_le_mul_of_nonneg_left this (norm_nonneg _)
        _ = V * ‖ψ x z‖ := by ring
    rw [integral_const_mul] at h1
    have h2 : ∫ x in disk a, ‖ψ x z‖ ≤ B := by simpa [Real.norm_eq_abs] using hz
    rw [← Real.norm_eq_abs]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hV0)
  have hcpos : 0 < VV ((k / 2) ^ 2) x₀ / D := div_pos (VV_pos _ hq _) hD
  refine no_bounded_m (fun z => ∫ x in disk a, ψ x z * VV ((k / 2) ^ 2) x) (V * B)
    (VV ((k / 2) ^ 2) x₀ / D) z₀ hcpos hbound ?_
  intro η hη hc
  have hbd : ∀ x ∈ boundaryCircle a, VV ((k / 2) ^ 2) x -
      resonantRobinLength a k * outwardNormalDeriv a (VV ((k / 2) ^ 2)) x = 0 := by
    intro x hx
    exact VV_robin a k ha hk x (by simpa [boundaryCircle] using hx)
  obtain ⟨_, _, _, heq⟩ := hG (VV ((k / 2) ^ 2)) η (VV_contDiff _ hq.le) hbd hη hc
  have hz : ∀ z : ℝ, ∫ x in disk a, ψ x z * (laplacian2D (VV ((k / 2) ^ 2)) x - k ^ 2 * VV ((k / 2) ^ 2) x) = 0 := by
    intro z
    simp [VV_lap_eq]
  simp only [hz, zero_mul, zero_add] at heq
  rw [heq]
  ring

lemma part2 (k D lam z₀ : ℝ) (_hk : 0 < k) (hD : 0 < D) (hl : 0 < k ^ 2 + lam) :
    let G := axialGreen k D lam z₀
    Continuous G ∧
      (∀ z : ℝ, 0 < G z) ∧
      Tendsto G atTop (nhds 0) ∧
      Tendsto G atBot (nhds 0) ∧
      ∀ η : ℝ → ℝ, ContDiff ℝ 2 η → HasCompactSupport η →
        Integrable (fun z : ℝ => G z * (deriv (deriv η) z - (k ^ 2 + lam) * η z)) volume ∧
        ∫ z : ℝ, G z * (deriv (deriv η) z - (k ^ 2 + lam) * η z) = -(1 / D) * η z₀ := by
  have hγ : 0 < Real.sqrt (k ^ 2 + lam) := Real.sqrt_pos.mpr hl
  have hγ2 : Real.sqrt (k ^ 2 + lam) ^ 2 = k ^ 2 + lam := Real.sq_sqrt hl.le
  intro G
  have hGdef : G = fun z => Real.exp (-Real.sqrt (k ^ 2 + lam) * |z - z₀|) / (2 * D * Real.sqrt (k ^ 2 + lam)) := rfl
  rw [hGdef]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · fun_prop
  · intro z
    positivity
  · have h : Tendsto (fun z : ℝ => -Real.sqrt (k ^ 2 + lam) * |z - z₀|) atTop atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg (by linarith)
        (tendsto_abs_atTop_atTop.comp (tendsto_atTop_add_const_right _ _ tendsto_id))
    simpa using (Real.tendsto_exp_atBot.comp h).div_const (2 * D * Real.sqrt (k ^ 2 + lam))
  · have h : Tendsto (fun z : ℝ => -Real.sqrt (k ^ 2 + lam) * |z - z₀|) atBot atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg (by linarith)
        (tendsto_abs_atBot_atTop.comp (tendsto_atBot_add_const_right _ _ tendsto_id))
    simpa using (Real.tendsto_exp_atBot.comp h).div_const (2 * D * Real.sqrt (k ^ 2 + lam))
  · intro η hη hc
    have := green_core (Real.sqrt (k ^ 2 + lam)) D z₀ hγ hD η hη hc
    rw [hγ2] at this
    exact this

theorem OMA.solution : type_of% @OMA.S_mo_138830.main := by
  refine ⟨?_, ?_⟩
  · intro a k D x₀ z₀ ha hk hD hx₀ ψ hG
    exact part1 a k D x₀ z₀ ha hk hD hx₀ ψ hG
  · intro k D lam z₀ hk hD hl
    exact part2 k D lam z₀ hk hD hl
