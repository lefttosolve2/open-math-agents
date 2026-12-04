import OMAStatements.S_mo_511779

-- Problem: Monotonicity of a ratio of theta-function derivatives
-- Upstream: formal-conjectures statements/mo-511779.lean:0 (declaration OMA.S_mo_511779.main)
-- Credit: @hjing2112-cloud

namespace OMA.P_mo_511779

open Real Set Filter
open scoped Topology

private noncomputable def f (t : ℝ) : ℝ :=
  ∑' n : ℕ, (n : ℝ) ^ 2 * exp (-(n : ℝ) ^ 2 * t)

private noncomputable def g (t : ℝ) : ℝ :=
  ∑' n : ℕ, (n : ℝ) ^ 4 * exp (-(n : ℝ) ^ 2 * t)

private noncomputable def S (t : ℝ) : ℝ :=
  ∑' m : ℤ, exp (-(π ^ 2 * (m : ℝ) ^ 2 / t))

private noncomputable def A (t : ℝ) : ℝ :=
  ∑' m : ℤ, (1 - 2 * π ^ 2 * (m : ℝ) ^ 2 / t) * exp (-(π ^ 2 * (m : ℝ) ^ 2 / t))

private noncomputable def B (t : ℝ) : ℝ :=
  ∑' m : ℤ, (π ^ 2 * (m : ℝ) ^ 2 / t) * (2 * (π ^ 2 * (m : ℝ) ^ 2 / t) - 3) *
    exp (-(π ^ 2 * (m : ℝ) ^ 2 / t))

private lemma R_eq (t : ℝ) : OMA.S_mo_511779.R t = f (4 * t) / f t := by
  unfold OMA.S_mo_511779.R f
  congr 1
  congr 1
  ext n
  congr 1
  congr 1
  ring

private lemma summable_nat_pow_exp_sq (k : ℕ) {c : ℝ} (hc : 0 < c) :
    Summable fun n : ℕ => (n : ℝ) ^ k * exp (-c * (n : ℝ) ^ 2) := by
  have hr : ‖exp (-c)‖ < 1 := by
    rw [Real.norm_of_nonneg (exp_pos _).le]
    exact exp_lt_one_iff.mpr (neg_lt_zero.mpr hc)
  refine Summable.of_norm_bounded (summable_pow_mul_geometric_of_norm_lt_one k hr) fun n => ?_
  rw [Real.norm_of_nonneg (by positivity), ← exp_nat_mul]
  have hn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
    exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) n
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith)) (by positivity)

private lemma summable_int_abs_pow_exp_sq (k : ℕ) {c : ℝ} (hc : 0 < c) :
    Summable fun n : ℤ => |(n : ℝ)| ^ k * exp (-c * (n : ℝ) ^ 2) := by
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · simpa [abs_of_nonneg (Nat.cast_nonneg _)] using summable_nat_pow_exp_sq k hc
  · simpa [abs_neg, abs_of_nonneg (Nat.cast_nonneg _), neg_sq] using summable_nat_pow_exp_sq k hc

private lemma summable_int_pow_exp_sq (k : ℕ) {c : ℝ} (hc : 0 < c) :
    Summable fun n : ℤ => (n : ℝ) ^ k * exp (-c * (n : ℝ) ^ 2) := by
  refine Summable.of_norm_bounded (summable_int_abs_pow_exp_sq k hc) fun n => ?_
  rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_of_nonneg (exp_pos _).le]

private lemma summable_f {t : ℝ} (ht : 0 < t) :
    Summable fun n : ℕ => (n : ℝ) ^ 2 * exp (-(n : ℝ) ^ 2 * t) := by
  simpa only [neg_mul, mul_comm _ t] using summable_nat_pow_exp_sq 2 ht

private lemma summable_g {t : ℝ} (ht : 0 < t) :
    Summable fun n : ℕ => (n : ℝ) ^ 4 * exp (-(n : ℝ) ^ 2 * t) := by
  simpa only [neg_mul, mul_comm _ t] using summable_nat_pow_exp_sq 4 ht

private lemma summable_S {t : ℝ} (ht : 0 < t) :
    Summable fun m : ℤ => exp (-(π ^ 2 * (m : ℝ) ^ 2 / t)) := by
  have hc : 0 < π ^ 2 / t := by positivity
  have h := summable_int_pow_exp_sq 0 hc
  refine h.congr fun m => ?_
  simp only [pow_zero, one_mul]
  congr 1
  ring

private lemma summable_S_deriv {t : ℝ} (ht : 0 < t) :
    Summable fun m : ℤ => (π ^ 2 * (m : ℝ) ^ 2 / t ^ 2) * exp (-(π ^ 2 * (m : ℝ) ^ 2 / t)) := by
  have hc : 0 < π ^ 2 / t := by positivity
  have h := (summable_int_pow_exp_sq 2 hc).mul_left (π ^ 2 / t ^ 2)
  refine h.congr fun m => ?_
  have he : -(π ^ 2 / t) * (m : ℝ) ^ 2 = -(π ^ 2 * (m : ℝ) ^ 2 / t) := by ring
  rw [he]
  ring

private lemma summable_A {t : ℝ} (ht : 0 < t) :
    Summable fun m : ℤ => (1 - 2 * π ^ 2 * (m : ℝ) ^ 2 / t) * exp (-(π ^ 2 * (m : ℝ) ^ 2 / t)) := by
  have hc : 0 < π ^ 2 / t := by positivity
  have h1 := summable_S ht
  have h2 := (summable_int_pow_exp_sq 2 hc).mul_left (2 * π ^ 2 / t)
  refine (h1.sub h2).congr fun m => ?_
  have he : -(π ^ 2 / t) * (m : ℝ) ^ 2 = -(π ^ 2 * (m : ℝ) ^ 2 / t) := by ring
  rw [he]
  ring

private lemma summable_B {t : ℝ} (ht : 0 < t) :
    Summable fun m : ℤ => (π ^ 2 * (m : ℝ) ^ 2 / t) * (2 * (π ^ 2 * (m : ℝ) ^ 2 / t) - 3) *
      exp (-(π ^ 2 * (m : ℝ) ^ 2 / t)) := by
  have hc : 0 < π ^ 2 / t := by positivity
  have h1 := (summable_int_pow_exp_sq 4 hc).mul_left (2 * π ^ 4 / t ^ 2)
  have h2 := (summable_int_pow_exp_sq 2 hc).mul_left (3 * π ^ 2 / t)
  refine (h1.sub h2).congr fun m => ?_
  have he : -(π ^ 2 / t) * (m : ℝ) ^ 2 = -(π ^ 2 * (m : ℝ) ^ 2 / t) := by ring
  rw [he]
  ring

private lemma tsum_int_even_eq {h : ℤ → ℝ} (heven : ∀ n : ℤ, h (-n) = h n) (hs : Summable h) :
    ∑' n : ℤ, h n = h 0 + 2 * ∑' n : ℕ, h ((n + 1 : ℕ) : ℤ) := by
  have h1 := tsum_int_eq_zero_add_two_mul_tsum_pnat (f := h) (fun n => by simpa using heven n) hs
  have h2 : (∑' n : ℕ+, h (n : ℤ)) = ∑' n : ℕ, h ((n + 1 : ℕ) : ℤ) :=
    tsum_pnat_eq_tsum_succ (f := fun k : ℕ => h (k : ℤ))
  rw [h1, h2, two_nsmul]
  ring

private lemma f_pos {t : ℝ} (ht : 0 < t) : 0 < f t := by
  refine (summable_f ht).tsum_pos (fun n => by positivity) 1 ?_
  simp only [Nat.cast_one, one_pow, one_mul]
  exact exp_pos _

private lemma f_lt_g {t : ℝ} (ht : 0 < t) : f t < g t := by
  refine (summable_f ht).tsum_lt_tsum (i := 2) (fun n => ?_) ?_ (summable_g ht)
  · rcases n with _ | n
    · simp
    · have hn : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      have hsq : ((n + 1 : ℕ) : ℝ) ^ 2 ≤ ((n + 1 : ℕ) : ℝ) ^ 4 := by nlinarith
      exact mul_le_mul_of_nonneg_right hsq (exp_pos _).le
  · have he : 0 < exp (-4 * t) := exp_pos _
    have h2 : -(2 : ℝ) ^ 2 * t = -4 * t := by ring
    simp only [Nat.cast_ofNat, h2]
    norm_num
    linarith

private lemma hasDerivAt_f {t : ℝ} (ht : 0 < t) : HasDerivAt f (-g t) t := by
  let I : Set ℝ := Ioo (t / 2) (2 * t)
  have htI : t ∈ I := ⟨by linarith, by linarith⟩
  have hsum : HasDerivAt f (∑' n : ℕ, -(n : ℝ) ^ 4 * exp (-(n : ℝ) ^ 2 * t)) t := by
    refine hasDerivAt_tsum_of_isPreconnected
      (u := fun n : ℕ => (n : ℝ) ^ 4 * exp (-(t / 2) * (n : ℝ) ^ 2))
      (summable_nat_pow_exp_sq 4 (by positivity)) isOpen_Ioo isPreconnected_Ioo
      (fun n y _ => ?_) (fun n y hy => ?_) htI (summable_f ht) htI
    · have h1 := (((hasDerivAt_id y).const_mul (-(n : ℝ) ^ 2)).exp).const_mul ((n : ℝ) ^ 2)
      have hd : (n : ℝ) ^ 2 * (exp (-(n : ℝ) ^ 2 * y) * (-(n : ℝ) ^ 2 * 1)) =
          -(n : ℝ) ^ 4 * exp (-(n : ℝ) ^ 2 * y) := by ring
      rw [← hd]
      exact h1
    · rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (by positivity),
        abs_of_nonneg (exp_pos _).le]
      have hy1 : t / 2 < y := hy.1
      exact mul_le_mul_of_nonneg_left
        (exp_le_exp.mpr (by nlinarith [sq_nonneg (n : ℝ)])) (by positivity)
  have heq : (∑' n : ℕ, -(n : ℝ) ^ 4 * exp (-(n : ℝ) ^ 2 * t)) = -g t := by
    unfold g
    rw [← tsum_neg]
    congr 1
    ext n
    ring
  rw [← heq]
  exact hsum

private lemma hasDerivAt_theta {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x => ∑' n : ℤ, exp (-(n : ℝ) ^ 2 * x)) (-2 * f t) t := by
  let I : Set ℝ := Ioo (t / 2) (2 * t)
  have htI : t ∈ I := ⟨by linarith, by linarith⟩
  have h0 : Summable fun n : ℤ => exp (-(n : ℝ) ^ 2 * t) := by
    refine (summable_int_pow_exp_sq 0 ht).congr fun n => ?_
    simp only [pow_zero, one_mul]
    congr 1
    ring
  have hsum : HasDerivAt (fun x => ∑' n : ℤ, exp (-(n : ℝ) ^ 2 * x))
      (∑' n : ℤ, -(n : ℝ) ^ 2 * exp (-(n : ℝ) ^ 2 * t)) t := by
    refine hasDerivAt_tsum_of_isPreconnected
      (u := fun n : ℤ => |(n : ℝ)| ^ 2 * exp (-(t / 2) * (n : ℝ) ^ 2))
      (summable_int_abs_pow_exp_sq 2 (by positivity)) isOpen_Ioo isPreconnected_Ioo
      (fun n y _ => ?_) (fun n y hy => ?_) htI h0 htI
    · have h1 := ((hasDerivAt_id y).const_mul (-(n : ℝ) ^ 2)).exp
      have hd : exp (-(n : ℝ) ^ 2 * y) * (-(n : ℝ) ^ 2 * 1) =
          -(n : ℝ) ^ 2 * exp (-(n : ℝ) ^ 2 * y) := by ring
      rw [← hd]
      exact h1
    · rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_pow, abs_of_nonneg (exp_pos _).le]
      have hy1 : t / 2 < y := hy.1
      exact mul_le_mul_of_nonneg_left
        (exp_le_exp.mpr (by nlinarith [sq_nonneg (n : ℝ)])) (by positivity)
  have heq : (∑' n : ℤ, -(n : ℝ) ^ 2 * exp (-(n : ℝ) ^ 2 * t)) = -2 * f t := by
    have hs : Summable fun n : ℤ => (n : ℝ) ^ 2 * exp (-(n : ℝ) ^ 2 * t) := by
      refine (summable_int_pow_exp_sq 2 ht).congr fun n => ?_
      congr 1; congr 1; ring
    have hneg : (∑' n : ℤ, -(n : ℝ) ^ 2 * exp (-(n : ℝ) ^ 2 * t)) =
        -(∑' n : ℤ, (n : ℝ) ^ 2 * exp (-(n : ℝ) ^ 2 * t)) := by
      rw [← tsum_neg]; congr 1; ext n; ring
    rw [hneg, tsum_int_even_eq (fun n => by simp) hs]
    have hfz : ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 2 * exp (-((n + 1 : ℕ) : ℝ) ^ 2 * t) = f t := by
      unfold f
      rw [(summable_f ht).tsum_eq_zero_add]
      simp
    simp only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
      zero_add, Int.cast_natCast]
    rw [hfz]
    ring
  rw [← heq]
  exact hsum

private lemma theta_eq_rhs {x : ℝ} (hx : 0 < x) :
    (∑' n : ℤ, exp (-(n : ℝ) ^ 2 * x)) = √π * (√x)⁻¹ * S x := by
  have h := Real.tsum_exp_neg_mul_int_sq (div_pos hx pi_pos)
  have hlhs : (∑' n : ℤ, exp (-π * (x / π) * (n : ℝ) ^ 2)) =
      ∑' n : ℤ, exp (-(n : ℝ) ^ 2 * x) := by
    congr 1; ext n; congr 1; field_simp [pi_ne_zero]; ring
  have hrhs : (∑' n : ℤ, exp (-π / (x / π) * (n : ℝ) ^ 2)) = S x := by
    unfold S; congr 1; ext n; congr 1; field_simp [hx.ne', pi_ne_zero]; ring
  rw [hlhs, hrhs] at h
  rw [h, ← Real.sqrt_eq_rpow, Real.sqrt_div hx.le]
  field_simp [(Real.sqrt_pos.mpr hx).ne', (Real.sqrt_pos.mpr pi_pos).ne']

private lemma hasDerivAt_S {t : ℝ} (ht : 0 < t) :
    HasDerivAt S (∑' m : ℤ, (π ^ 2 * (m : ℝ) ^ 2 / t ^ 2) * exp (-(π ^ 2 * (m : ℝ) ^ 2 / t))) t := by
  let I : Set ℝ := Ioo (t / 2) (2 * t)
  have htI : t ∈ I := ⟨by linarith, by linarith⟩
  refine hasDerivAt_tsum_of_isPreconnected
    (u := fun m : ℤ => (4 * π ^ 2 / t ^ 2) * (|(m : ℝ)| ^ 2 * exp (-(π ^ 2 / (2 * t)) * (m : ℝ) ^ 2)))
    ((summable_int_abs_pow_exp_sq 2 (by positivity)).mul_left _) isOpen_Ioo isPreconnected_Ioo
    (fun m y hy => ?_) (fun m y hy => ?_) htI (summable_S ht) htI
  · have hy0 : 0 < y := by linarith [hy.1]
    let c : ℝ := π ^ 2 * (m : ℝ) ^ 2
    have h1 := ((hasDerivAt_inv hy0.ne').const_mul (-c)).exp
    have hfun : (fun x : ℝ => exp (-(π ^ 2 * (m : ℝ) ^ 2 / x))) = fun x : ℝ => exp (-c * x⁻¹) := by
      ext x; congr 1; simp only [c, div_eq_mul_inv]; ring
    have hd : exp (-c * y⁻¹) * (-c * -(y ^ 2)⁻¹) =
        (π ^ 2 * (m : ℝ) ^ 2 / y ^ 2) * exp (-(π ^ 2 * (m : ℝ) ^ 2 / y)) := by
      simp only [c, div_eq_mul_inv]; ring
    rw [hfun, ← hd]
    exact h1
  · have hy1 : t / 2 < y := hy.1
    have hy2 : y < 2 * t := hy.2
    have hy0 : 0 < y := by linarith
    rw [Real.norm_of_nonneg (by positivity)]
    have hinv : 1 / y ^ 2 ≤ 4 / t ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hexp : exp (-(π ^ 2 * (m : ℝ) ^ 2 / y)) ≤ exp (-(π ^ 2 / (2 * t)) * (m : ℝ) ^ 2) := by
      apply exp_le_exp.mpr
      have hdiv : π ^ 2 / (2 * t) ≤ π ^ 2 / y :=
        div_le_div_of_nonneg_left (by positivity) hy0 hy2.le
      have hmul := mul_le_mul_of_nonneg_right hdiv (sq_nonneg (m : ℝ))
      linarith [show π ^ 2 / y * (m : ℝ) ^ 2 = π ^ 2 * (m : ℝ) ^ 2 / y by ring]
    have hcoeff : π ^ 2 * (m : ℝ) ^ 2 / y ^ 2 ≤ (4 * π ^ 2 / t ^ 2) * |(m : ℝ)| ^ 2 := by
      rw [sq_abs]
      have := mul_le_mul_of_nonneg_left hinv (show 0 ≤ π ^ 2 * (m : ℝ) ^ 2 by positivity)
      linarith [show π ^ 2 * (m : ℝ) ^ 2 * (1 / y ^ 2) = π ^ 2 * (m : ℝ) ^ 2 / y ^ 2 by ring,
        show π ^ 2 * (m : ℝ) ^ 2 * (4 / t ^ 2) = (4 * π ^ 2 / t ^ 2) * (m : ℝ) ^ 2 by ring]
    calc (π ^ 2 * (m : ℝ) ^ 2 / y ^ 2) * exp (-(π ^ 2 * (m : ℝ) ^ 2 / y))
        ≤ (4 * π ^ 2 / t ^ 2) * |(m : ℝ)| ^ 2 * exp (-(π ^ 2 / (2 * t)) * (m : ℝ) ^ 2) :=
          mul_le_mul hcoeff hexp (exp_pos _).le (by positivity)
      _ = (4 * π ^ 2 / t ^ 2) * (|(m : ℝ)| ^ 2 * exp (-(π ^ 2 / (2 * t)) * (m : ℝ) ^ 2)) := by ring

private lemma hA_eq {t : ℝ} (ht : 0 < t) : 4 * t * √t * f t = √π * A t := by
  have hst : 0 < √t := Real.sqrt_pos.mpr ht
  have hpre : HasDerivAt (fun x : ℝ => √π * (√x)⁻¹) (√π * (-(1 / (2 * √t)) / (√t) ^ 2)) t :=
    ((Real.hasDerivAt_sqrt ht.ne').inv hst.ne').const_mul √π
  have hprod : HasDerivAt (fun x : ℝ => √π * (√x)⁻¹ * S x)
      (√π * (-(1 / (2 * √t)) / (√t) ^ 2) * S t + √π * (√t)⁻¹ *
        ∑' m : ℤ, (π ^ 2 * (m : ℝ) ^ 2 / t ^ 2) * exp (-(π ^ 2 * (m : ℝ) ^ 2 / t))) t :=
    hpre.mul (hasDerivAt_S ht)
  have hEq : (fun x : ℝ => ∑' n : ℤ, exp (-(n : ℝ) ^ 2 * x)) =ᶠ[𝓝 t]
      fun x : ℝ => √π * (√x)⁻¹ * S x :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ioi 0, Ioi_mem_nhds ht, fun x hx => theta_eq_rhs hx⟩
  have huniq := (hasDerivAt_theta ht).unique (hprod.congr_of_eventuallyEq hEq)
  have hcomb : √π * (-(1 / (2 * √t)) / (√t) ^ 2) * S t + √π * (√t)⁻¹ *
      ∑' m : ℤ, (π ^ 2 * (m : ℝ) ^ 2 / t ^ 2) * exp (-(π ^ 2 * (m : ℝ) ^ 2 / t)) =
      -(√π / (2 * t * √t)) * A t := by
    unfold S A
    rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left,
      ← ((summable_S ht).mul_left _).tsum_add ((summable_S_deriv ht).mul_left _)]
    congr 1
    ext m
    rw [Real.sq_sqrt ht.le]
    field_simp [ht.ne', hst.ne']
    ring
  rw [hcomb] at huniq
  have hne : 2 * t * √t ≠ 0 := by positivity
  calc 4 * t * √t * f t
      = -(2 * t * √t) * (-2 * f t) := by ring
    _ = -(2 * t * √t) * (-(√π / (2 * t * √t)) * A t) := by rw [huniq]
    _ = √π * A t := by field_simp [hne]

private lemma hasDerivAt_A {t : ℝ} (ht : 0 < t) : HasDerivAt A (-(1 / t) * B t) t := by
  let I : Set ℝ := Ioo (t / 2) (2 * t)
  have htI : t ∈ I := ⟨by linarith, by linarith⟩
  have hu : Summable fun m : ℤ =>
      (16 * π ^ 4 / t ^ 3) * (|(m : ℝ)| ^ 4 * exp (-(π ^ 2 / (2 * t)) * (m : ℝ) ^ 2)) +
      (12 * π ^ 2 / t ^ 2) * (|(m : ℝ)| ^ 2 * exp (-(π ^ 2 / (2 * t)) * (m : ℝ) ^ 2)) :=
    ((summable_int_abs_pow_exp_sq 4 (by positivity)).mul_left _).add
      ((summable_int_abs_pow_exp_sq 2 (by positivity)).mul_left _)
  have hsum : HasDerivAt A
      (∑' m : ℤ, -(1 / t) * ((π ^ 2 * (m : ℝ) ^ 2 / t) * (2 * (π ^ 2 * (m : ℝ) ^ 2 / t) - 3) *
        exp (-(π ^ 2 * (m : ℝ) ^ 2 / t)))) t := by
    refine hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
      (fun m y hy => ?_) (fun m y hy => ?_) htI (summable_A ht) htI
    · have hy0 : 0 < y := by linarith [hy.1]
      let c : ℝ := π ^ 2 * (m : ℝ) ^ 2
      have h1 : HasDerivAt (fun x : ℝ => 1 + -2 * c * x⁻¹) (-2 * c * -(y ^ 2)⁻¹) y := by
        simpa using ((hasDerivAt_inv hy0.ne').const_mul (-2 * c)).const_add (1 : ℝ)
      have h2 : HasDerivAt (fun x : ℝ => exp (-c * x⁻¹)) (exp (-c * y⁻¹) * (-c * -(y ^ 2)⁻¹)) y :=
        ((hasDerivAt_inv hy0.ne').const_mul (-c)).exp
      have h12 := h1.mul h2
      have hfun : (fun x : ℝ => (1 - 2 * π ^ 2 * (m : ℝ) ^ 2 / x) * exp (-(π ^ 2 * (m : ℝ) ^ 2 / x))) =
          fun x : ℝ => (1 + -2 * c * x⁻¹) * exp (-c * x⁻¹) := by
        ext x; simp only [c, div_eq_mul_inv]; ring_nf
      have hd : (-2 * c * -(y ^ 2)⁻¹) * exp (-c * y⁻¹) +
          (1 + -2 * c * y⁻¹) * (exp (-c * y⁻¹) * (-c * -(y ^ 2)⁻¹)) =
          -(1 / y) * ((π ^ 2 * (m : ℝ) ^ 2 / y) * (2 * (π ^ 2 * (m : ℝ) ^ 2 / y) - 3) *
            exp (-(π ^ 2 * (m : ℝ) ^ 2 / y))) := by
        have he : -c * y⁻¹ = -(π ^ 2 * (m : ℝ) ^ 2 / y) := by simp only [c, div_eq_mul_inv]; ring
        rw [he]
        simp only [c]
        field_simp [hy0.ne']
        ring
      rw [hfun, ← hd]
      exact h12
    · have hy1 : t / 2 < y := hy.1
      have hy2 : y < 2 * t := hy.2
      have hy0 : 0 < y := by linarith
      let c : ℝ := π ^ 2 * (m : ℝ) ^ 2
      have hrew : -(1 / y) * ((π ^ 2 * (m : ℝ) ^ 2 / y) * (2 * (π ^ 2 * (m : ℝ) ^ 2 / y) - 3) *
          exp (-(π ^ 2 * (m : ℝ) ^ 2 / y))) =
          (3 * c / y ^ 2 - 2 * c ^ 2 / y ^ 3) * exp (-(π ^ 2 * (m : ℝ) ^ 2 / y)) := by
        simp only [c]; field_simp [hy0.ne']; ring
      rw [hrew, Real.norm_eq_abs, abs_mul, abs_of_nonneg (exp_pos _).le]
      have habs : |3 * c / y ^ 2 - 2 * c ^ 2 / y ^ 3| ≤ 3 * c / y ^ 2 + 2 * c ^ 2 / y ^ 3 := by
        calc |3 * c / y ^ 2 - 2 * c ^ 2 / y ^ 3|
            ≤ |3 * c / y ^ 2| + |2 * c ^ 2 / y ^ 3| := abs_sub _ _
          _ = 3 * c / y ^ 2 + 2 * c ^ 2 / y ^ 3 := by
              rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      have hinv2 : 1 / y ^ 2 ≤ 4 / t ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      have hinv3 : 1 / y ^ 3 ≤ 8 / t ^ 3 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have : (t / 2) ^ 2 ≤ y ^ 2 := by nlinarith
        nlinarith
      have hpoly : 3 * c / y ^ 2 + 2 * c ^ 2 / y ^ 3 ≤
          (16 * π ^ 4 / t ^ 3) * |(m : ℝ)| ^ 4 + (12 * π ^ 2 / t ^ 2) * |(m : ℝ)| ^ 2 := by
        have hm4 : (m : ℝ) ^ 4 = |(m : ℝ)| ^ 4 := by
          rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
        have hm2 : (m : ℝ) ^ 2 = |(m : ℝ)| ^ 2 := (sq_abs _).symm
        have h1 : 3 * c / y ^ 2 ≤ (12 * π ^ 2 / t ^ 2) * |(m : ℝ)| ^ 2 := by
          have := mul_le_mul_of_nonneg_left hinv2 (show 0 ≤ 3 * c by positivity)
          rw [← hm2]
          simp only [c] at this ⊢
          linarith [show 3 * (π ^ 2 * (m : ℝ) ^ 2) * (1 / y ^ 2) = 3 * (π ^ 2 * (m : ℝ) ^ 2) / y ^ 2 by ring,
            show 3 * (π ^ 2 * (m : ℝ) ^ 2) * (4 / t ^ 2) = (12 * π ^ 2 / t ^ 2) * (m : ℝ) ^ 2 by ring]
        have h2 : 2 * c ^ 2 / y ^ 3 ≤ (16 * π ^ 4 / t ^ 3) * |(m : ℝ)| ^ 4 := by
          have := mul_le_mul_of_nonneg_left hinv3 (show 0 ≤ 2 * c ^ 2 by positivity)
          rw [← hm4]
          simp only [c] at this ⊢
          linarith [show 2 * (π ^ 2 * (m : ℝ) ^ 2) ^ 2 * (1 / y ^ 3) = 2 * (π ^ 2 * (m : ℝ) ^ 2) ^ 2 / y ^ 3 by ring,
            show 2 * (π ^ 2 * (m : ℝ) ^ 2) ^ 2 * (8 / t ^ 3) = (16 * π ^ 4 / t ^ 3) * (m : ℝ) ^ 4 by ring]
        linarith
      have hexp : exp (-(π ^ 2 * (m : ℝ) ^ 2 / y)) ≤ exp (-(π ^ 2 / (2 * t)) * (m : ℝ) ^ 2) := by
        apply exp_le_exp.mpr
        have hdiv : π ^ 2 / (2 * t) ≤ π ^ 2 / y :=
          div_le_div_of_nonneg_left (by positivity) hy0 hy2.le
        have hmul := mul_le_mul_of_nonneg_right hdiv (sq_nonneg (m : ℝ))
        linarith [show π ^ 2 / y * (m : ℝ) ^ 2 = π ^ 2 * (m : ℝ) ^ 2 / y by ring]
      calc |3 * c / y ^ 2 - 2 * c ^ 2 / y ^ 3| * exp (-(π ^ 2 * (m : ℝ) ^ 2 / y))
          ≤ ((16 * π ^ 4 / t ^ 3) * |(m : ℝ)| ^ 4 + (12 * π ^ 2 / t ^ 2) * |(m : ℝ)| ^ 2) *
              exp (-(π ^ 2 / (2 * t)) * (m : ℝ) ^ 2) :=
            mul_le_mul (habs.trans hpoly) hexp (exp_pos _).le (by positivity)
        _ = (16 * π ^ 4 / t ^ 3) * (|(m : ℝ)| ^ 4 * exp (-(π ^ 2 / (2 * t)) * (m : ℝ) ^ 2)) +
              (12 * π ^ 2 / t ^ 2) * (|(m : ℝ)| ^ 2 * exp (-(π ^ 2 / (2 * t)) * (m : ℝ) ^ 2)) := by ring
  have heq : (∑' m : ℤ, -(1 / t) * ((π ^ 2 * (m : ℝ) ^ 2 / t) * (2 * (π ^ 2 * (m : ℝ) ^ 2 / t) - 3) *
      exp (-(π ^ 2 * (m : ℝ) ^ 2 / t)))) = -(1 / t) * B t := by
    unfold B
    rw [tsum_mul_left]
  rw [← heq]
  exact hsum

private lemma hB_eq {t : ℝ} (ht : 0 < t) :
    4 * t * √t * (t * g t - 3 / 2 * f t) = √π * B t := by
  have hst : 0 < √t := Real.sqrt_pos.mpr ht
  have h1 : HasDerivAt (fun x : ℝ => 4 * x) 4 t := by
    simpa using (hasDerivAt_id t).const_mul (4 : ℝ)
  have h12 : HasDerivAt (fun x : ℝ => 4 * x * √x) (4 * √t + 4 * t * (1 / (2 * √t))) t :=
    h1.mul (Real.hasDerivAt_sqrt ht.ne')
  have h123 : HasDerivAt (fun x : ℝ => 4 * x * √x * f x)
      ((4 * √t + 4 * t * (1 / (2 * √t))) * f t + 4 * t * √t * (-g t)) t :=
    h12.mul (hasDerivAt_f ht)
  have hrhs : HasDerivAt (fun x : ℝ => √π * A x) (√π * (-(1 / t) * B t)) t :=
    (hasDerivAt_A ht).const_mul √π
  have hEq : (fun x : ℝ => 4 * x * √x * f x) =ᶠ[𝓝 t] fun x : ℝ => √π * A x :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ioi 0, Ioi_mem_nhds ht, fun x hx => hA_eq hx⟩
  have huniq := h123.unique (hrhs.congr_of_eventuallyEq hEq)
  have hlhs : (4 * √t + 4 * t * (1 / (2 * √t))) * f t + 4 * t * √t * (-g t) =
      6 * √t * f t - 4 * t * √t * g t := by
    field_simp [hst.ne']
    rw [Real.sq_sqrt ht.le]
    ring
  rw [hlhs] at huniq
  calc 4 * t * √t * (t * g t - 3 / 2 * f t)
      = -t * (6 * √t * f t - 4 * t * √t * g t) := by ring
    _ = -t * (√π * (-(1 / t) * B t)) := by rw [huniq]
    _ = √π * B t := by field_simp [ht.ne']

private lemma add_three_pow_four_le (k : ℕ) : ((k + 3 : ℕ) : ℝ) ^ 4 ≤ 81 * (4 : ℝ) ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    let x : ℝ := ((k + 3 : ℕ) : ℝ)
    have hx : (3 : ℝ) ≤ x := by simp only [x]; exact_mod_cast Nat.le_add_left 3 k
    have h1 : (x + 1) ^ 2 ≤ 2 * x ^ 2 := by nlinarith
    have h2 : (x + 1) ^ 4 ≤ 4 * x ^ 4 := by nlinarith [sq_nonneg (x + 1)]
    have hcast : ((k + 1 + 3 : ℕ) : ℝ) = x + 1 := by simp only [x]; push_cast; ring
    rw [hcast]
    calc (x + 1) ^ 4 ≤ 4 * x ^ 4 := h2
      _ ≤ 4 * (81 * (4 : ℝ) ^ k) := by linarith
      _ = 81 * (4 : ℝ) ^ (k + 1) := by ring

private lemma succ_pow_four_le (m : ℕ) : ((m + 1 : ℕ) : ℝ) ^ 4 ≤ (16 : ℝ) ^ (m + 1) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    let x : ℝ := ((m + 1 : ℕ) : ℝ)
    have hx : (1 : ℝ) ≤ x := by simp only [x]; exact_mod_cast Nat.succ_pos m
    have h1 : (x + 1) ^ 2 ≤ 4 * x ^ 2 := by nlinarith
    have h2 : (x + 1) ^ 4 ≤ 16 * x ^ 4 := by nlinarith [sq_nonneg (x + 1)]
    have hcast : ((m + 1 + 1 : ℕ) : ℝ) = x + 1 := by simp only [x]; push_cast; ring
    rw [hcast]
    calc (x + 1) ^ 4 ≤ 16 * x ^ 4 := h2
      _ ≤ 16 * (16 : ℝ) ^ (m + 1) := by linarith
      _ = (16 : ℝ) ^ (m + 1 + 1) := by ring

private lemma exp_neg_three_le : exp (-3) ≤ 1 / 16 := by
  have he : (27 / 10 : ℝ) < exp 1 := by linarith [Real.exp_one_gt_d9]
  have h2 : (27 / 10 : ℝ) ^ 2 < exp 1 ^ 2 := by nlinarith
  have h3 : (16 : ℝ) < exp 3 := by
    have hpow : exp 3 = exp 1 ^ 3 := by rw [← exp_nat_mul]; norm_num
    rw [hpow]
    nlinarith
  rw [exp_neg, one_div]
  exact inv_anti₀ (by norm_num) h3.le

private lemma exp_neg_four_le : exp (-4) ≤ 1 / 53 := by
  have he : (27 / 10 : ℝ) < exp 1 := by linarith [Real.exp_one_gt_d9]
  have h2 : (27 / 10 : ℝ) ^ 2 < exp 1 ^ 2 := by nlinarith
  have h4 : (53 : ℝ) < exp 4 := by
    have hpow : exp 4 = exp 1 ^ 4 := by rw [← exp_nat_mul]; norm_num
    rw [hpow]
    nlinarith
  rw [exp_neg, one_div]
  exact inv_anti₀ (by norm_num) h4.le

private lemma exp_neg_twelve_le : exp (-12) ≤ 1 / 100000 := by
  have he : (27 / 10 : ℝ) < exp 1 := by linarith [Real.exp_one_gt_d9]
  have h2 : (27 / 10 : ℝ) ^ 2 < exp 1 ^ 2 := by nlinarith
  have h4 : (50 : ℝ) < exp 4 := by
    have hpow : exp 4 = exp 1 ^ 4 := by rw [← exp_nat_mul]; norm_num
    rw [hpow]
    nlinarith
  have h8 : (2500 : ℝ) < exp 4 ^ 2 := by nlinarith
  have h12 : (100000 : ℝ) < exp 12 := by
    have hpow : exp 12 = exp 4 ^ 3 := by rw [← exp_nat_mul]; norm_num
    rw [hpow]
    nlinarith
  rw [exp_neg, one_div]
  exact inv_anti₀ (by norm_num) h12.le

private lemma g_le_four_f {t : ℝ} (ht : 1 / 2 ≤ t) : g t ≤ 4 * f t := by
  have ht0 : 0 < t := by linarith
  have hgf := (summable_g ht0).sum_add_tsum_nat_add 3
  have hff := (summable_f ht0).sum_add_tsum_nat_add 3
  have htail_f : 0 ≤ ∑' k : ℕ, ((k + 3 : ℕ) : ℝ) ^ 2 * exp (-((k + 3 : ℕ) : ℝ) ^ 2 * t) :=
    tsum_nonneg fun k => by positivity
  have htail_g : (∑' k : ℕ, ((k + 3 : ℕ) : ℝ) ^ 4 * exp (-((k + 3 : ℕ) : ℝ) ^ 2 * t)) ≤
      3 * exp (-t) := by
    have hgeom : Summable fun k : ℕ => (81 / 53 * exp (-t)) * (1 / 4 : ℝ) ^ k :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hle : (∑' k : ℕ, ((k + 3 : ℕ) : ℝ) ^ 4 * exp (-((k + 3 : ℕ) : ℝ) ^ 2 * t)) ≤
        ∑' k : ℕ, (81 / 53 * exp (-t)) * (1 / 4 : ℝ) ^ k := by
      refine ((summable_nat_add_iff 3).mpr (summable_g ht0)).tsum_le_tsum (fun k => ?_) hgeom
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hexp_le : -((k + 3 : ℕ) : ℝ) ^ 2 * t ≤ -t + (-4) + (k : ℝ) * (-3) := by
        push_cast
        nlinarith [sq_nonneg (k : ℝ)]
      have hexp : exp (-((k + 3 : ℕ) : ℝ) ^ 2 * t) ≤
          exp (-t) * exp (-4) * exp (-3) ^ k := by
        calc exp (-((k + 3 : ℕ) : ℝ) ^ 2 * t)
            ≤ exp (-t + (-4) + (k : ℝ) * (-3)) := exp_le_exp.mpr hexp_le
          _ = exp (-t) * exp (-4) * exp ((k : ℝ) * (-3)) := by rw [exp_add, exp_add]
          _ = exp (-t) * exp (-4) * exp (-3) ^ k := by rw [exp_nat_mul]
      have h4e : 4 * exp (-3) ≤ 1 / 4 := by linarith [exp_neg_three_le]
      have hpow : (4 : ℝ) ^ k * exp (-3) ^ k ≤ (1 / 4 : ℝ) ^ k := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) h4e k
      calc ((k + 3 : ℕ) : ℝ) ^ 4 * exp (-((k + 3 : ℕ) : ℝ) ^ 2 * t)
          ≤ (81 * (4 : ℝ) ^ k) * (exp (-t) * exp (-4) * exp (-3) ^ k) :=
            mul_le_mul (add_three_pow_four_le k) hexp (exp_pos _).le (by positivity)
        _ = (81 * exp (-t) * exp (-4)) * ((4 : ℝ) ^ k * exp (-3) ^ k) := by ring
        _ ≤ (81 * exp (-t) * (1 / 53)) * (1 / 4 : ℝ) ^ k := by
            refine mul_le_mul ?_ hpow (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_left exp_neg_four_le (by positivity)
        _ = (81 / 53 * exp (-t)) * (1 / 4 : ℝ) ^ k := by ring
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at hle
    have hsimp : (81 / 53 * exp (-t)) * (1 - 1 / 4 : ℝ)⁻¹ = (108 / 53) * exp (-t) := by ring
    rw [hsimp] at hle
    have hexpt : 0 < exp (-t) := exp_pos _
    linarith
  have h1e : -(1 : ℝ) ^ 2 * t = -t := by ring
  have h2e : -(2 : ℝ) ^ 2 * t = -4 * t := by ring
  have hg3 : g t = exp (-t) + 16 * exp (-4 * t) +
      ∑' k : ℕ, ((k + 3 : ℕ) : ℝ) ^ 4 * exp (-((k + 3 : ℕ) : ℝ) ^ 2 * t) := by
    unfold g
    rw [← hgf]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.cast_zero,
      Nat.cast_one, Nat.cast_ofNat, zero_pow (by decide : 4 ≠ 0), zero_mul, zero_add, h1e, h2e]
    norm_num
    ring
  have hf3 : f t = exp (-t) + 4 * exp (-4 * t) +
      ∑' k : ℕ, ((k + 3 : ℕ) : ℝ) ^ 2 * exp (-((k + 3 : ℕ) : ℝ) ^ 2 * t) := by
    unfold f
    rw [← hff]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.cast_zero,
      Nat.cast_one, Nat.cast_ofNat, zero_pow (by decide : 2 ≠ 0), zero_mul, zero_add, h1e, h2e]
    norm_num
    ring
  linarith

private lemma key_small {t : ℝ} (ht : 0 < t) (ht2 : t ≤ 1 / 2) :
    f (4 * t) * g t < 4 * g (4 * t) * f t := by
  let u : ℝ := π ^ 2 / (4 * t)
  have hu : (9 / 2 : ℝ) < u := by
    have hpi : (3 : ℝ) < π := Real.pi_gt_three
    have hpi2 : (9 : ℝ) < π ^ 2 := by nlinarith
    simp only [u]
    rw [lt_div_iff₀ (by positivity)]
    linarith
  have h4t : 0 < 4 * t := by positivity
  have hA4_pos : 0 < A (4 * t) := by
    have h := hA_eq h4t
    have hlhs : 0 < 4 * (4 * t) * √(4 * t) * f (4 * t) := by
      have := f_pos h4t
      positivity
    have hsp : 0 < √π := Real.sqrt_pos.mpr pi_pos
    nlinarith
  have hA4_le : A (4 * t) ≤ 1 := by
    unfold A
    rw [tsum_int_even_eq (fun m => by simp) (summable_A h4t)]
    simp only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_div, sub_zero, neg_zero, exp_zero, mul_one, Int.cast_natCast]
    have hnp : (∑' m : ℕ, (1 - 2 * π ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2 / (4 * t)) *
        exp (-(π ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2 / (4 * t)))) ≤ 0 := by
      refine tsum_nonpos fun m => ?_
      have hm : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
        nlinarith
      have hterm : 1 - 2 * π ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2 / (4 * t) ≤ 0 := by
        have heq : 2 * π ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2 / (4 * t) =
            2 * u * ((m + 1 : ℕ) : ℝ) ^ 2 := by simp only [u]; ring
        rw [heq]
        nlinarith
      exact mul_nonpos_of_nonpos_of_nonneg hterm (exp_pos _).le
    linarith
  have hr_sum : ∑' m : ℕ, (16 / 100000 : ℝ) ^ (m + 1) = (16 / 100000 : ℝ) * (1 - 16 / 100000)⁻¹ := by
    have hpow : (fun m : ℕ => (16 / 100000 : ℝ) ^ (m + 1)) =
        fun m : ℕ => (16 / 100000 : ℝ) * (16 / 100000 : ℝ) ^ m := by
      ext m; ring
    rw [hpow, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  have hgeom16 : Summable fun m : ℕ => (16 / 100000 : ℝ) ^ (m + 1) := by
    have hpow : (fun m : ℕ => (16 / 100000 : ℝ) ^ (m + 1)) =
        fun m : ℕ => (16 / 100000 : ℝ) * (16 / 100000 : ℝ) ^ m := by
      ext m; ring
    rw [hpow]
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hexp3u : exp (-3 * u) ≤ 1 / 100000 := by
    calc exp (-3 * u) ≤ exp (-12) := exp_le_exp.mpr (by linarith)
      _ ≤ 1 / 100000 := exp_neg_twelve_le
  have hAt_gt : 1 / 2 < A t := by
    unfold A
    rw [tsum_int_even_eq (fun m => by simp) (summable_A ht)]
    simp only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_div, sub_zero, neg_zero, exp_zero, mul_one, Int.cast_natCast]
    have hsub : Summable fun m : ℕ =>
        (1 - 2 * π ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2 / t) * exp (-(π ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2 / t)) := by
      simpa only [Int.cast_natCast] using
        (summable_A ht).comp_injective (f := fun m : ℕ => ((m + 1 : ℕ) : ℤ)) (fun a b h => by omega)
    have hbound : (∑' m : ℕ, -((1 - 2 * π ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2 / t) *
        exp (-(π ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2 / t)))) ≤
        ∑' m : ℕ, 8 * (16 / 100000 : ℝ) ^ (m + 1) := by
      refine hsub.neg.tsum_le_tsum (fun m => ?_) (hgeom16.mul_left 8)
      let k : ℝ := ((m + 1 : ℕ) : ℝ)
      have hk1 : (1 : ℝ) ≤ k := by simp only [k]; exact_mod_cast Nat.succ_pos m
      have hrew1 : 2 * π ^ 2 * k ^ 2 / t = 8 * u * k ^ 2 := by simp only [u]; ring
      have hrew2 : -(π ^ 2 * k ^ 2 / t) = -4 * u * k ^ 2 := by simp only [u]; ring
      have hrew0 : -((1 - 2 * π ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2 / t) *
          exp (-(π ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2 / t))) =
          (8 * u * k ^ 2 - 1) * exp (-4 * u * k ^ 2) := by
        change -((1 - 2 * π ^ 2 * k ^ 2 / t) * exp (-(π ^ 2 * k ^ 2 / t))) = _
        rw [hrew1, hrew2]; ring
      rw [hrew0]
      have h4k : -4 * u * k ^ 2 ≤ -u + k * (-3 * u) := by
        have : 0 ≤ (4 * k + 1) * (k - 1) := by nlinarith
        nlinarith
      have hexp : exp (-4 * u * k ^ 2) ≤ exp (-u) * exp (-3 * u) ^ (m + 1) := by
        calc exp (-4 * u * k ^ 2)
            ≤ exp (-u + k * (-3 * u)) := exp_le_exp.mpr h4k
          _ = exp (-u) * exp (((m + 1 : ℕ) : ℝ) * (-3 * u)) := by rw [exp_add]
          _ = exp (-u) * exp (-3 * u) ^ (m + 1) := by rw [exp_nat_mul]
      have huexp : u * exp (-u) ≤ 1 := by
        have h1 : u ≤ exp u := by linarith [Real.add_one_le_exp u]
        have h2 := mul_le_mul_of_nonneg_right h1 (exp_pos (-u)).le
        rwa [← exp_add, add_neg_cancel, exp_zero] at h2
      have hk24 : k ^ 2 ≤ k ^ 4 := by nlinarith
      have hk16 : k ^ 2 ≤ (16 : ℝ) ^ (m + 1) := hk24.trans (succ_pow_four_le m)
      have hpow : (16 : ℝ) ^ (m + 1) * exp (-3 * u) ^ (m + 1) ≤ (16 / 100000 : ℝ) ^ (m + 1) := by
        rw [← mul_pow]
        refine pow_le_pow_left₀ (by positivity) ?_ (m + 1)
        linarith [hexp3u]
      calc (8 * u * k ^ 2 - 1) * exp (-4 * u * k ^ 2)
          ≤ (8 * u * k ^ 2) * (exp (-u) * exp (-3 * u) ^ (m + 1)) :=
            mul_le_mul (by linarith) hexp (exp_pos _).le (by positivity)
        _ = 8 * (u * exp (-u)) * (k ^ 2 * exp (-3 * u) ^ (m + 1)) := by ring
        _ ≤ 8 * 1 * ((16 : ℝ) ^ (m + 1) * exp (-3 * u) ^ (m + 1)) := by
            refine mul_le_mul (by linarith) ?_ (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_right hk16 (by positivity)
        _ ≤ 8 * (16 / 100000 : ℝ) ^ (m + 1) := by linarith
    rw [tsum_neg, tsum_mul_left, hr_sum] at hbound
    norm_num at hbound
    linarith
  have hB4_gt : 2 * u ^ 2 * exp (-u) < B (4 * t) := by
    unfold B
    rw [tsum_int_even_eq (fun m => by simp) (summable_B h4t)]
    simp only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_div, zero_sub, zero_add, Int.cast_natCast]
    have hsub : Summable fun m : ℕ =>
        (π ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2 / (4 * t)) *
        (2 * (π ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2 / (4 * t)) - 3) *
        exp (-(π ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2 / (4 * t))) := by
      simpa only [Int.cast_natCast] using
        (summable_B h4t).comp_injective (f := fun m : ℕ => ((m + 1 : ℕ) : ℤ)) (fun a b h => by omega)
    have hle0 := hsub.le_tsum 0 fun m _ => by
      have hm : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
        nlinarith
      have hrew : π ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2 / (4 * t) = u * ((m + 1 : ℕ) : ℝ) ^ 2 := by
        simp only [u]; ring
      rw [hrew]
      have hpos : 0 ≤ 2 * (u * ((m + 1 : ℕ) : ℝ) ^ 2) - 3 := by nlinarith
      positivity
    have h0eq : (π ^ 2 * ((0 + 1 : ℕ) : ℝ) ^ 2 / (4 * t)) *
        (2 * (π ^ 2 * ((0 + 1 : ℕ) : ℝ) ^ 2 / (4 * t)) - 3) *
        exp (-(π ^ 2 * ((0 + 1 : ℕ) : ℝ) ^ 2 / (4 * t))) =
        u * (2 * u - 3) * exp (-u) := by
      simp only [u, Nat.zero_add, Nat.cast_one, one_pow, mul_one]
    rw [h0eq] at hle0
    have hstrict : 2 * u ^ 2 * exp (-u) < 2 * (u * (2 * u - 3) * exp (-u)) := by
      have he : 0 < exp (-u) := exp_pos _
      nlinarith
    linarith
  have hBt_le : B t ≤ u ^ 2 * exp (-u) := by
    unfold B
    rw [tsum_int_even_eq (fun m => by simp) (summable_B ht)]
    simp only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_div, zero_sub, zero_add, Int.cast_natCast]
    have hsub : Summable fun m : ℕ =>
        (π ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2 / t) *
        (2 * (π ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2 / t) - 3) *
        exp (-(π ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2 / t)) := by
      simpa only [Int.cast_natCast] using
        (summable_B ht).comp_injective (f := fun m : ℕ => ((m + 1 : ℕ) : ℤ)) (fun a b h => by omega)
    have hbound : (∑' m : ℕ, (π ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2 / t) *
        (2 * (π ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2 / t) - 3) *
        exp (-(π ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2 / t))) ≤
        ∑' m : ℕ, (32 * u ^ 2 * exp (-u)) * (16 / 100000 : ℝ) ^ (m + 1) := by
      refine hsub.tsum_le_tsum (fun m => ?_) (hgeom16.mul_left _)
      let k : ℝ := ((m + 1 : ℕ) : ℝ)
      have hk1 : (1 : ℝ) ≤ k := by simp only [k]; exact_mod_cast Nat.succ_pos m
      have hrew1 : π ^ 2 * k ^ 2 / t = 4 * u * k ^ 2 := by simp only [u]; ring
      change (π ^ 2 * k ^ 2 / t) * (2 * (π ^ 2 * k ^ 2 / t) - 3) * exp (-(π ^ 2 * k ^ 2 / t)) ≤ _
      rw [hrew1]
      have h4k : -(4 * u * k ^ 2) ≤ -u + k * (-3 * u) := by
        have : 0 ≤ (4 * k + 1) * (k - 1) := by nlinarith
        nlinarith
      have hexp : exp (-(4 * u * k ^ 2)) ≤ exp (-u) * exp (-3 * u) ^ (m + 1) := by
        calc exp (-(4 * u * k ^ 2))
            ≤ exp (-u + k * (-3 * u)) := exp_le_exp.mpr h4k
          _ = exp (-u) * exp (((m + 1 : ℕ) : ℝ) * (-3 * u)) := by rw [exp_add]
          _ = exp (-u) * exp (-3 * u) ^ (m + 1) := by rw [exp_nat_mul]
      have hpoly : (4 * u * k ^ 2) * (2 * (4 * u * k ^ 2) - 3) ≤ 32 * u ^ 2 * (16 : ℝ) ^ (m + 1) := by
        have hk4 : k ^ 4 ≤ (16 : ℝ) ^ (m + 1) := succ_pow_four_le m
        have h1 : (4 * u * k ^ 2) * (2 * (4 * u * k ^ 2) - 3) ≤ 32 * u ^ 2 * k ^ 4 := by
          nlinarith [sq_nonneg k]
        have h2 : 32 * u ^ 2 * k ^ 4 ≤ 32 * u ^ 2 * (16 : ℝ) ^ (m + 1) :=
          mul_le_mul_of_nonneg_left hk4 (by positivity)
        linarith
      have hpow : (16 : ℝ) ^ (m + 1) * exp (-3 * u) ^ (m + 1) ≤ (16 / 100000 : ℝ) ^ (m + 1) := by
        rw [← mul_pow]
        refine pow_le_pow_left₀ (by positivity) ?_ (m + 1)
        linarith [hexp3u]
      calc (4 * u * k ^ 2) * (2 * (4 * u * k ^ 2) - 3) * exp (-(4 * u * k ^ 2))
          ≤ (32 * u ^ 2 * (16 : ℝ) ^ (m + 1)) * (exp (-u) * exp (-3 * u) ^ (m + 1)) :=
            mul_le_mul hpoly hexp (exp_pos _).le (by positivity)
        _ = (32 * u ^ 2 * exp (-u)) * ((16 : ℝ) ^ (m + 1) * exp (-3 * u) ^ (m + 1)) := by ring
        _ ≤ (32 * u ^ 2 * exp (-u)) * (16 / 100000 : ℝ) ^ (m + 1) :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
    rw [tsum_mul_left, hr_sum] at hbound
    have hc : (32 : ℝ) * ((16 / 100000 : ℝ) * (1 - 16 / 100000)⁻¹) ≤ 1 / 2 := by norm_num
    have hpos : 0 < u ^ 2 * exp (-u) := by positivity
    have hle1 : (32 * u ^ 2 * exp (-u)) * ((16 / 100000 : ℝ) * (1 - 16 / 100000)⁻¹) ≤
        (1 / 2) * (u ^ 2 * exp (-u)) := by
      rw [show (32 * u ^ 2 * exp (-u)) * ((16 / 100000 : ℝ) * (1 - 16 / 100000)⁻¹) =
          ((32 : ℝ) * ((16 / 100000 : ℝ) * (1 - 16 / 100000)⁻¹)) * (u ^ 2 * exp (-u)) by ring]
      exact mul_le_mul_of_nonneg_right hc hpos.le
    linarith
  have hBA : B t * A (4 * t) < B (4 * t) * A t := by
    have h1 : B t * A (4 * t) ≤ (u ^ 2 * exp (-u)) * 1 :=
      mul_le_mul hBt_le hA4_le hA4_pos.le (by positivity)
    have h2a : (2 * u ^ 2 * exp (-u)) * (1 / 2) < B (4 * t) * (1 / 2) :=
      mul_lt_mul_of_pos_right hB4_gt (by norm_num)
    have hB4_pos : 0 < B (4 * t) := by
      have : 0 < 2 * u ^ 2 * exp (-u) := by positivity
      linarith
    have h2b : B (4 * t) * (1 / 2) < B (4 * t) * A t :=
      mul_lt_mul_of_pos_left hAt_gt hB4_pos
    linarith
  have hpi_mul : (√π * B t) * (√π * A (4 * t)) < (√π * B (4 * t)) * (√π * A t) := by
    have h1 := mul_lt_mul_of_pos_left hBA (show 0 < √π * √π by positivity)
    linarith [show √π * √π * (B t * A (4 * t)) = (√π * B t) * (√π * A (4 * t)) by ring,
      show √π * √π * (B (4 * t) * A t) = (√π * B (4 * t)) * (√π * A t) by ring]
  rw [← hB_eq ht, ← hA_eq h4t, ← hB_eq h4t, ← hA_eq ht] at hpi_mul
  have hfac : 0 < (4 * t * √t) * (4 * (4 * t) * √(4 * t)) := by positivity
  have hcancel : (t * g t - 3 / 2 * f t) * f (4 * t) <
      (4 * t * g (4 * t) - 3 / 2 * f (4 * t)) * f t := by
    refine lt_of_mul_lt_mul_left ?_ hfac.le
    linarith [show (4 * t * √t) * (4 * (4 * t) * √(4 * t)) * ((t * g t - 3 / 2 * f t) * f (4 * t)) =
        (4 * t * √t * (t * g t - 3 / 2 * f t)) * (4 * (4 * t) * √(4 * t) * f (4 * t)) by ring,
      show (4 * t * √t) * (4 * (4 * t) * √(4 * t)) * ((4 * t * g (4 * t) - 3 / 2 * f (4 * t)) * f t) =
        (4 * (4 * t) * √(4 * t) * (4 * t * g (4 * t) - 3 / 2 * f (4 * t))) * (4 * t * √t * f t) by ring]
  have hlast : t * (f (4 * t) * g t) < t * (4 * g (4 * t) * f t) := by
    linarith [show (t * g t - 3 / 2 * f t) * f (4 * t) =
        t * (f (4 * t) * g t) - 3 / 2 * (f t * f (4 * t)) by ring,
      show (4 * t * g (4 * t) - 3 / 2 * f (4 * t)) * f t =
        t * (4 * g (4 * t) * f t) - 3 / 2 * (f t * f (4 * t)) by ring]
  exact lt_of_mul_lt_mul_left hlast ht.le

private lemma key (t : ℝ) (ht : 0 < t) : f (4 * t) * g t < 4 * g (4 * t) * f t := by
  by_cases h : 1 / 2 ≤ t
  · have h1 := g_le_four_f h
    have h2 := f_lt_g (show 0 < 4 * t by positivity)
    have hf1 := f_pos ht
    have hf4 := f_pos (show 0 < 4 * t by positivity)
    nlinarith
  · exact key_small ht (le_of_not_ge h)

private lemma hasDerivAt_R {t : ℝ} (ht : 0 < t) :
    HasDerivAt OMA.S_mo_511779.R
      ((-4 * g (4 * t) * f t - f (4 * t) * (-g t)) / f t ^ 2) t := by
  have h4 : HasDerivAt (fun x : ℝ => f (4 * x)) (-4 * g (4 * t)) t := by
    have hlin : HasDerivAt (fun x : ℝ => 4 * x) 4 t := by
      simpa using (hasDerivAt_id t).const_mul (4 : ℝ)
    have hc := (hasDerivAt_f (show 0 < 4 * t by positivity)).comp t hlin
    have hd : -g (4 * t) * 4 = -4 * g (4 * t) := by ring
    rw [← hd]
    exact hc
  have hdiv := h4.div (hasDerivAt_f ht) (f_pos ht).ne'
  have hfun : OMA.S_mo_511779.R = (fun x => f (4 * x)) / f := by
    ext x; exact R_eq x
  rw [hfun]
  exact hdiv

end OMA.P_mo_511779

theorem OMA.solution : type_of% @OMA.S_mo_511779.main := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi (0 : ℝ)) ?_ ?_
  · intro t ht
    exact (OMA.P_mo_511779.hasDerivAt_R ht).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Ioi] at ht
    rw [(OMA.P_mo_511779.hasDerivAt_R ht).deriv]
    refine div_neg_of_neg_of_pos ?_ (sq_pos_of_pos (OMA.P_mo_511779.f_pos ht))
    linarith [OMA.P_mo_511779.key t ht]
