import OMAStatements.S_mo_495930

open scoped Polynomial BigOperators
open MeasureTheory Set Filter Topology

namespace MO495930Proof

open OMA.S_mo_495930

private def ext (φ : Set.Icc (0 : ℝ) 1 → ℝ) (x : ℝ) : ℝ :=
  φ ⟨max 0 (min 1 x), ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩⟩

private lemma ext_continuous {φ : Set.Icc (0 : ℝ) 1 → ℝ} (hφ : Continuous φ) :
    Continuous (ext φ) := by
  unfold ext
  exact hφ.comp (Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _)

private lemma ext_eq_of_mem {φ : Set.Icc (0 : ℝ) 1 → ℝ} {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ext φ x = φ ⟨x, hx⟩ := by
  unfold ext
  congr 1
  ext
  simp [min_eq_right hx.2, max_eq_right hx.1]

private noncomputable def conv (φ : Set.Icc (0 : ℝ) 1 → ℝ) (δ : ℝ) (Q : ℝ[X]) (u : ℝ) : ℝ :=
  ∫ z in (u - δ)..(u + δ), ext φ z * Q.eval (z - u)

private lemma conv_eq_shift (φ : Set.Icc (0 : ℝ) 1 → ℝ) (δ : ℝ) (Q : ℝ[X]) (u : ℝ) :
    conv φ δ Q u = ∫ y in (-δ)..δ, ext φ (u + y) * Q.eval y := by
  unfold conv
  have h := intervalIntegral.integral_comp_add_left (fun z => ext φ z * Q.eval (z - u)) u (a := -δ) (b := δ)
  simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using h.symm

private lemma conv_add (φ : Set.Icc (0 : ℝ) 1 → ℝ) (hφ : Continuous φ) (δ : ℝ) (P Q : ℝ[X]) (u : ℝ) :
    conv φ δ (P + Q) u = conv φ δ P u + conv φ δ Q u := by
  unfold conv
  have hP : IntervalIntegrable (fun z => ext φ z * P.eval (z - u)) volume (u - δ) (u + δ) :=
    ((ext_continuous hφ).mul (P.continuous.comp (continuous_id.sub continuous_const))).intervalIntegrable _ _
  have hQ : IntervalIntegrable (fun z => ext φ z * Q.eval (z - u)) volume (u - δ) (u + δ) :=
    ((ext_continuous hφ).mul (Q.continuous.comp (continuous_id.sub continuous_const))).intervalIntegrable _ _
  have hfn : (fun z => ext φ z * (P + Q).eval (z - u)) =
      fun z => ext φ z * P.eval (z - u) + ext φ z * Q.eval (z - u) := by
    ext z; simp [Polynomial.eval_add, mul_add]
  rw [hfn, intervalIntegral.integral_add hP hQ]

private lemma conv_smul (φ : Set.Icc (0 : ℝ) 1 → ℝ) (δ : ℝ) (c : ℝ) (P : ℝ[X]) (u : ℝ) :
    conv φ δ (Polynomial.C c * P) u = c * conv φ δ P u := by
  unfold conv
  have hfn : (fun z => ext φ z * (Polynomial.C c * P).eval (z - u)) =
      fun z => c * (ext φ z * P.eval (z - u)) := by
    ext z; simp [Polynomial.eval_mul, Polynomial.eval_C]; ring
  rw [hfn, intervalIntegral.integral_const_mul]

private lemma conv_zero (φ : Set.Icc (0 : ℝ) 1 → ℝ) (δ : ℝ) (u : ℝ) :
    conv φ δ 0 u = 0 := by
  unfold conv; simp

private lemma hasDerivAt_integral_window {f : ℝ → ℝ} (hf : Continuous f) (δ u : ℝ) :
    HasDerivAt (fun x => ∫ z in (x - δ)..(x + δ), f z) (f (u + δ) - f (u - δ)) u := by
  have heq : (fun x => ∫ z in (x - δ)..(x + δ), f z) =
      fun x => (∫ z in (0 : ℝ)..(x + δ), f z) - (∫ z in (0 : ℝ)..(x - δ), f z) := by
    ext x
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable (μ := volume) 0 (x - δ))
      (hf.intervalIntegrable (μ := volume) (x - δ) (x + δ))
    linarith
  rw [heq]
  have hR : HasDerivAt (fun x => ∫ z in (0 : ℝ)..(x + δ), f z) (f (u + δ)) u := by
    have h1 : HasDerivAt (fun y => ∫ z in (0 : ℝ)..y, f z) (f (u + δ)) (u + δ) :=
      intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable (μ := volume) _ _)
        (hf.stronglyMeasurableAtFilter volume (𝓝 (u + δ))) hf.continuousAt
    have h2 : HasDerivAt (fun x => x + δ) 1 u := (hasDerivAt_id u).add_const δ
    have h3 := h1.comp u h2
    rw [mul_one] at h3
    exact h3
  have hL : HasDerivAt (fun x => ∫ z in (0 : ℝ)..(x - δ), f z) (f (u - δ)) u := by
    have h1 : HasDerivAt (fun y => ∫ z in (0 : ℝ)..y, f z) (f (u - δ)) (u - δ) :=
      intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable (μ := volume) _ _)
        (hf.stronglyMeasurableAtFilter volume (𝓝 (u - δ))) hf.continuousAt
    have h2 : HasDerivAt (fun x => x - δ) 1 u := (hasDerivAt_id u).sub_const δ
    have h3 := h1.comp u h2
    rw [mul_one] at h3
    exact h3
  exact hR.sub hL

private lemma hasDerivAt_conv_monomial (φ : Set.Icc (0 : ℝ) 1 → ℝ) (hφ : Continuous φ)
    (δ : ℝ) (m : ℕ) (u : ℝ) :
    HasDerivAt (conv φ δ (Polynomial.X ^ m))
      (ext φ (u + δ) * δ ^ m - ext φ (u - δ) * (-δ) ^ m +
        conv φ δ (-(Polynomial.X ^ m).derivative) u) u := by
  have hfn : conv φ δ (Polynomial.X ^ m) =
      fun x => ∑ r ∈ Finset.range (m + 1),
        ((m.choose r : ℝ) * (-x) ^ (m - r)) * (∫ z in (x - δ)..(x + δ), ext φ z * z ^ r) := by
    ext x
    unfold conv
    have hexp : ∀ z : ℝ, ext φ z * (Polynomial.X ^ m).eval (z - x) =
        ∑ r ∈ Finset.range (m + 1),
          ((m.choose r : ℝ) * (-x) ^ (m - r)) * (ext φ z * z ^ r) := by
      intro z
      simp only [Polynomial.eval_pow, Polynomial.eval_X]
      rw [sub_eq_add_neg, add_pow]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      ring
    simp_rw [hexp]
    rw [intervalIntegral.integral_finset_sum]
    · refine Finset.sum_congr rfl fun r _ => ?_
      rw [intervalIntegral.integral_const_mul]
    · intro r _
      exact (continuous_const.mul ((ext_continuous hφ).mul (continuous_pow r))).intervalIntegrable _ _
  rw [hfn]
  have hterm : ∀ r ∈ Finset.range (m + 1),
      HasDerivAt
        (fun x => ((m.choose r : ℝ) * (-x) ^ (m - r)) * (∫ z in (x - δ)..(x + δ), ext φ z * z ^ r))
        ((-(m.choose r : ℝ) * ((m - r : ℕ) : ℝ) * (-u) ^ (m - r - 1)) *
            (∫ z in (u - δ)..(u + δ), ext φ z * z ^ r) +
          ((m.choose r : ℝ) * (-u) ^ (m - r)) *
            (ext φ (u + δ) * (u + δ) ^ r - ext φ (u - δ) * (u - δ) ^ r)) u := by
    intro r _
    have h1 : HasDerivAt (fun x => (-x) ^ (m - r)) (((m - r : ℕ) : ℝ) * (-u) ^ (m - r - 1) * (-1)) u := by
      have ha : HasDerivAt (fun x : ℝ => -x) (-1) u := (hasDerivAt_id u).neg
      exact ha.pow (m - r)
    have h1' : HasDerivAt (fun x => (m.choose r : ℝ) * (-x) ^ (m - r))
        (-(m.choose r : ℝ) * ((m - r : ℕ) : ℝ) * (-u) ^ (m - r - 1)) u := by
      have h := h1.const_mul (m.choose r : ℝ)
      have heq : (m.choose r : ℝ) * (((m - r : ℕ) : ℝ) * (-u) ^ (m - r - 1) * -1) =
          -(m.choose r : ℝ) * ((m - r : ℕ) : ℝ) * (-u) ^ (m - r - 1) := by ring
      rw [heq] at h
      exact h
    have h2 : HasDerivAt (fun x => ∫ z in (x - δ)..(x + δ), ext φ z * z ^ r)
        (ext φ (u + δ) * (u + δ) ^ r - ext φ (u - δ) * (u - δ) ^ r) u :=
      hasDerivAt_integral_window ((ext_continuous hφ).mul (continuous_pow r)) δ u
    exact h1'.mul h2
  have hsum := HasDerivAt.fun_sum hterm
  have hval : ∑ r ∈ Finset.range (m + 1),
      ((-(m.choose r : ℝ) * ((m - r : ℕ) : ℝ) * (-u) ^ (m - r - 1)) *
          (∫ z in (u - δ)..(u + δ), ext φ z * z ^ r) +
        ((m.choose r : ℝ) * (-u) ^ (m - r)) *
          (ext φ (u + δ) * (u + δ) ^ r - ext φ (u - δ) * (u - δ) ^ r)) =
      ext φ (u + δ) * δ ^ m - ext φ (u - δ) * (-δ) ^ m +
        conv φ δ (-(Polynomial.X ^ m).derivative) u := by
    rw [Finset.sum_add_distrib]
    have hbdry : ∑ r ∈ Finset.range (m + 1),
        ((m.choose r : ℝ) * (-u) ^ (m - r)) *
          (ext φ (u + δ) * (u + δ) ^ r - ext φ (u - δ) * (u - δ) ^ r) =
        ext φ (u + δ) * δ ^ m - ext φ (u - δ) * (-δ) ^ m := by
      have hsplit : ∀ r : ℕ,
          ((m.choose r : ℝ) * (-u) ^ (m - r)) *
            (ext φ (u + δ) * (u + δ) ^ r - ext φ (u - δ) * (u - δ) ^ r) =
          ext φ (u + δ) * ((u + δ) ^ r * (-u) ^ (m - r) * (m.choose r : ℝ)) -
          ext φ (u - δ) * ((u - δ) ^ r * (-u) ^ (m - r) * (m.choose r : ℝ)) := by
        intro r; ring
      simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [← add_pow (u + δ) (-u) m, ← add_pow (u - δ) (-u) m]
      have h1 : u + δ + -u = δ := by ring
      have h2 : u - δ + -u = -δ := by ring
      rw [h1, h2]
    have hbulk : ∑ r ∈ Finset.range (m + 1),
        (-(m.choose r : ℝ) * ((m - r : ℕ) : ℝ) * (-u) ^ (m - r - 1)) *
          (∫ z in (u - δ)..(u + δ), ext φ z * z ^ r) =
        conv φ δ (-(Polynomial.X ^ m).derivative) u := by
      cases m with
      | zero =>
        simp [conv]
      | succ k =>
        rw [Finset.sum_range_succ]
        simp only [Nat.sub_self, Nat.cast_zero, mul_zero, zero_mul, add_zero]
        unfold conv
        have hderiv : (-(Polynomial.X ^ (k + 1)).derivative) =
            Polynomial.C (-((k + 1 : ℕ) : ℝ)) * Polynomial.X ^ k := by
          simp; ring
        rw [hderiv]
        have hexp : ∀ z : ℝ, ext φ z * (Polynomial.C (-((k + 1 : ℕ) : ℝ)) * Polynomial.X ^ k).eval (z - u) =
            ∑ r ∈ Finset.range (k + 1),
              (-((k + 1).choose r : ℝ) * (((k + 1) - r : ℕ) : ℝ) * (-u) ^ ((k + 1) - r - 1)) *
                (ext φ z * z ^ r) := by
          intro z
          simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
          rw [sub_eq_add_neg, add_pow, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r hr => ?_
          have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          have hsub1 : (k + 1) - r - 1 = k - r := by omega
          have hch : ((k + 1).choose r : ℝ) * (((k + 1) - r : ℕ) : ℝ) =
              ((k + 1 : ℕ) : ℝ) * (k.choose r : ℝ) := by
            have hnat : (k + 1).choose r * (k + 1 - r) = (k + 1) * k.choose r := by
              have hsym : (k + 1).choose r = (k + 1).choose (k + 1 - r) :=
                (Nat.choose_symm (by omega)).symm
              have hsym2 : k.choose r = k.choose (k - r) :=
                (Nat.choose_symm hrk).symm
              rw [hsym, hsym2]
              have hsub : k + 1 - r = (k - r) + 1 := by omega
              rw [hsub]
              have := Nat.add_one_mul_choose_eq k (k - r)
              linarith
            exact_mod_cast hnat
          rw [hsub1]
          linear_combination (ext φ z * z ^ r * (-u) ^ (k - r)) * hch
        simp_rw [hexp]
        rw [intervalIntegral.integral_finset_sum]
        · refine Finset.sum_congr rfl fun r _ => ?_
          rw [intervalIntegral.integral_const_mul]
        · intro r _
          exact (continuous_const.mul ((ext_continuous hφ).mul (continuous_pow r))).intervalIntegrable _ _
    linarith [hbdry, hbulk]
  rw [hval] at hsum
  exact hsum

private lemma hasDerivAt_conv_general (φ : Set.Icc (0 : ℝ) 1 → ℝ) (hφ : Continuous φ)
    (δ : ℝ) (Q : ℝ[X]) (u : ℝ) :
    HasDerivAt (conv φ δ Q)
      (ext φ (u + δ) * Q.eval δ - ext φ (u - δ) * Q.eval (-δ) +
        conv φ δ (-Q.derivative) u) u := by
  induction Q using Polynomial.induction_on' with
  | add P R hP hR =>
    have hfun : conv φ δ (P + R) = fun x => conv φ δ P x + conv φ δ R x := by
      ext x; exact conv_add φ hφ δ P R x
    rw [hfun]
    have hsum := hP.add hR
    have hval : (ext φ (u + δ) * P.eval δ - ext φ (u - δ) * P.eval (-δ) +
          conv φ δ (-P.derivative) u) +
        (ext φ (u + δ) * R.eval δ - ext φ (u - δ) * R.eval (-δ) +
          conv φ δ (-R.derivative) u) =
        ext φ (u + δ) * (P + R).eval δ - ext φ (u - δ) * (P + R).eval (-δ) +
          conv φ δ (-(P + R).derivative) u := by
      have hder : -(P + R).derivative = (-P.derivative) + (-R.derivative) := by
        simp [Polynomial.derivative_add]; ring
      rw [hder, conv_add φ hφ δ]
      simp only [Polynomial.eval_add]
      ring
    rw [hval] at hsum
    exact hsum
  | monomial m a =>
    have hfun : conv φ δ (Polynomial.monomial m a) = fun x => a * conv φ δ (Polynomial.X ^ m) x := by
      ext x
      rw [← Polynomial.C_mul_X_pow_eq_monomial, conv_smul]
    rw [hfun]
    have h1 := (hasDerivAt_conv_monomial φ hφ δ m u).const_mul a
    have hval : a * (ext φ (u + δ) * δ ^ m - ext φ (u - δ) * (-δ) ^ m +
          conv φ δ (-(Polynomial.X ^ m).derivative) u) =
        ext φ (u + δ) * (Polynomial.monomial m a).eval δ -
          ext φ (u - δ) * (Polynomial.monomial m a).eval (-δ) +
          conv φ δ (-(Polynomial.monomial m a).derivative) u := by
      have hder : -(Polynomial.monomial m a).derivative =
          Polynomial.C a * (-(Polynomial.X ^ m).derivative) := by
        rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.derivative_C_mul]
        ring
      rw [hder, conv_smul]
      simp only [Polynomial.eval_monomial]
      ring
    rw [hval] at h1
    exact h1

private lemma hasDerivAt_conv (φ : Set.Icc (0 : ℝ) 1 → ℝ) (hφ : Continuous φ)
    (δ : ℝ) (Q : ℝ[X]) (hpos : Q.eval δ = 0) (hneg : Q.eval (-δ) = 0) (u : ℝ) :
    HasDerivAt (conv φ δ Q) (conv φ δ (-Q.derivative) u) u := by
  have h := hasDerivAt_conv_general φ hφ δ Q u
  simpa [hpos, hneg] using h

private noncomputable def bumpPoly (δ : ℝ) (k : ℕ) : ℝ[X] :=
  (Polynomial.C (δ ^ 2) - Polynomial.X ^ 2) ^ (k + 1)

private noncomputable def bumpSeq (δ : ℝ) (k : ℕ) : ℕ → ℝ[X]
  | 0 => bumpPoly δ k
  | j + 1 => -(bumpSeq δ k j).derivative

private lemma dvd_bumpSeq_sub (δ : ℝ) (k : ℕ) :
    ∀ j ≤ k + 1, (Polynomial.X - Polynomial.C δ) ^ (k + 1 - j) ∣ bumpSeq δ k j := by
  intro j
  induction j with
  | zero =>
    intro _
    simp only [Nat.sub_zero, bumpSeq, bumpPoly]
    refine pow_dvd_pow_of_dvd ?_ (k + 1)
    refine ⟨-(Polynomial.X + Polynomial.C δ), ?_⟩
    rw [map_pow]; ring
  | succ j ih =>
    intro hj
    have hdvd := ih (by omega)
    rcases hdvd with ⟨S, hS⟩
    have hsub : k + 1 - j = (k + 1 - (j + 1)) + 1 := by omega
    rw [hsub] at hS
    simp only [bumpSeq, hS]
    rw [Polynomial.derivative_mul, Polynomial.derivative_pow]
    simp only [Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C, sub_zero,
      mul_one, Nat.add_sub_cancel]
    refine ⟨-(Polynomial.C (((k + 1 - (j + 1)) + 1 : ℕ) : ℝ) * S +
        (Polynomial.X - Polynomial.C δ) * S.derivative), ?_⟩
    rw [pow_succ]
    ring

private lemma dvd_bumpSeq_add (δ : ℝ) (k : ℕ) :
    ∀ j ≤ k + 1, (Polynomial.X + Polynomial.C δ) ^ (k + 1 - j) ∣ bumpSeq δ k j := by
  intro j
  induction j with
  | zero =>
    intro _
    simp only [Nat.sub_zero, bumpSeq, bumpPoly]
    refine pow_dvd_pow_of_dvd ?_ (k + 1)
    refine ⟨-(Polynomial.X - Polynomial.C δ), ?_⟩
    rw [map_pow]; ring
  | succ j ih =>
    intro hj
    have hdvd := ih (by omega)
    rcases hdvd with ⟨S, hS⟩
    have hsub : k + 1 - j = (k + 1 - (j + 1)) + 1 := by omega
    rw [hsub] at hS
    simp only [bumpSeq, hS]
    rw [Polynomial.derivative_mul, Polynomial.derivative_pow]
    simp only [Polynomial.derivative_add, Polynomial.derivative_X, Polynomial.derivative_C, add_zero,
      mul_one, Nat.add_sub_cancel]
    refine ⟨-(Polynomial.C (((k + 1 - (j + 1)) + 1 : ℕ) : ℝ) * S +
        (Polynomial.X + Polynomial.C δ) * S.derivative), ?_⟩
    rw [pow_succ]
    ring

private lemma bumpSeq_eval_pm_eq_zero (δ : ℝ) (k j : ℕ) (hj : j ≤ k) :
    (bumpSeq δ k j).eval δ = 0 ∧ (bumpSeq δ k j).eval (-δ) = 0 := by
  have h1 : k + 1 - j ≥ 1 := by omega
  constructor
  · rcases dvd_bumpSeq_sub δ k j (by omega) with ⟨S, hS⟩
    rw [hS, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_pow (by omega), zero_mul]
  · rcases dvd_bumpSeq_add δ k j (by omega) with ⟨S, hS⟩
    rw [hS, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_C, neg_add_cancel, zero_pow (by omega), zero_mul]

private lemma taylor_rem_bound {a b M : ℝ} (hab : a ≤ b) (hM : 0 ≤ M) :
    ∀ (k : ℕ) (F : ℕ → ℝ → ℝ),
      (∀ j ≤ k, ∀ u ∈ Set.Icc a b, HasDerivAt (F j) (F (j + 1) u) u) →
      (∀ u ∈ Set.Icc a b, |F (k + 1) u| ≤ M) →
      ∀ x ∈ Set.Icc a b,
        |F 0 x - ∑ j ∈ Finset.range (k + 1), (F j a / (j.factorial : ℝ)) * (x - a) ^ j| ≤
          M * (x - a) ^ (k + 1) := by
  intro k
  induction k with
  | zero =>
    intro F hder hbd x hx
    simp only [Finset.range_one, Finset.sum_singleton, Nat.factorial_zero, Nat.cast_one, div_one,
      pow_zero, mul_one, zero_add, pow_one]
    have hdiff : ∀ u ∈ Set.Icc a x, HasDerivWithinAt (F 0) (F 1 u) (Set.Icc a x) u :=
      fun u hu => (hder 0 le_rfl u ⟨hu.1, hu.2.trans hx.2⟩).hasDerivWithinAt
    have hnorm : ∀ u ∈ Set.Icc a x, ‖F 1 u‖ ≤ M :=
      fun u hu => by simpa [Real.norm_eq_abs] using hbd u ⟨hu.1, hu.2.trans hx.2⟩
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hdiff hnorm
      (convex_Icc a x) ⟨le_rfl, hx.1⟩ ⟨hx.1, le_rfl⟩
    simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hx.1)] using hmvt
  | succ k ih =>
    intro F hder hbd x hx
    let R : ℝ → ℝ := fun t =>
      F 0 t - ∑ j ∈ Finset.range (k + 2), (F j a / (j.factorial : ℝ)) * (t - a) ^ j
    let R' : ℝ → ℝ := fun t =>
      F 1 t - ∑ j ∈ Finset.range (k + 1), (F (j + 1) a / (j.factorial : ℝ)) * (t - a) ^ j
    have hRa : R a = 0 := by
      dsimp only [R]
      rw [Finset.sum_range_succ']
      simp only [Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, mul_one, sub_self,
        zero_pow (Nat.succ_ne_zero _), mul_zero, Finset.sum_const_zero, zero_add, sub_self]
    have hRder : ∀ u ∈ Set.Icc a x, HasDerivAt R (R' u) u := by
      intro u hu
      have h0 : HasDerivAt (F 0) (F 1 u) u := hder 0 (Nat.zero_le _) u ⟨hu.1, hu.2.trans hx.2⟩
      have hsum : HasDerivAt
          (fun t => ∑ j ∈ Finset.range (k + 2), (F j a / (j.factorial : ℝ)) * (t - a) ^ j)
          (∑ j ∈ Finset.range (k + 1), (F (j + 1) a / (j.factorial : ℝ)) * (u - a) ^ j) u := by
        have hsplit : (fun t => ∑ j ∈ Finset.range (k + 2), (F j a / (j.factorial : ℝ)) * (t - a) ^ j) =
            fun t => (∑ j ∈ Finset.range (k + 1), (F (j + 1) a / ((j + 1).factorial : ℝ)) * (t - a) ^ (j + 1)) +
              F 0 a := by
          ext t
          rw [Finset.sum_range_succ']
          simp
        rw [hsplit]
        have hterm : ∀ j ∈ Finset.range (k + 1),
            HasDerivAt (fun t => (F (j + 1) a / ((j + 1).factorial : ℝ)) * (t - a) ^ (j + 1))
              ((F (j + 1) a / (j.factorial : ℝ)) * (u - a) ^ j) u := by
          intro j _
          have hp : HasDerivAt (fun t : ℝ => (t - a) ^ (j + 1)) (((j + 1 : ℕ) : ℝ) * (u - a) ^ j) u := by
            have h1 := (hasDerivAt_pow (j + 1) (u - a)).comp u ((hasDerivAt_id u).sub_const a)
            simp only [mul_one] at h1
            exact h1
          have hcm := hp.const_mul (F (j + 1) a / ((j + 1).factorial : ℝ))
          have hval : (F (j + 1) a / ((j + 1).factorial : ℝ)) * (((j + 1 : ℕ) : ℝ) * (u - a) ^ j) =
              (F (j + 1) a / (j.factorial : ℝ)) * (u - a) ^ j := by
            rw [Nat.factorial_succ, Nat.cast_mul]
            have hne : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            field_simp [hne]
          rw [hval] at hcm
          exact hcm
        exact (HasDerivAt.fun_sum hterm).add_const (F 0 a)
      exact h0.sub hsum
    have hR'bd : ∀ u ∈ Set.Icc a x, ‖R' u‖ ≤ M * (x - a) ^ (k + 1) := by
      intro u hu
      have hih := ih (fun j => F (j + 1))
        (fun j hj v hv => hder (j + 1) (by omega) v hv)
        (fun v hv => hbd v hv) u ⟨hu.1, hu.2.trans hx.2⟩
      rw [Real.norm_eq_abs]
      refine hih.trans ?_
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (sub_nonneg.mpr hu.1) (sub_le_sub_right hu.2 a) (k + 1)) hM
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u hu => (hRder u hu).hasDerivWithinAt) hR'bd
      (convex_Icc a x) ⟨le_rfl, hx.1⟩ ⟨hx.1, le_rfl⟩
    rw [hRa, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hx.1)] at hmvt
    calc |F 0 x - ∑ j ∈ Finset.range (k + 2), F j a / (j.factorial : ℝ) * (x - a) ^ j|
        ≤ M * (x - a) ^ (k + 1) * (x - a) := hmvt
      _ = M * (x - a) ^ (k + 2) := by rw [pow_succ]; ring

private lemma poly_of_iterated_deriv_zero {α β : ℝ} :
    ∀ (k : ℕ) (F : ℕ → ℝ → ℝ),
      (∀ j < k, ∀ u ∈ Set.Ioo α β, HasDerivAt (F j) (F (j + 1) u) u) →
      (∀ u ∈ Set.Ioo α β, F k u = 0) →
      ∃ P : ℝ[X], P.degree < (k : WithBot ℕ) ∧ ∀ u ∈ Set.Ioo α β, F 0 u = P.eval u := by
  intro k
  induction k with
  | zero =>
    intro F _ h0
    refine ⟨0, ?_, fun u hu => by simp [h0 u hu]⟩
    simp
  | succ k ih =>
    intro F hder h0
    obtain ⟨Q, hQdeg, hQeq⟩ := ih (fun j => F (j + 1))
      (fun j hj u hu => hder (j + 1) (by omega) u hu) h0
    -- Construct antiderivative polynomial R of Q
    let R : ℝ[X] := ∑ i ∈ Finset.range k,
      Polynomial.C (Q.coeff i / ((i + 1 : ℕ) : ℝ)) * Polynomial.X ^ (i + 1)
    have hRder : ∀ u : ℝ, HasDerivAt (fun x => R.eval x) (Q.eval u) u := by
      intro u
      have hRderiv : R.derivative = Q := by
        ext n
        rw [Polynomial.derivative_sum, Polynomial.finset_sum_coeff]
        by_cases hnk : n < k
        · rw [Finset.sum_eq_single n]
          · rw [Polynomial.derivative_C_mul_X_pow]
            simp only [Polynomial.coeff_C_mul_X_pow, Nat.add_sub_cancel, ite_true]
            have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            field_simp [hne]
          · intro i _ hin
            rw [Polynomial.derivative_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow]
            simp [hin.symm]
          · intro hnot; exact absurd (Finset.mem_range.mpr hnk) hnot
        · rw [Finset.sum_eq_zero]
          · symm
            apply Polynomial.coeff_eq_zero_of_degree_lt
            exact hQdeg.trans_le (WithBot.coe_le_coe.mpr (Nat.le_of_not_lt hnk))
          · intro i hi
            have hik : i < k := Finset.mem_range.mp hi
            rw [Polynomial.derivative_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow]
            have hne : n ≠ i := by omega
            simp [hne]
      rw [← hRderiv]
      exact R.hasDerivAt u
    have hdiff0 : ∀ u ∈ Set.Ioo α β, HasDerivAt (fun x => F 0 x - R.eval x) 0 u := by
      intro u hu
      have h1 := hder 0 (Nat.zero_lt_succ k) u hu
      have h2 := hRder u
      have h3 := h1.sub h2
      rw [hQeq u hu, sub_self] at h3
      exact h3
    have hconst := IsOpen.exists_is_const_of_deriv_eq_zero isOpen_Ioo isPreconnected_Ioo
      (fun u hu => (hdiff0 u hu).differentiableAt.differentiableWithinAt)
      (fun u hu => (hdiff0 u hu).deriv)
    obtain ⟨c, hc⟩ := hconst
    refine ⟨R + Polynomial.C c, ?_, fun u hu => ?_⟩
    · refine lt_of_le_of_lt (Polynomial.degree_add_le R (Polynomial.C c)) (max_lt ?_ ?_)
      · refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
        refine (Finset.sup_lt_iff (by simp)).mpr fun i hi => ?_
        have hik : i < k := Finset.mem_range.mp hi
        refine lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le (i + 1) _) ?_
        exact WithBot.coe_lt_coe.mpr (Nat.add_lt_add_right hik 1)
      · exact lt_of_le_of_lt Polynomial.degree_C_le (by exact_mod_cast Nat.zero_lt_succ k)
    · have := hc u hu
      simp only [Polynomial.eval_add, Polynomial.eval_C]
      linarith

private lemma conv_mem_topClosure (φ : Set.Icc (0 : ℝ) 1 → ℝ) (hφ : Continuous φ)
    (δ : ℝ) (hδ : 0 < δ) (Q : ℝ[X]) (a x : ℝ)
    (ha1 : 2 * δ ≤ a) (ha2 : a ≤ 1 - 2 * δ) (hx : |x| ≤ δ) :
    (⟨fun t : Set.Icc (0 : ℝ) 1 => conv φ δ Q (a + x * (t : ℝ)), by
      have hcont : Continuous (fun u : ℝ => conv φ δ Q u) := by
        have h1 : ∀ u : ℝ, DifferentiableAt ℝ (conv φ δ Q) u :=
          fun u => (hasDerivAt_conv_general φ hφ δ Q u).differentiableAt
        exact continuous_iff_continuousAt.mpr fun u => (h1 u).continuousAt
      exact hcont.comp (continuous_const.add (continuous_const.mul continuous_subtype_val))⟩ :
      C(Set.Icc (0 : ℝ) 1, ℝ)) ∈
      (Submodule.span ℝ (AffineFamily φ)).topologicalClosure := by
  set F : C(Set.Icc (0 : ℝ) 1, ℝ) :=
    ⟨fun t => conv φ δ Q (a + x * (t : ℝ)), by
      have hcont : Continuous (fun u : ℝ => conv φ δ Q u) :=
        continuous_iff_continuousAt.mpr fun u =>
          (hasDerivAt_conv_general φ hφ δ Q u).differentiableAt.continuousAt
      exact hcont.comp (continuous_const.add (continuous_const.mul continuous_subtype_val))⟩
  change F ∈ closure (Submodule.span ℝ (AffineFamily φ) : Set C(Set.Icc (0 : ℝ) 1, ℝ))
  rw [Metric.mem_closure_iff]
  intro ε hε
  -- Uniform continuity of (y, t) ↦ ext φ (a + x * t + y) * Q.eval y on [-δ, δ] × [0, 1]
  let K : Set (ℝ × ℝ) := Set.Icc (-δ) δ ×ˢ Set.Icc (0 : ℝ) 1
  have hKcomp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  let G : ℝ × ℝ → ℝ := fun p => ext φ (a + x * p.2 + p.1) * Q.eval p.1
  have hGcont : Continuous G := by
    have h1 : Continuous (fun p : ℝ × ℝ => a + x * p.2 + p.1) :=
      (continuous_const.add (continuous_const.mul continuous_snd)).add continuous_fst
    exact ((ext_continuous hφ).comp h1).mul (Q.continuous.comp continuous_fst)
  have hGuc : UniformContinuousOn G K := hKcomp.uniformContinuousOn_of_continuous hGcont.continuousOn
  rw [Metric.uniformContinuousOn_iff] at hGuc
  have hε' : 0 < ε / (4 * δ) := by positivity
  obtain ⟨η, hη, hηspec⟩ := hGuc (ε / (4 * δ)) hε'
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * δ / η)
  have hNpos : 0 < N := by
    by_contra h
    have h0 : N = 0 := by omega
    subst h0
    have : 0 < 2 * δ / η := by positivity
    linarith
  have hNreal : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
  set h : ℝ := 2 * δ / (N : ℝ)
  have hhpos : 0 < h := by positivity
  have hhlt : h < η := by
    rw [div_lt_iff₀ hNreal]
    have := (div_lt_iff₀ hη).mp hN
    linarith
  let y : ℕ → ℝ := fun i => -δ + (i : ℝ) * h
  have hy0 : y 0 = -δ := by simp [y]
  have hyN : y N = δ := by
    dsimp only [y, h]
    field_simp [hNreal.ne']
    ring
  -- Build Riemann sum in span (AffineFamily φ)
  have hmem_aff : ∀ i ∈ Finset.range N,
      ∃ g : C(Set.Icc (0 : ℝ) 1, ℝ), g ∈ AffineFamily φ ∧
        ∀ t : Set.Icc (0 : ℝ) 1, g t = ext φ (a + x * (t : ℝ) + y i) := by
    intro i hi
    have hiN : i < N := Finset.mem_range.mp hi
    have hyi1 : -δ ≤ y i := by
      dsimp only [y]
      have hih : (0 : ℝ) ≤ (i : ℝ) * h := mul_nonneg (Nat.cast_nonneg i) hhpos.le
      linarith
    have hyi2 : y i ≤ δ := by
      dsimp only [y, h]
      have hiR : (i : ℝ) ≤ (N : ℝ) := by exact_mod_cast hiN.le
      have : (i : ℝ) * (2 * δ / (N : ℝ)) ≤ 2 * δ := by
        rw [mul_div_assoc', div_le_iff₀ hNreal]; nlinarith
      linarith
    have ha'0 : 0 ≤ a + y i := by linarith
    have ha'1 : a + y i ≤ 1 := by linarith
    have hx'0 : -(a + y i) ≤ x := by
      have := (abs_le.mp hx).1; linarith
    have hx'1 : x ≤ 1 - (a + y i) := by
      have := (abs_le.mp hx).2; linarith
    refine ⟨⟨fun t => ext φ ((a + y i) + x * (t : ℝ)),
      (ext_continuous hφ).comp (continuous_const.add (continuous_const.mul continuous_subtype_val))⟩,
      ?_, fun t => by dsimp; congr 1; ring⟩
    refine ⟨a + y i, x, ha'0, ha'1, hx'0, hx'1, fun t => ?_⟩
    exact ext_eq_of_mem _
  choose g hg_aff hg_eq using hmem_aff
  let Rsum : C(Set.Icc (0 : ℝ) 1, ℝ) :=
    ∑ i ∈ (Finset.range N).attach, (h * Q.eval (y i.1)) • g i.1 i.2
  refine ⟨Rsum, ?_, ?_⟩
  · refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (hg_aff i.1 i.2))
  · rw [dist_eq_norm, ContinuousMap.norm_lt_iff _ hε]
    intro t
    have hFt : F t = ∑ i ∈ Finset.range N, ∫ s in (y i)..(y (i + 1)), G (s, (t : ℝ)) := by
      change conv φ δ Q (a + x * (t : ℝ)) = _
      rw [conv_eq_shift]
      have hGs : Continuous (fun s : ℝ => G (s, (t : ℝ))) :=
        hGcont.comp (continuous_id.prodMk continuous_const)
      have hpart := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (a := y) (n := N)
        (f := fun s => G (s, (t : ℝ)))
        (fun i _ => hGs.intervalIntegrable _ _)
      rw [hy0, hyN] at hpart
      exact hpart.symm
    have hRt : Rsum t = ∑ i ∈ Finset.range N, ∫ _ in (y i)..(y (i + 1)), G (y i, (t : ℝ)) := by
      have h1 : Rsum t = ∑ i ∈ (Finset.range N).attach, (h * Q.eval (y i.1)) * g i.1 i.2 t := by
        simp [Rsum, ContinuousMap.coe_sum, Finset.sum_apply]
      rw [h1]
      have h2 : ∑ i ∈ (Finset.range N).attach, (h * Q.eval (y i.1)) * g i.1 i.2 t =
          ∑ i ∈ (Finset.range N).attach, ∫ _ in (y i.1)..(y (i.1 + 1)), G (y i.1, (t : ℝ)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hg_eq i.1 i.2 t, intervalIntegral.integral_const, smul_eq_mul]
        have hstep : y (i.1 + 1) - y i.1 = h := by
          dsimp only [y]; push_cast; ring
        rw [hstep]
        dsimp only [G]
        ring
      rw [h2, Finset.sum_attach (Finset.range N) (fun i => ∫ _ in (y i)..(y (i + 1)), G (y i, (t : ℝ)))]
    have hsub : F t - Rsum t =
        ∑ i ∈ Finset.range N, ∫ s in (y i)..(y (i + 1)), (G (s, (t : ℝ)) - G (y i, (t : ℝ))) := by
      rw [hFt, hRt, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hGs : Continuous (fun s : ℝ => G (s, (t : ℝ))) :=
        hGcont.comp (continuous_id.prodMk continuous_const)
      rw [← intervalIntegral.integral_sub (hGs.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _)]
    change ‖F t - Rsum t‖ < ε
    rw [Real.norm_eq_abs, hsub]
    calc |∑ i ∈ Finset.range N, ∫ s in (y i)..(y (i + 1)), (G (s, (t : ℝ)) - G (y i, (t : ℝ)))|
        ≤ ∑ i ∈ Finset.range N, |∫ s in (y i)..(y (i + 1)), (G (s, (t : ℝ)) - G (y i, (t : ℝ)))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ Finset.range N, (ε / (4 * δ)) * h := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hiN : i < N := Finset.mem_range.mp hi
          have hstep : y (i + 1) - y i = h := by dsimp only [y]; push_cast; ring
          have hyle : y i ≤ y (i + 1) := by linarith
          have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := y i) (b := y (i + 1))
            (C := ε / (4 * δ)) (f := fun s => G (s, (t : ℝ)) - G (y i, (t : ℝ))) (by
              intro s hs
              rw [Set.uIoc_of_le hyle] at hs
              have hyi1 : -δ ≤ y i := by
                dsimp only [y]
                have hih : (0 : ℝ) ≤ (i : ℝ) * h := mul_nonneg (Nat.cast_nonneg i) hhpos.le
                linarith
              have hs1 : -δ ≤ s := by linarith [hs.1]
              have hs2 : s ≤ δ := by
                have hy2 : y (i + 1) ≤ δ := by
                  dsimp only [y, h]
                  have hiR : ((i + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hiN
                  have : ((i + 1 : ℕ) : ℝ) * (2 * δ / (N : ℝ)) ≤ 2 * δ := by
                    rw [mul_div_assoc', div_le_iff₀ hNreal]; nlinarith
                  linarith
                linarith [hs.2]
              have hyi2 : y i ≤ δ := by linarith [hs.1, hs2]
              have hdist : dist (s, (t : ℝ)) (y i, (t : ℝ)) < η := by
                rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq,
                  abs_of_pos (sub_pos.mpr hs.1)]
                linarith [hs.2, hstep, hhlt]
              have hval := hηspec (s, (t : ℝ)) ⟨⟨hs1, hs2⟩, t.2⟩ (y i, (t : ℝ)) ⟨⟨hyi1, hyi2⟩, t.2⟩ hdist
              rw [Real.dist_eq] at hval
              rw [Real.norm_eq_abs]
              exact hval.le)
          rw [Real.norm_eq_abs, hstep, abs_of_pos hhpos] at hbd
          exact hbd
      _ = (N : ℝ) * ((ε / (4 * δ)) * h) := by simp
      _ = ε / 2 := by dsimp only [h]; field_simp [hNreal.ne', hδ.ne']; ring
      _ < ε := half_lt_self hε

private lemma bumpNorm_pos {δ : ℝ} (hδ : 0 < δ) (k : ℕ) :
    0 < ∫ y in (-δ)..δ, (bumpPoly δ k).eval y := by
  have hlt : -δ < δ := by linarith
  refine intervalIntegral.integral_pos hlt ?_ ?_ ?_
  · exact (bumpPoly δ k).continuous.continuousOn
  · intro y hy
    simp only [bumpPoly, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_C,
      Polynomial.eval_X]
    refine pow_nonneg ?_ (k + 1)
    nlinarith [hy.1, hy.2]
  · refine ⟨0, ⟨by linarith, by linarith⟩, ?_⟩
    simp only [bumpPoly, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_C,
      Polynomial.eval_X, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
    exact pow_pos (sq_pos_of_pos hδ) (k + 1)

private lemma conv_div_norm_tendsto (φ : Set.Icc (0 : ℝ) 1 → ℝ) (hφ : Continuous φ)
    (k : ℕ) (u : ℝ) :
    ∀ ε > 0, ∃ δ₀ > 0, ∀ δ, 0 < δ → δ < δ₀ →
      |conv φ δ (bumpPoly δ k) u / (∫ y in (-δ)..δ, (bumpPoly δ k).eval y) - ext φ u| ≤ ε := by
  intro ε hε
  have hcont := (ext_continuous hφ).continuousAt (x := u)
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨δ₀, hδ₀, hspec⟩ := hcont ε hε
  refine ⟨δ₀, hδ₀, fun δ hδ hδlt => ?_⟩
  set Cδ := ∫ y in (-δ)..δ, (bumpPoly δ k).eval y
  have hCpos : 0 < Cδ := bumpNorm_pos hδ k
  have hnum : conv φ δ (bumpPoly δ k) u - ext φ u * Cδ =
      ∫ y in (-δ)..δ, (ext φ (u + y) - ext φ u) * (bumpPoly δ k).eval y := by
    rw [conv_eq_shift]
    dsimp only [Cδ]
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub]
    · refine intervalIntegral.integral_congr fun y _ => by ring
    · exact (((ext_continuous hφ).comp (continuous_const.add continuous_id)).mul
        (bumpPoly δ k).continuous).intervalIntegrable _ _
    · exact (continuous_const.mul (bumpPoly δ k).continuous).intervalIntegrable _ _
  have hsub : conv φ δ (bumpPoly δ k) u / Cδ - ext φ u =
      (conv φ δ (bumpPoly δ k) u - ext φ u * Cδ) / Cδ := by
    field_simp [hCpos.ne']
  rw [hsub, abs_div, abs_of_pos hCpos, div_le_iff₀ hCpos, hnum]
  have hle : -δ ≤ δ := by linarith
  have hint_pos : IntervalIntegrable (fun y => ε * (bumpPoly δ k).eval y) volume (-δ) δ :=
    (continuous_const.mul (bumpPoly δ k).continuous).intervalIntegrable _ _
  have hint_f : IntervalIntegrable (fun y => (ext φ (u + y) - ext φ u) * (bumpPoly δ k).eval y)
      volume (-δ) δ :=
    ((((ext_continuous hφ).comp (continuous_const.add continuous_id)).sub continuous_const).mul
      (bumpPoly δ k).continuous).intervalIntegrable _ _
  calc |∫ y in (-δ)..δ, (ext φ (u + y) - ext φ u) * (bumpPoly δ k).eval y|
      ≤ ∫ y in (-δ)..δ, |(ext φ (u + y) - ext φ u) * (bumpPoly δ k).eval y| := by
        simpa [Real.norm_eq_abs] using
          intervalIntegral.norm_integral_le_integral_norm
            (f := fun y : ℝ => (ext φ (u + y) - ext φ u) * (bumpPoly δ k).eval y) hle
    _ ≤ ∫ y in (-δ)..δ, ε * (bumpPoly δ k).eval y := by
        refine intervalIntegral.integral_mono_on hle hint_f.abs hint_pos fun y hy => ?_
        have hPnn : 0 ≤ (bumpPoly δ k).eval y := by
          simp only [bumpPoly, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_C,
            Polynomial.eval_X]
          exact pow_nonneg (by nlinarith [hy.1, hy.2]) _
        rw [abs_mul, abs_of_nonneg hPnn]
        refine mul_le_mul_of_nonneg_right ?_ hPnn
        have hdist : dist (u + y) u < δ₀ := by
          rw [Real.dist_eq, add_sub_cancel_left]
          have : |y| ≤ δ := abs_le.mpr hy
          linarith
        have hval := hspec hdist
        rw [Real.dist_eq] at hval
        exact hval.le
    _ = ε * Cδ := intervalIntegral.integral_const_mul ε _

private noncomputable def monom (k : ℕ) : C(Set.Icc (0 : ℝ) 1, ℝ) :=
  ⟨fun t => (t : ℝ) ^ k, continuous_subtype_val.pow k⟩

private lemma monom_mem_topClosure (φ : Set.Icc (0 : ℝ) 1 → ℝ) (hφ : Continuous φ)
    (hnp : NonPolynomial φ) :
    ∀ k : ℕ, monom k ∈ (Submodule.span ℝ (AffineFamily φ)).topologicalClosure := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    set S' := (Submodule.span ℝ (AffineFamily φ)).topologicalClosure
    by_contra hk_not
    -- Step 1: Show for every δ ∈ (0, 1/4) and a ∈ (2δ, 1 - 2δ), conv φ δ (bumpSeq δ k k) a = 0
    have hFk_zero : ∀ δ : ℝ, 0 < δ → δ < 1 / 4 →
        ∀ a ∈ Set.Ioo (2 * δ) (1 - 2 * δ), conv φ δ (bumpSeq δ k k) a = 0 := by
      intro δ hδ _ a ha
      set r := min (δ / 2) ((1 - 2 * δ - a) / 2)
      have hr : 0 < r := lt_min (by linarith) (by linarith [ha.2])
      -- Bound |conv φ δ (bumpSeq δ k (k + 1)) u| on [a, a + r]
      have hcont_k1 : Continuous (fun u => conv φ δ (bumpSeq δ k (k + 1)) u) :=
        continuous_iff_continuousAt.mpr fun u =>
          (hasDerivAt_conv_general φ hφ δ (bumpSeq δ k (k + 1)) u).differentiableAt.continuousAt
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (s := Set.Icc a (a + r)) hcont_k1.continuousOn
      set M' := max M 0
      have hM'nn : 0 ≤ M' := le_max_right _ _
      have hM'bd : ∀ u ∈ Set.Icc a (a + r), |conv φ δ (bumpSeq δ k (k + 1)) u| ≤ M' :=
        fun u hu => (show |conv φ δ (bumpSeq δ k (k + 1)) u| ≤ M by
          simpa [Real.norm_eq_abs] using hM u hu).trans (le_max_left _ _)
      -- Prove ((conv φ δ (bumpSeq δ k k) a) / k!) • monom k ∈ S'
      have hsmul_mem : (conv φ δ (bumpSeq δ k k) a / (k.factorial : ℝ)) • monom k ∈ S' := by
        have hS'closed : IsClosed (S' : Set C(Set.Icc (0 : ℝ) 1, ℝ)) :=
          Submodule.isClosed_topologicalClosure _
        rw [← SetLike.mem_coe, ← hS'closed.closure_eq, Metric.mem_closure_iff]
        intro ε hε
        set x := min r (ε / (2 * (M' + 1)))
        have hxpos : 0 < x := lt_min hr (by positivity)
        have hxr : x ≤ r := min_le_left _ _
        have hxδ : |x| ≤ δ := by
          rw [abs_of_pos hxpos]
          have : r ≤ δ / 2 := min_le_left _ _
          linarith
        have hF_mem : (⟨fun t : Set.Icc (0 : ℝ) 1 => conv φ δ (bumpPoly δ k) (a + x * (t : ℝ)), by
            have hcont : Continuous (fun u : ℝ => conv φ δ (bumpPoly δ k) u) :=
              continuous_iff_continuousAt.mpr fun u =>
                (hasDerivAt_conv_general φ hφ δ (bumpPoly δ k) u).differentiableAt.continuousAt
            exact hcont.comp (continuous_const.add (continuous_const.mul continuous_subtype_val))⟩ :
            C(Set.Icc (0 : ℝ) 1, ℝ)) ∈ S' :=
          conv_mem_topClosure φ hφ δ hδ (bumpPoly δ k) a x ha.1.le ha.2.le hxδ
        set Fx : C(Set.Icc (0 : ℝ) 1, ℝ) :=
          ⟨fun t => conv φ δ (bumpPoly δ k) (a + x * (t : ℝ)), by
            have hcont : Continuous (fun u : ℝ => conv φ δ (bumpPoly δ k) u) :=
              continuous_iff_continuousAt.mpr fun u =>
                (hasDerivAt_conv_general φ hφ δ (bumpPoly δ k) u).differentiableAt.continuousAt
            exact hcont.comp (continuous_const.add (continuous_const.mul continuous_subtype_val))⟩
        set Hx : C(Set.Icc (0 : ℝ) 1, ℝ) :=
          (x ^ k)⁻¹ • (Fx - ∑ j ∈ Finset.range k,
            ((conv φ δ (bumpSeq δ k j) a / (j.factorial : ℝ)) * x ^ j) • monom j)
        refine ⟨Hx, ?_, ?_⟩
        · refine Submodule.smul_mem S' _ (Submodule.sub_mem S' hF_mem ?_)
          refine Submodule.sum_mem S' fun j hj => ?_
          exact Submodule.smul_mem S' _ (ih j (Finset.mem_range.mp hj))
        · rw [dist_eq_norm, ContinuousMap.norm_lt_iff _ hε]
          intro t
          have ht0 : (0 : ℝ) ≤ t := t.2.1
          have ht1 : (t : ℝ) ≤ 1 := t.2.2
          have hxt_mem : a + x * (t : ℝ) ∈ Set.Icc a (a + r) := by
            constructor
            · nlinarith
            · nlinarith
          have htay := taylor_rem_bound (a := a) (b := a + r) (M := M') (by linarith) hM'nn k
            (fun j u => conv φ δ (bumpSeq δ k j) u)
            (fun j hj u _ => by
              have hpm := bumpSeq_eval_pm_eq_zero δ k j hj
              exact hasDerivAt_conv φ hφ δ (bumpSeq δ k j) hpm.1 hpm.2 u)
            hM'bd (a + x * (t : ℝ)) hxt_mem
          have hsub_eq : a + x * (t : ℝ) - a = x * (t : ℝ) := by ring
          rw [hsub_eq, Finset.sum_range_succ] at htay
          have hxt_le : (x * (t : ℝ)) ^ (k + 1) ≤ x ^ (k + 1) := by
            refine pow_le_pow_left₀ (by positivity) ?_ (k + 1)
            nlinarith
          have hbd1 : |conv φ δ (bumpPoly δ k) (a + x * (t : ℝ)) -
              (∑ j ∈ Finset.range k, (conv φ δ (bumpSeq δ k j) a / (j.factorial : ℝ)) * (x * (t : ℝ)) ^ j +
                (conv φ δ (bumpSeq δ k k) a / (k.factorial : ℝ)) * (x * (t : ℝ)) ^ k)| ≤
              M' * x ^ (k + 1) :=
            htay.trans (mul_le_mul_of_nonneg_left hxt_le hM'nn)
          have hxk_pos : 0 < x ^ k := pow_pos hxpos k
          have hdiff_eq : ((conv φ δ (bumpSeq δ k k) a / (k.factorial : ℝ)) • monom k - Hx) t =
              -(x ^ k)⁻¹ * (conv φ δ (bumpPoly δ k) (a + x * (t : ℝ)) -
                (∑ j ∈ Finset.range k, (conv φ δ (bumpSeq δ k j) a / (j.factorial : ℝ)) * (x * (t : ℝ)) ^ j +
                  (conv φ δ (bumpSeq δ k k) a / (k.factorial : ℝ)) * (x * (t : ℝ)) ^ k)) := by
            simp only [ContinuousMap.coe_sub, ContinuousMap.coe_smul, ContinuousMap.coe_sum,
              Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Fx, Hx, monom,
              ContinuousMap.coe_mk]
            have hsum_eq : ∑ j ∈ Finset.range k,
                conv φ δ (bumpSeq δ k j) a / (j.factorial : ℝ) * x ^ j * (t : ℝ) ^ j =
                ∑ j ∈ Finset.range k,
                  conv φ δ (bumpSeq δ k j) a / (j.factorial : ℝ) * (x * (t : ℝ)) ^ j := by
              refine Finset.sum_congr rfl fun j _ => by rw [mul_pow]; ring
            rw [hsum_eq, mul_pow]
            field_simp [hxk_pos.ne']
            ring
          change ‖((conv φ δ (bumpSeq δ k k) a / (k.factorial : ℝ)) • monom k - Hx) t‖ < ε
          rw [Real.norm_eq_abs, hdiff_eq, abs_mul, abs_neg, abs_inv, abs_of_pos hxk_pos]
          calc (x ^ k)⁻¹ * |conv φ δ (bumpPoly δ k) (a + x * (t : ℝ)) -
                (∑ j ∈ Finset.range k, (conv φ δ (bumpSeq δ k j) a / (j.factorial : ℝ)) * (x * (t : ℝ)) ^ j +
                  (conv φ δ (bumpSeq δ k k) a / (k.factorial : ℝ)) * (x * (t : ℝ)) ^ k)|
              ≤ (x ^ k)⁻¹ * (M' * x ^ (k + 1)) :=
                mul_le_mul_of_nonneg_left hbd1 (inv_nonneg.mpr hxk_pos.le)
            _ = M' * x := by rw [pow_succ]; field_simp [hxk_pos.ne']
            _ ≤ M' * (ε / (2 * (M' + 1))) :=
                mul_le_mul_of_nonneg_left (min_le_right _ _) hM'nn
            _ < ε := by
                have hden : 0 < 2 * (M' + 1) := by linarith
                rw [mul_div_assoc', div_lt_iff₀ hden]
                nlinarith
      -- From (c • monom k) ∈ S' and monom k ∉ S', deduce conv φ δ (bumpSeq δ k k) a = 0
      by_contra hne
      have hcne : conv φ δ (bumpSeq δ k k) a / (k.factorial : ℝ) ≠ 0 := by
        have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        exact div_ne_zero hne hfac
      have hmem : monom k ∈ S' := by
        have := Submodule.smul_mem S' (conv φ δ (bumpSeq δ k k) a / (k.factorial : ℝ))⁻¹ hsmul_mem
        rwa [smul_smul, inv_mul_cancel₀ hcne, one_smul] at this
      exact hk_not hmem
    -- Step 2: For every δ ∈ (0, 1/4), conv φ δ (bumpPoly δ k) / Cδ is a polynomial of degree < k on (2δ, 1 - 2δ)
    have hpoly_δ : ∀ δ : ℝ, 0 < δ → δ < 1 / 4 →
        ∃ P : ℝ[X], P.degree < (k : WithBot ℕ) ∧
          ∀ u ∈ Set.Ioo (2 * δ) (1 - 2 * δ),
            conv φ δ (bumpPoly δ k) u / (∫ y in (-δ)..δ, (bumpPoly δ k).eval y) = P.eval u := by
      intro δ hδ hδ4
      obtain ⟨P, hPdeg, hPeq⟩ := poly_of_iterated_deriv_zero (α := 2 * δ) (β := 1 - 2 * δ) k
        (fun j u => conv φ δ (bumpSeq δ k j) u)
        (fun j hj u _ => by
          have hpm := bumpSeq_eval_pm_eq_zero δ k j hj.le
          exact hasDerivAt_conv φ hφ δ (bumpSeq δ k j) hpm.1 hpm.2 u)
        (hFk_zero δ hδ hδ4)
      set Cδ := ∫ y in (-δ)..δ, (bumpPoly δ k).eval y
      refine ⟨Polynomial.C Cδ⁻¹ * P, ?_, fun u hu => ?_⟩
      · by_cases hC0 : Cδ⁻¹ = 0
        · rw [hC0, map_zero, zero_mul, Polynomial.degree_zero]
          exact WithBot.bot_lt_coe k
        · rw [Polynomial.degree_C_mul hC0]
          exact hPdeg
      · rw [Polynomial.eval_mul, Polynomial.eval_C, ← hPeq u hu]
        simp only [bumpSeq]
        ring
    -- Step 3: Deduce φ agrees with a single polynomial on (0, 1), hence on [0, 1]
    have hpoly_all : ∃ P : ℝ[X], ∀ u ∈ Set.Ioo (0 : ℝ) 1, ext φ u = P.eval u := by
      cases k with
      | zero =>
        refine ⟨0, fun u hu => ?_⟩
        simp only [Polynomial.eval_zero]
        by_contra hne
        have hpos : 0 < |ext φ u| / 2 := by positivity
        obtain ⟨δ₀, hδ₀, hspec⟩ := conv_div_norm_tendsto φ hφ 0 u (|ext φ u| / 2) hpos
        set δ := min (min (δ₀ / 2) (1 / 8)) (min (u / 4) ((1 - u) / 4))
        have hδ : 0 < δ := lt_min (lt_min (by linarith) (by norm_num)) (lt_min (by linarith [hu.1]) (by linarith [hu.2]))
        have hδ4 : δ < 1 / 4 := (min_le_left _ _).trans_lt ((min_le_right _ _).trans_lt (by norm_num))
        have hδlt : δ < δ₀ := (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (by linarith))
        have hu_mem : u ∈ Set.Ioo (2 * δ) (1 - 2 * δ) := by
          have h1 : δ ≤ u / 4 := (min_le_right _ _).trans (min_le_left _ _)
          have h2 : δ ≤ (1 - u) / 4 := (min_le_right _ _).trans (min_le_right _ _)
          exact ⟨by linarith, by linarith⟩
        obtain ⟨P, hPdeg, hPeq⟩ := hpoly_δ δ hδ hδ4
        have hP0 : P = 0 := by
          by_contra hPz
          have h1 : (0 : WithBot ℕ) ≤ P.degree := by
            rw [Polynomial.degree_eq_natDegree hPz]; exact_mod_cast Nat.zero_le _
          exact not_lt_of_ge h1 hPdeg
        have hval0 : conv φ δ (bumpPoly δ 0) u / (∫ y in (-δ)..δ, (bumpPoly δ 0).eval y) = 0 := by
          rw [hPeq u hu_mem, hP0, Polynomial.eval_zero]
        have hbd := hspec δ hδ hδlt
        rw [hval0, zero_sub, abs_neg] at hbd
        linarith [abs_pos.mpr hne]
      | succ m =>
        let v : Fin (m + 1) → ℝ := fun i => 1 / 4 + (i : ℝ) / (2 * ((m + 1 : ℕ) : ℝ))
        have hv_inj : Set.InjOn v (Finset.univ : Finset (Fin (m + 1))) := by
          intro i _ j _ hij
          dsimp only [v] at hij
          have hden : (2 * ((m + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
          have h1 : (i : ℝ) = (j : ℝ) := by
            have := add_left_cancel hij
            exact (div_left_inj' hden).mp this
          exact Fin.ext (Nat.cast_injective h1)
        have hv_mem : ∀ i : Fin (m + 1), v i ∈ Set.Ioo (1 / 5 : ℝ) (4 / 5) := by
          intro i
          dsimp only [v]
          have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
          have hi1 : (i : ℝ) < (m + 1 : ℕ) := by exact_mod_cast i.isLt
          have hmpos : (0 : ℝ) < (m + 1 : ℕ) := by positivity
          have hdiv0 : 0 ≤ (i : ℝ) / (2 * ((m + 1 : ℕ) : ℝ)) := by positivity
          have hdiv1 : (i : ℝ) / (2 * ((m + 1 : ℕ) : ℝ)) < 1 / 2 := by
            rw [div_lt_iff₀ (by positivity)]
            linarith
          exact ⟨by linarith, by linarith⟩
        let Pstar : ℝ[X] := Lagrange.interpolate Finset.univ v (fun i => ext φ (v i))
        refine ⟨Pstar, fun u hu => ?_⟩
        by_contra hne
        set err := |ext φ u - Pstar.eval u|
        have herr : 0 < err := abs_pos.mpr (sub_ne_zero.mpr hne)
        set B : ℝ := ∑ i : Fin (m + 1), |(Lagrange.basis Finset.univ v i).eval u|
        have hBnn : 0 ≤ B := Finset.sum_nonneg fun _ _ => abs_nonneg _
        have hε1 : 0 < err / 4 := by linarith
        have hε2 : 0 < err / (4 * (B + 1)) := by positivity
        obtain ⟨δu, hδu, hspecu⟩ := conv_div_norm_tendsto φ hφ (m + 1) u (err / 4) hε1
        have hspecv : ∀ i : Fin (m + 1), ∃ δi > 0, ∀ δ, 0 < δ → δ < δi →
            |conv φ δ (bumpPoly δ (m + 1)) (v i) /
                (∫ y in (-δ)..δ, (bumpPoly δ (m + 1)).eval y) - ext φ (v i)| ≤
              err / (4 * (B + 1)) :=
          fun i => conv_div_norm_tendsto φ hφ (m + 1) (v i) (err / (4 * (B + 1))) hε2
        choose δv hδv hspecv using hspecv
        -- Pick δ smaller than δu, all δv i, 1/12, u/4, (1-u)/4
        set δminV := (Finset.univ : Finset (Fin (m + 1))).inf' Finset.univ_nonempty δv
        have hδminV : 0 < δminV := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ => hδv i
        set δ := min (min (min (δu / 2) (δminV / 2)) (1 / 12)) (min (u / 4) ((1 - u) / 4))
        have hδ : 0 < δ := lt_min (lt_min (lt_min (by linarith) (by linarith)) (by norm_num))
          (lt_min (by linarith [hu.1]) (by linarith [hu.2]))
        have hδ4 : δ < 1 / 4 :=
          (min_le_left _ _).trans_lt ((min_le_right _ _).trans_lt (by norm_num))
        have hδ12 : δ ≤ 1 / 12 := (min_le_left _ _).trans (min_le_right _ _)
        have hδlt_u : δ < δu :=
          (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (by linarith)))
        have hδlt_v : ∀ i : Fin (m + 1), δ < δv i := fun i => by
          have h1 : δ < δminV :=
            (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt ((min_le_right _ _).trans_lt (by linarith)))
          exact h1.trans_le (Finset.inf'_le δv (Finset.mem_univ i))
        obtain ⟨Pδ, hPδdeg, hPδeq⟩ := hpoly_δ δ hδ hδ4
        have hu_mem : u ∈ Set.Ioo (2 * δ) (1 - 2 * δ) := by
          have h1 : δ ≤ u / 4 := (min_le_right _ _).trans (min_le_left _ _)
          have h2 : δ ≤ (1 - u) / 4 := (min_le_right _ _).trans (min_le_right _ _)
          exact ⟨by linarith, by linarith⟩
        have hv_mem' : ∀ i : Fin (m + 1), v i ∈ Set.Ioo (2 * δ) (1 - 2 * δ) := fun i => by
          have := hv_mem i
          exact ⟨by linarith [this.1], by linarith [this.2]⟩
        have hcard : ((Finset.univ : Finset (Fin (m + 1))).card : WithBot ℕ) = ((m + 1 : ℕ) : WithBot ℕ) := by
          simp
        have hPδ_interp : Pδ = Lagrange.interpolate Finset.univ v (fun i => Pδ.eval (v i)) :=
          Lagrange.eq_interpolate hv_inj (by rwa [hcard])
        have hPδ_eval : Pδ.eval u =
            ∑ i : Fin (m + 1), Pδ.eval (v i) * (Lagrange.basis Finset.univ v i).eval u := by
          conv_lhs => rw [hPδ_interp]
          simp [Lagrange.interpolate_apply, Polynomial.eval_finset_sum]
        have hPstar_eval : Pstar.eval u =
            ∑ i : Fin (m + 1), ext φ (v i) * (Lagrange.basis Finset.univ v i).eval u := by
          simp [Pstar, Lagrange.interpolate_apply, Polynomial.eval_finset_sum]
        have hdiff_interp : |Pδ.eval u - Pstar.eval u| ≤ err / 4 := by
          rw [hPδ_eval, hPstar_eval, ← Finset.sum_sub_distrib]
          calc |∑ i : Fin (m + 1), (Pδ.eval (v i) * (Lagrange.basis Finset.univ v i).eval u -
                  ext φ (v i) * (Lagrange.basis Finset.univ v i).eval u)|
              ≤ ∑ i : Fin (m + 1), |Pδ.eval (v i) * (Lagrange.basis Finset.univ v i).eval u -
                  ext φ (v i) * (Lagrange.basis Finset.univ v i).eval u| :=
                Finset.abs_sum_le_sum_abs _ _
            _ = ∑ i : Fin (m + 1), |Pδ.eval (v i) - ext φ (v i)| *
                  |(Lagrange.basis Finset.univ v i).eval u| := by
                refine Finset.sum_congr rfl fun i _ => by rw [← sub_mul, abs_mul]
            _ ≤ ∑ i : Fin (m + 1), (err / (4 * (B + 1))) *
                  |(Lagrange.basis Finset.univ v i).eval u| := by
                refine Finset.sum_le_sum fun i _ => ?_
                refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
                rw [← hPδeq (v i) (hv_mem' i)]
                exact hspecv i δ hδ (hδlt_v i)
            _ = (err / (4 * (B + 1))) * B := by rw [← Finset.mul_sum]
            _ ≤ err / 4 := by
                have hden : 0 < 4 * (B + 1) := by linarith
                rw [div_mul_eq_mul_div, div_le_iff₀ hden]
                nlinarith
        have hdiff_u : |Pδ.eval u - ext φ u| ≤ err / 4 := by
          rw [← hPδeq u hu_mem]
          exact hspecu δ hδ hδlt_u
        have htri : err ≤ |Pδ.eval u - ext φ u| + |Pδ.eval u - Pstar.eval u| := by
          dsimp only [err]
          have : ext φ u - Pstar.eval u = -(Pδ.eval u - ext φ u) + (Pδ.eval u - Pstar.eval u) := by ring
          rw [this]
          exact (abs_add_le _ _).trans (by rw [abs_neg])
        linarith
    -- Step 4: Extend equality from (0, 1) to [0, 1] by continuity and contradict NonPolynomial φ
    obtain ⟨P, hP⟩ := hpoly_all
    have hP_Icc : ∀ t : Set.Icc (0 : ℝ) 1, φ t = P.eval (t : ℝ) := by
      intro t
      have hcl : (t : ℝ) ∈ closure (Set.Ioo (0 : ℝ) 1) := by
        rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
        exact t.2
      have hclosed : IsClosed {x : ℝ | ext φ x = P.eval x} :=
        isClosed_eq (ext_continuous hφ) P.continuous
      have hsub : Set.Ioo (0 : ℝ) 1 ⊆ {x : ℝ | ext φ x = P.eval x} := hP
      have hmem : (t : ℝ) ∈ {x : ℝ | ext φ x = P.eval x} :=
        (closure_minimal hsub hclosed) hcl
      simpa [ext_eq_of_mem t.2] using hmem
    obtain ⟨t, ht⟩ := hnp P
    exact ht (hP_Icc t)

end MO495930Proof

theorem OMA.solution : type_of% @OMA.S_mo_495930.main := by
  intro φ hφ _hmono hnp g ε hε
  set S' := (Submodule.span ℝ (OMA.S_mo_495930.AffineFamily φ)).topologicalClosure
  have hpoly_mem : ∀ p : ℝ[X], p.toContinuousMapOn (Set.Icc (0 : ℝ) 1) ∈ S' := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      have heq : (p + q).toContinuousMapOn (Set.Icc (0 : ℝ) 1) =
          p.toContinuousMapOn (Set.Icc (0 : ℝ) 1) + q.toContinuousMapOn (Set.Icc (0 : ℝ) 1) := by
        ext t; simp
      rw [heq]
      exact Submodule.add_mem S' hp hq
    | monomial k a =>
      have heq : (Polynomial.monomial k a).toContinuousMapOn (Set.Icc (0 : ℝ) 1) =
          a • MO495930Proof.monom k := by
        ext t; simp [MO495930Proof.monom, Polynomial.eval_monomial]
      rw [heq]
      exact Submodule.smul_mem S' a (MO495930Proof.monom_mem_topClosure φ hφ hnp k)
  obtain ⟨p, hp⟩ := exists_polynomial_near_continuousMap 0 1 g (ε / 2) (half_pos hε)
  have hpS' : p.toContinuousMapOn (Set.Icc (0 : ℝ) 1) ∈
      closure (Submodule.span ℝ (OMA.S_mo_495930.AffineFamily φ) : Set C(Set.Icc (0 : ℝ) 1, ℝ)) :=
    hpoly_mem p
  rw [Metric.mem_closure_iff] at hpS'
  obtain ⟨h, hh_span, hh_dist⟩ := hpS' (ε / 2) (half_pos hε)
  refine ⟨h, hh_span, fun t => ?_⟩
  have h1 : |p.toContinuousMapOn (Set.Icc (0 : ℝ) 1) t - g t| < ε / 2 := by
    rw [ContinuousMap.norm_lt_iff _ (half_pos hε)] at hp
    simpa [Real.norm_eq_abs] using hp t
  have h2 : |p.toContinuousMapOn (Set.Icc (0 : ℝ) 1) t - h t| < ε / 2 := by
    rw [dist_eq_norm, ContinuousMap.norm_lt_iff _ (half_pos hε)] at hh_dist
    simpa [Real.norm_eq_abs] using hh_dist t
  have htri : |g t - h t| ≤
      |p.toContinuousMapOn (Set.Icc (0 : ℝ) 1) t - g t| +
      |p.toContinuousMapOn (Set.Icc (0 : ℝ) 1) t - h t| := by
    have : g t - h t = -(p.toContinuousMapOn (Set.Icc (0 : ℝ) 1) t - g t) +
        (p.toContinuousMapOn (Set.Icc (0 : ℝ) 1) t - h t) := by ring
    rw [this]
    exact (abs_add_le _ _).trans (by rw [abs_neg])
  linarith
