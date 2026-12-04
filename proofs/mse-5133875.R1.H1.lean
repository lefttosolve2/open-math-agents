import OMAReductions.R_mse_5133875_R1

open scoped Real FourierTransform
open MeasureTheory Filter Topology Set

namespace OMA_mse_5133875_R1_H1

/-! ### Part 1: Forward differences and the series expansion of `Q n` -/

private def fdiff : ℕ → (ℕ → ℝ) → (ℕ → ℝ)
  | 0, g, m => g m
  | k + 1, g, m => fdiff k g (m + 1) - fdiff k g m

private lemma fdiff_zero (g : ℕ → ℝ) (m : ℕ) : fdiff 0 g m = g m := rfl

private lemma fdiff_succ (k : ℕ) (g : ℕ → ℝ) (m : ℕ) :
    fdiff (k + 1) g m = fdiff k g (m + 1) - fdiff k g m := rfl

private lemma fdiff_shift (k : ℕ) (g : ℕ → ℝ) (m : ℕ) :
    fdiff k (fun t => g (t + 1)) m = fdiff k g (m + 1) := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih =>
    simp only [fdiff_succ, ih]

private lemma fdiff_succ_eq_fdiff_one (k : ℕ) (g : ℕ → ℝ) (m : ℕ) :
    fdiff (k + 1) g m = fdiff k (fun t => g (t + 1) - g t) m := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih =>
    rw [fdiff_succ (k + 1), ih (m + 1), ih m, ← fdiff_succ]

private lemma fdiff_const_mul (k : ℕ) (c : ℝ) (g : ℕ → ℝ) (m : ℕ) :
    fdiff k (fun t => c * g t) m = c * fdiff k g m := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih =>
    simp only [fdiff_succ, ih]
    ring

private lemma fdiff_add (k : ℕ) (g h : ℕ → ℝ) (m : ℕ) :
    fdiff k (fun t => g t + h t) m = fdiff k g m + fdiff k h m := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih =>
    simp only [fdiff_succ, ih]
    ring

private lemma fdiff_sum {ι : Type*} (s : Finset ι) (k : ℕ) (F : ι → ℕ → ℝ) (m : ℕ) :
    fdiff k (fun t => ∑ i ∈ s, F i t) m = ∑ i ∈ s, fdiff k (F i) m := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih =>
    simp only [fdiff_succ, ih, Finset.sum_sub_distrib]

private lemma fdiff_eq_sum (k : ℕ) (g : ℕ → ℝ) (m : ℕ) :
    fdiff k g m =
      ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (k.choose j : ℝ) * g (m + k - j) := by
  induction k generalizing m with
  | zero => simp [fdiff]
  | succ k ih =>
    rw [fdiff_succ, ih (m + 1), ih m]
    rw [Finset.sum_range_succ', Finset.sum_range_succ]
    simp only [Nat.choose_zero_right, Nat.choose_self, pow_zero, Nat.cast_one, one_mul, mul_one,
      Nat.sub_zero]
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.choose_self, pow_zero, Nat.cast_one, one_mul, mul_one,
      Nat.sub_zero]
    have hsub : ∀ j ∈ Finset.range k,
        (-1 : ℝ) ^ (j + 1) * (k.choose (j + 1) : ℝ) * g (m + (k + 1) - (j + 1)) -
        (-1 : ℝ) ^ j * (k.choose j : ℝ) * g (m + k - j) =
        (-1 : ℝ) ^ (j + 1) * ((k + 1).choose (j + 1) : ℝ) * g (m + (k + 1) - (j + 1)) := by
      intro j hj
      have hj' : j < k := Finset.mem_range.mp hj
      have h2 : m + (k + 1) - (j + 1) = m + k - j := by omega
      rw [h2, Nat.choose_succ_succ, Nat.cast_add, pow_succ]
      ring
    have htail : m + (k + 1) - (k + 1) = m := by omega
    have htail2 : m + k - k = m := by omega
    have hhead : m + 1 + k = m + (k + 1) := by omega
    rw [htail, htail2, hhead]
    calc
      (∑ x ∈ Finset.range k,
          (-1 : ℝ) ^ (x + 1) * (k.choose (x + 1) : ℝ) * g (m + (k + 1) - (x + 1))) + g (m + (k + 1)) -
        ((∑ x ∈ Finset.range k, (-1 : ℝ) ^ x * (k.choose x : ℝ) * g (m + k - x)) +
          (-1 : ℝ) ^ k * g m)
        = (∑ x ∈ Finset.range k,
            ((-1 : ℝ) ^ (x + 1) * (k.choose (x + 1) : ℝ) * g (m + (k + 1) - (x + 1)) -
              (-1 : ℝ) ^ x * (k.choose x : ℝ) * g (m + k - x))) +
            g (m + (k + 1)) + (-1 : ℝ) ^ (k + 1) * g m := by
          rw [Finset.sum_sub_distrib, pow_succ]
          ring
      _ = (∑ x ∈ Finset.range k,
            (-1 : ℝ) ^ (x + 1) * ((k + 1).choose (x + 1) : ℝ) * g (m + (k + 1) - (x + 1))) +
            g (m + (k + 1)) + (-1 : ℝ) ^ (k + 1) * g m := by
          rw [Finset.sum_congr rfl hsub]

private lemma newton_expansion (m : ℕ) (g : ℕ → ℝ) :
    g m = ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * fdiff k g 0 := by
  induction m generalizing g with
  | zero => simp [fdiff]
  | succ m ih =>
    have h1 := ih (fun t => g (t + 1))
    have hstep : ∀ k, fdiff k (fun t => g (t + 1)) 0 = fdiff (k + 1) g 0 + fdiff k g 0 := by
      intro k
      rw [fdiff_shift, fdiff_succ]
      ring
    simp_rw [hstep] at h1
    rw [h1]
    have hexp :
        ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * (fdiff (k + 1) g 0 + fdiff k g 0) =
        (∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * fdiff (k + 1) g 0) +
        (∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * fdiff k g 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hexp, Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul]
    rw [Finset.sum_range_succ', Finset.sum_range_succ]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul]
    have hcomb :
        (∑ x ∈ Finset.range m, (m.choose x : ℝ) * fdiff (x + 1) g 0) +
        (∑ x ∈ Finset.range m, (m.choose (x + 1) : ℝ) * fdiff (x + 1) g 0) =
        ∑ x ∈ Finset.range m, ((m + 1).choose (x + 1) : ℝ) * fdiff (x + 1) g 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Nat.choose_succ_succ, Nat.cast_add]
      ring
    linarith

private lemma fdiff_pow_eq_zero :
    ∀ d : ℕ, ∀ k : ℕ, d < k → ∀ m : ℕ, fdiff k (fun t : ℕ => (t : ℝ) ^ d) m = 0 := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro k hk m
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [fdiff_succ_eq_fdiff_one]
    have hpoly : ∀ t : ℕ, ((t + 1 : ℕ) : ℝ) ^ d - (t : ℝ) ^ d =
        ∑ i ∈ Finset.range d, (d.choose i : ℝ) * (t : ℝ) ^ i := by
      intro t
      rw [Nat.cast_add, Nat.cast_one, add_pow]
      rw [Finset.sum_range_succ]
      simp only [Nat.choose_self, Nat.cast_one, one_pow, mul_one, add_sub_cancel_right]
      refine Finset.sum_congr rfl fun i _ => by ring
    simp_rw [hpoly]
    rw [fdiff_sum]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [fdiff_const_mul]
    have hi' : i < d := Finset.mem_range.mp hi
    rw [ih i hi' k' (by omega) m, mul_zero]

private lemma fdiff_shift_pow_eq_zero (n k : ℕ) (hk : n < k) :
    fdiff k (fun t : ℕ => ((t + 1 : ℕ) : ℝ) ^ n) 0 = 0 := by
  have hpoly : ∀ t : ℕ, ((t + 1 : ℕ) : ℝ) ^ n =
      ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (t : ℝ) ^ i := by
    intro t
    rw [Nat.cast_add, Nat.cast_one, add_pow]
    refine Finset.sum_congr rfl fun i _ => by simp [mul_comm]
  simp_rw [hpoly]
  rw [fdiff_sum]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [fdiff_const_mul]
  have hi' : i < n + 1 := Finset.mem_range.mp hi
  rw [fdiff_pow_eq_zero i k (by omega) 0, mul_zero]

private lemma shift_pow_eq_newton (n m : ℕ) :
    ((m + 1 : ℕ) : ℝ) ^ n =
      ∑ k ∈ Finset.range (n + 1),
        (m.choose k : ℝ) * fdiff k (fun t : ℕ => ((t + 1 : ℕ) : ℝ) ^ n) 0 := by
  rw [newton_expansion m (fun t : ℕ => ((t + 1 : ℕ) : ℝ) ^ n)]
  have h1 :
      ∑ k ∈ Finset.range (m + 1),
        (m.choose k : ℝ) * fdiff k (fun t : ℕ => ((t + 1 : ℕ) : ℝ) ^ n) 0 =
      ∑ k ∈ Finset.range (max m n + 1),
        (m.choose k : ℝ) * fdiff k (fun t : ℕ => ((t + 1 : ℕ) : ℝ) ^ n) 0 := by
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk => ?_
    rw [Finset.mem_range] at hk
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
  have h2 :
      ∑ k ∈ Finset.range (n + 1),
        (m.choose k : ℝ) * fdiff k (fun t : ℕ => ((t + 1 : ℕ) : ℝ) ^ n) 0 =
      ∑ k ∈ Finset.range (max m n + 1),
        (m.choose k : ℝ) * fdiff k (fun t : ℕ => ((t + 1 : ℕ) : ℝ) ^ n) 0 := by
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk => ?_
    rw [Finset.mem_range] at hk
    rw [fdiff_shift_pow_eq_zero n k (by omega), mul_zero]
  rw [h1, h2]

private lemma partial_sum_choose (k : ℕ) (x : ℝ) (N : ℕ) :
    (1 - x) * (∑ m ∈ Finset.range (N + 1), (m.choose (k + 1) : ℝ) * x ^ (m + 1)) =
      x * (∑ m ∈ Finset.range N, (m.choose k : ℝ) * x ^ (m + 1)) -
        (N.choose (k + 1) : ℝ) * x ^ (N + 2) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add, ih, Finset.sum_range_succ, mul_add]
    rw [Nat.choose_succ_succ, Nat.cast_add]
    ring

private lemma choose_le_succ_pow (N r : ℕ) : N.choose r ≤ (N + 1) ^ r := by
  induction N generalizing r with
  | zero =>
    cases r with
    | zero => simp
    | succ r => simp
  | succ N ih =>
    cases r with
    | zero => simp
    | succ r =>
      rw [Nat.choose_succ_succ]
      calc
        N.choose r + N.choose (r + 1)
          ≤ (N + 1) ^ r + (N + 1) ^ (r + 1) := Nat.add_le_add (ih r) (ih (r + 1))
        _ = (N + 1) ^ r * (N + 2) := by rw [pow_succ]; ring
        _ ≤ (N + 2) ^ r * (N + 2) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) r)
        _ = (N + 2) ^ (r + 1) := (pow_succ (N + 2) r).symm

private lemma hasSum_choose_mul_exp_neg (k : ℕ) :
    HasSum (fun m : ℕ => (m.choose k : ℝ) * (Real.exp (-1)) ^ (m + 1))
      ((Real.exp 1 - 1)⁻¹ ^ (k + 1)) := by
  set x : ℝ := Real.exp (-1) with hx_def
  have hx0 : 0 < x := Real.exp_pos (-1)
  have hx1 : x < 1 := by
    rw [hx_def, Real.exp_lt_one_iff]
    norm_num
  have h1mx : 0 < 1 - x := by linarith
  have hratio : x / (1 - x) = (Real.exp 1 - 1)⁻¹ := by
    have he : 0 < Real.exp 1 := Real.exp_pos 1
    have he1 : Real.exp 1 - 1 ≠ 0 := by
      have : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr (by norm_num)
      linarith
    rw [hx_def, Real.exp_neg]
    field_simp
  rw [← hratio]
  induction k with
  | zero =>
    have hgeom : HasSum (fun m : ℕ => x * x ^ m) (x * (1 - x)⁻¹) :=
      (hasSum_geometric_of_lt_one hx0.le hx1).mul_left x
    convert hgeom using 1
    · ext m
      simp [pow_succ']
    · ring
  | succ k ih =>
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun m => by positivity)]
    have hbase : Tendsto (fun N : ℕ => ∑ m ∈ Finset.range N, (m.choose k : ℝ) * x ^ (m + 1))
        atTop (𝓝 ((x / (1 - x)) ^ (k + 1))) :=
      (hasSum_iff_tendsto_nat_of_nonneg (fun m => by positivity) _).mp ih
    have htail : Tendsto (fun N : ℕ => (N.choose (k + 1) : ℝ) * x ^ (N + 2)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ) ^ (k + 1) * Real.exp (-((N + 1 : ℕ) : ℝ)))
          atTop (𝓝 0) := by
        have hcomp := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (k + 1)).comp
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
        exact hcomp
      refine squeeze_zero (fun N => by positivity) (fun N => ?_) h0
      have hch : (N.choose (k + 1) : ℝ) ≤ ((N + 1 : ℕ) : ℝ) ^ (k + 1) := by
        exact_mod_cast choose_le_succ_pow N (k + 1)
      have hexp : x ^ (N + 2) ≤ Real.exp (-((N + 1 : ℕ) : ℝ)) := by
        rw [hx_def, ← Real.exp_nat_mul]
        apply Real.exp_le_exp.mpr
        push_cast
        linarith
      exact mul_le_mul hch hexp (by positivity) (by positivity)
    have hshift : Tendsto
        (fun N : ℕ => ∑ m ∈ Finset.range (N + 1), (m.choose (k + 1) : ℝ) * x ^ (m + 1))
        atTop (𝓝 ((x / (1 - x)) ^ (k + 2))) := by
      have hlim : Tendsto
          (fun N : ℕ => (x * (∑ m ∈ Finset.range N, (m.choose k : ℝ) * x ^ (m + 1)) -
            (N.choose (k + 1) : ℝ) * x ^ (N + 2)) / (1 - x))
          atTop (𝓝 ((x * (x / (1 - x)) ^ (k + 1) - 0) / (1 - x))) :=
        ((hbase.const_mul x).sub htail).div_const (1 - x)
      have heq_val : (x * (x / (1 - x)) ^ (k + 1) - 0) / (1 - x) = (x / (1 - x)) ^ (k + 2) := by
        rw [sub_zero, pow_succ']
        ring
      rw [heq_val] at hlim
      refine hlim.congr fun N => ?_
      have hps := partial_sum_choose k x N
      have hne : 1 - x ≠ 0 := h1mx.ne'
      field_simp [hne]
      linarith
    exact (tendsto_add_atTop_iff_nat 1).mp hshift

private lemma Q_div_eq_tsum (n : ℕ) :
    OMA.S_mse_5133875.Q n / (Real.exp 1 - 1) ^ (n + 1) =
      (∑' m : ℕ, ((m + 1 : ℕ) : ℝ) ^ n * Real.exp (-((m + 1 : ℕ) : ℝ))) - (n.factorial : ℝ) := by
  have he1 : 0 < Real.exp 1 - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by norm_num))
  have hsum : HasSum (fun m : ℕ => ((m + 1 : ℕ) : ℝ) ^ n * Real.exp (-((m + 1 : ℕ) : ℝ)))
      (∑ k ∈ Finset.range (n + 1),
        fdiff k (fun t : ℕ => ((t + 1 : ℕ) : ℝ) ^ n) 0 * (Real.exp 1 - 1)⁻¹ ^ (k + 1)) := by
    have hinner : ∀ k ∈ Finset.range (n + 1),
        HasSum (fun m : ℕ => fdiff k (fun t : ℕ => ((t + 1 : ℕ) : ℝ) ^ n) 0 *
          ((m.choose k : ℝ) * (Real.exp (-1)) ^ (m + 1)))
          (fdiff k (fun t : ℕ => ((t + 1 : ℕ) : ℝ) ^ n) 0 * (Real.exp 1 - 1)⁻¹ ^ (k + 1)) :=
      fun k _ => (hasSum_choose_mul_exp_neg k).mul_left _
    have htot := hasSum_sum hinner
    refine htot.congr_fun fun m => ?_
    have hexp_eq : (Real.exp (-1)) ^ (m + 1) = Real.exp (-((m + 1 : ℕ) : ℝ)) := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    simp_rw [hexp_eq]
    rw [shift_pow_eq_newton n m, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hsum.tsum_eq]
  unfold OMA.S_mse_5133875.Q
  rw [add_div, neg_mul, neg_div, mul_div_cancel_left₀ _ (pow_ne_zero _ he1.ne')]
  rw [Finset.sum_div]
  have hterm : ∀ k ∈ Finset.range (n + 1),
      (Real.exp 1 - 1) ^ (n - k) *
        (∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (k.choose j : ℝ) * ((k + 1 - j : ℕ) : ℝ) ^ n) /
        (Real.exp 1 - 1) ^ (n + 1) =
      fdiff k (fun t : ℕ => ((t + 1 : ℕ) : ℝ) ^ n) 0 * (Real.exp 1 - 1)⁻¹ ^ (k + 1) := by
    intro k hk
    have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [fdiff_eq_sum]
    have hsum_eq :
        (∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (k.choose j : ℝ) * ((k + 1 - j : ℕ) : ℝ) ^ n) =
        (∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (k.choose j : ℝ) * ((0 + k - j + 1 : ℕ) : ℝ) ^ n) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hidx : k + 1 - j = 0 + k - j + 1 := by omega
      rw [hidx]
    rw [hsum_eq]
    have hpow : (Real.exp 1 - 1) ^ (n + 1) = (Real.exp 1 - 1) ^ (n - k) * (Real.exp 1 - 1) ^ (k + 1) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hpow, inv_pow]
    have hne1 : (Real.exp 1 - 1) ^ (n - k) ≠ 0 := pow_ne_zero _ he1.ne'
    have hne2 : (Real.exp 1 - 1) ^ (k + 1) ≠ 0 := pow_ne_zero _ he1.ne'
    field_simp [hne1, hne2]
  rw [Finset.sum_congr rfl hterm]
  ring

/-! ### Part 2: Laplace integral `∫_0^∞ x^n exp(-z x) dx = n! / z^(n+1)` -/

private lemma integrableOn_pow_mul_cexp_Ioi (n : ℕ) {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun x : ℝ => (x : ℂ) ^ n * Complex.exp (-z * (x : ℂ))) (Ioi 0) := by
  have hcont : Continuous (fun x : ℝ => (x : ℂ) ^ n * Complex.exp (-z * (x : ℂ))) := by
    fun_prop
  have ha : -(z.re / 2) < 0 := by linarith
  have hdom : IntegrableOn
      (fun x : ℝ => ((n.factorial : ℝ) / (z.re / 2) ^ n) * Real.exp (-(z.re / 2) * x)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi ha 0).const_mul _
  refine hdom.mono' hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx0 : 0 < x := hx
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hx0.le, Complex.norm_exp]
  have hre : (-z * (x : ℂ)).re = -z.re * x := by simp
  rw [hre]
  have hfact := Real.pow_div_factorial_le_exp ((z.re / 2) * x) (by positivity) n
  have hpow : x ^ n ≤ ((n.factorial : ℝ) / (z.re / 2) ^ n) * Real.exp ((z.re / 2) * x) := by
    have h1 : ((z.re / 2) * x) ^ n ≤ (n.factorial : ℝ) * Real.exp ((z.re / 2) * x) := by
      have hfn : (0 : ℝ) < (n.factorial : ℝ) := by positivity
      exact (div_le_iff₀ hfn).mp hfact |>.trans_eq (mul_comm _ _)
    rw [mul_pow] at h1
    have hp : 0 < (z.re / 2) ^ n := by positivity
    calc
      x ^ n = ((z.re / 2) ^ n * x ^ n) / (z.re / 2) ^ n := by field_simp [hp.ne']
      _ ≤ ((n.factorial : ℝ) * Real.exp ((z.re / 2) * x)) / (z.re / 2) ^ n :=
        div_le_div_of_nonneg_right h1 hp.le
      _ = ((n.factorial : ℝ) / (z.re / 2) ^ n) * Real.exp ((z.re / 2) * x) := by ring
  calc
    x ^ n * Real.exp (-z.re * x)
      ≤ (((n.factorial : ℝ) / (z.re / 2) ^ n) * Real.exp ((z.re / 2) * x)) * Real.exp (-z.re * x) :=
        mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
    _ = ((n.factorial : ℝ) / (z.re / 2) ^ n) * Real.exp (-(z.re / 2) * x) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring

private lemma tendsto_pow_mul_cexp_atTop (n : ℕ) {z : ℂ} (hz : 0 < z.re) :
    Tendsto (fun x : ℝ => (x : ℂ) ^ n * Complex.exp (-z * (x : ℂ))) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hcomp : Tendsto (fun x : ℝ => (z.re * x) ^ n * Real.exp (-(z.re * x))) atTop (𝓝 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp (tendsto_id.const_mul_atTop hz)
  have hscaled : Tendsto
      (fun x : ℝ => (z.re ^ n)⁻¹ * ((z.re * x) ^ n * Real.exp (-(z.re * x)))) atTop (𝓝 0) := by
    simpa using hcomp.const_mul (z.re ^ n)⁻¹
  refine hscaled.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hx, Complex.norm_exp]
  have hre : (-z * (x : ℂ)).re = -(z.re * x) := by simp
  rw [hre, mul_pow]
  have hne : z.re ^ n ≠ 0 := pow_ne_zero _ hz.ne'
  field_simp [hne]

private lemma integral_pow_mul_cexp_Ioi (n : ℕ) {z : ℂ} (hz : 0 < z.re) :
    ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ n * Complex.exp (-z * (x : ℂ)) =
      (n.factorial : ℂ) / z ^ (n + 1) := by
  have hz_ne : z ≠ 0 := by
    intro h
    rw [h] at hz
    simp at hz
  induction n with
  | zero =>
    let F : ℝ → ℂ := fun x => -(1 / z) * Complex.exp (-z * (x : ℂ))
    have hderiv : ∀ x ∈ Ici (0 : ℝ),
        HasDerivAt F ((x : ℂ) ^ 0 * Complex.exp (-z * (x : ℂ))) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ => -z * (t : ℂ)) (-z * 1) x :=
        (Complex.ofRealCLM.hasDerivAt).const_mul (-z)
      have h2 : HasDerivAt (fun t : ℝ => Complex.exp (-z * (t : ℂ)))
          (Complex.exp (-z * (x : ℂ)) * (-z * 1)) x := h1.cexp
      have h3 := h2.const_mul (-(1 / z))
      have hder : -(1 / z) * (Complex.exp (-z * (x : ℂ)) * (-z * 1)) =
          (x : ℂ) ^ 0 * Complex.exp (-z * (x : ℂ)) := by
        simp only [pow_zero, one_mul]
        field_simp [hz_ne]
      exact hder ▸ h3
    have htend : Tendsto F atTop (𝓝 0) := by
      have h0 := (tendsto_pow_mul_cexp_atTop 0 hz).const_mul (-(1 / z))
      simpa [F] using h0
    have hint := integrableOn_pow_mul_cexp_Ioi 0 hz
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend]
    simp [F]
  | succ n ih =>
    let G : ℝ → ℂ := fun x => -(1 / z) * ((x : ℂ) ^ (n + 1) * Complex.exp (-z * (x : ℂ)))
    let G' : ℝ → ℂ := fun x =>
      (x : ℂ) ^ (n + 1) * Complex.exp (-z * (x : ℂ)) -
      ((n + 1 : ℂ) / z) * ((x : ℂ) ^ n * Complex.exp (-z * (x : ℂ)))
    have hderiv : ∀ x ∈ Ici (0 : ℝ), HasDerivAt G (G' x) x := by
      intro x _
      have hpow : HasDerivAt (fun t : ℝ => (t : ℂ) ^ (n + 1))
          (((n + 1 : ℕ) : ℂ) * (x : ℂ) ^ n * 1) x :=
        (Complex.ofRealCLM.hasDerivAt).pow (n + 1)
      have hexp : HasDerivAt (fun t : ℝ => Complex.exp (-z * (t : ℂ)))
          (Complex.exp (-z * (x : ℂ)) * (-z * 1)) x :=
        ((Complex.ofRealCLM.hasDerivAt).const_mul (-z)).cexp
      have hprod := (hpow.mul hexp).const_mul (-(1 / z))
      have hder : -(1 / z) * ((((n + 1 : ℕ) : ℂ) * (x : ℂ) ^ n * 1) * Complex.exp (-z * (x : ℂ)) +
          (x : ℂ) ^ (n + 1) * (Complex.exp (-z * (x : ℂ)) * (-z * 1))) = G' x := by
        simp only [G']
        push_cast
        field_simp [hz_ne]
        ring
      exact hder ▸ hprod
    have hint1 := integrableOn_pow_mul_cexp_Ioi (n + 1) hz
    have hint2 := (integrableOn_pow_mul_cexp_Ioi n hz).const_mul ((n + 1 : ℂ) / z)
    have hint : IntegrableOn G' (Ioi 0) := hint1.sub hint2
    have htend : Tendsto G atTop (𝓝 0) := by
      simpa [G] using (tendsto_pow_mul_cexp_atTop (n + 1) hz).const_mul (-(1 / z))
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
    have hG0 : G 0 = 0 := by simp [G]
    rw [hG0, sub_zero] at hftc
    have hsplit : ∫ x in Ioi (0 : ℝ), G' x =
        (∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (n + 1) * Complex.exp (-z * (x : ℂ))) -
        ((n + 1 : ℂ) / z) * (∫ x in Ioi (0 : ℝ), (x : ℂ) ^ n * Complex.exp (-z * (x : ℂ))) := by
      simp only [G']
      rw [integral_sub hint1 hint2, integral_const_mul]
    rw [hsplit] at hftc
    have heq : ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (n + 1) * Complex.exp (-z * (x : ℂ)) =
        ((n + 1 : ℂ) / z) * (∫ x in Ioi (0 : ℝ), (x : ℂ) ^ n * Complex.exp (-z * (x : ℂ))) :=
      sub_eq_zero.mp hftc
    rw [heq, ih, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
    field_simp [hz_ne]
    ring

/-! ### Part 3: Poisson summation for `x^n exp(-x) 1_{x > 0}` -/

private noncomputable def bumpExp (n : ℕ) (x : ℝ) : ℂ :=
  if 0 < x then (x : ℂ) ^ n * Complex.exp (-(x : ℂ)) else 0

private lemma continuous_bumpExp {n : ℕ} (hn : 1 ≤ n) : Continuous (bumpExp n) := by
  have heq : bumpExp n = fun x : ℝ => if 0 ≤ x then (x : ℂ) ^ n * Complex.exp (-(x : ℂ)) else 0 := by
    ext x
    unfold bumpExp
    by_cases h0 : 0 < x
    · simp [h0, h0.le]
    · by_cases h1 : 0 ≤ x
      · have hx : x = 0 := le_antisymm (not_lt.mp h0) h1
        subst hx
        simp [zero_pow (by omega : n ≠ 0)]
      · simp [h0, h1]
  rw [heq]
  refine Continuous.if_le (by fun_prop) continuous_const continuous_const continuous_id ?_
  intro x hx
  rw [← hx]
  simp [zero_pow (by omega : n ≠ 0)]

private lemma isBigO_bumpExp_rpow (n : ℕ) :
    Asymptotics.IsBigO (cocompact ℝ) (bumpExp n) (fun x : ℝ => |x| ^ (-2 : ℝ)) := by
  rw [cocompact_eq_atBot_atTop, Asymptotics.isBigO_sup]
  constructor
  · refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [eventually_le_atBot (0 : ℝ)] with x hx
    have hnot : ¬ (0 < x) := not_lt.mpr hx
    simp only [bumpExp, if_neg hnot, norm_zero, one_mul]
    exact norm_nonneg _
  · have hlim : Tendsto (fun x : ℝ => x ^ (n + 2) * Real.exp (-x)) atTop (𝓝 0) :=
      Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (n + 2)
    have hev : ∀ᶠ x : ℝ in atTop, x ^ (n + 2) * Real.exp (-x) ≤ 1 :=
      (hlim.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h => h.le
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ), hev] with x hx hle
    simp only [bumpExp, if_pos hx, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hx.le,
      Complex.norm_exp, Complex.neg_re, Complex.ofReal_re, one_mul, abs_of_pos hx,
      Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx.le _)]
    have hrpow : x ^ (-2 : ℝ) = 1 / (x ^ 2) := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx.le, Real.rpow_natCast,
        one_div]
    rw [hrpow, le_div_iff₀ (by positivity : 0 < x ^ 2)]
    calc
      x ^ n * Real.exp (-x) * x ^ 2 = x ^ (n + 2) * Real.exp (-x) := by
        rw [pow_add]
        ring
      _ ≤ 1 := hle

private lemma fourier_bumpExp (n : ℕ) (m : ℤ) :
    𝓕 (bumpExp n) (m : ℝ) =
      (n.factorial : ℂ) / (1 + 2 * (Real.pi : ℂ) * (m : ℂ) * Complex.I) ^ (n + 1) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  let z : ℂ := 1 + 2 * (Real.pi : ℂ) * (m : ℂ) * Complex.I
  have hz : 0 < z.re := by simp [z]
  have hfun : (fun v : ℝ => Complex.exp (↑(-2 * Real.pi * v * (m : ℝ)) * Complex.I) • bumpExp n v) =
      Set.indicator (Ioi 0) (fun v : ℝ => (v : ℂ) ^ n * Complex.exp (-z * (v : ℂ))) := by
    ext v
    by_cases hv : 0 < v
    · simp only [bumpExp, if_pos hv, Set.indicator_of_mem (Set.mem_Ioi.mpr hv), smul_eq_mul]
      rw [← mul_assoc, mul_comm (Complex.exp _) ((v : ℂ) ^ n), mul_assoc, ← Complex.exp_add]
      congr 2
      simp only [z]
      push_cast
      ring
    · simp [bumpExp, hv]
  rw [hfun, integral_indicator measurableSet_Ioi]
  exact integral_pow_mul_cexp_Ioi n hz

private lemma norm_one_add_two_pi_mul_I_ge (m : ℤ) :
    2 * Real.pi * |(m : ℝ)| ≤ ‖(1 : ℂ) + 2 * (Real.pi : ℂ) * (m : ℂ) * Complex.I‖ := by
  have him : ((1 : ℂ) + 2 * (Real.pi : ℂ) * (m : ℂ) * Complex.I).im = 2 * Real.pi * (m : ℝ) := by
    simp
  have hle := Complex.abs_im_le_norm ((1 : ℂ) + 2 * (Real.pi : ℂ) * (m : ℂ) * Complex.I)
  rw [him, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at hle
  exact hle

private lemma summable_fourier_bumpExp {n : ℕ} (hn : 2 ≤ n) :
    Summable fun m : ℤ => 𝓕 (bumpExp n) (m : ℝ) := by
  have hpi1 : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_d2]
  have hbase : Summable (fun m : ℤ => (n.factorial : ℝ) * |(m : ℝ)| ^ (-2 : ℝ)) :=
    (Real.summable_abs_int_rpow (by norm_num : (1 : ℝ) < 2)).mul_left _
  refine Summable.of_norm_bounded_eventually (g := fun m : ℤ => (n.factorial : ℝ) * |(m : ℝ)| ^ (-2 : ℝ))
    hbase ?_
  have hfin : ∀ᶠ m : ℤ in cofinite, m ≠ 0 := by
    rw [Filter.eventually_cofinite]
    simp
  filter_upwards [hfin] with m hm
  have hm0 : m ≠ 0 := hm
  have hm_ge1 : (1 : ℝ) ≤ |(m : ℝ)| := by
    have : (1 : ℤ) ≤ |m| := Int.one_le_abs hm0
    exact_mod_cast this
  rw [fourier_bumpExp, norm_div, norm_pow, Complex.norm_natCast]
  have hnorm : |(m : ℝ)| ≤ ‖(1 : ℂ) + 2 * (Real.pi : ℂ) * (m : ℂ) * Complex.I‖ := by
    calc
      |(m : ℝ)| = 1 * |(m : ℝ)| := (one_mul _).symm
      _ ≤ 2 * Real.pi * |(m : ℝ)| := mul_le_mul_of_nonneg_right hpi1 (abs_nonneg _)
      _ ≤ ‖(1 : ℂ) + 2 * (Real.pi : ℂ) * (m : ℂ) * Complex.I‖ := norm_one_add_two_pi_mul_I_ge m
  have hpow : |(m : ℝ)| ^ 2 ≤ ‖(1 : ℂ) + 2 * (Real.pi : ℂ) * (m : ℂ) * Complex.I‖ ^ (n + 1) := by
    calc
      |(m : ℝ)| ^ 2 ≤ |(m : ℝ)| ^ (n + 1) := pow_le_pow_right₀ hm_ge1 (by omega)
      _ ≤ ‖(1 : ℂ) + 2 * (Real.pi : ℂ) * (m : ℂ) * Complex.I‖ ^ (n + 1) :=
        pow_le_pow_left₀ (abs_nonneg _) hnorm _
  have hm2_pos : 0 < |(m : ℝ)| ^ 2 := by positivity
  have hrpow : |(m : ℝ)| ^ (-2 : ℝ) = (|(m : ℝ)| ^ 2)⁻¹ := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (abs_nonneg _), Real.rpow_natCast]
  rw [hrpow, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ hm2_pos hpow) (Nat.cast_nonneg _)

/-! ### Part 4: Identifying `P n` and bounding the tail -/

private lemma sum_range_two_mul (M : ℕ) (f : ℕ → ℝ) :
    ∑ k ∈ Finset.range (2 * M), f k = ∑ j ∈ Finset.range M, (f (2 * j) + f (2 * j + 1)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ring

private lemma P_eq_re_pow (n : ℕ) :
    OMA.S_mse_5133875.P n = ((1 + 2 * (Real.pi : ℂ) * Complex.I) ^ (n + 1)).re := by
  rw [add_comm (1 : ℂ), add_pow, Complex.re_sum]
  let f : ℕ → ℝ := fun k =>
    (((2 * (Real.pi : ℂ) * Complex.I) ^ k * 1 ^ (n + 1 - k) * ((n + 1).choose k : ℂ))).re
  have h1 : ∑ k ∈ Finset.range (n + 2), f k = ∑ k ∈ Finset.range (2 * (n + 2)), f k := by
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk => ?_
    rw [Finset.mem_range] at hk
    have hchoose : (n + 1).choose k = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp only [f, hchoose, Nat.cast_zero, mul_zero, Complex.zero_re]
  change OMA.S_mse_5133875.P n = ∑ k ∈ Finset.range (n + 2), f k
  rw [h1, sum_range_two_mul]
  unfold OMA.S_mse_5133875.P
  refine Finset.sum_congr rfl fun j _ => ?_
  have heven : f (2 * j) = (-1 : ℝ) ^ j * ((n + 1).choose (2 * j) : ℝ) * (2 * Real.pi) ^ (2 * j) := by
    simp only [f, one_pow, mul_one]
    have hpow : (2 * (Real.pi : ℂ) * Complex.I) ^ (2 * j) =
        (((-1 : ℝ) ^ j * (2 * Real.pi) ^ (2 * j) : ℝ) : ℂ) := by
      rw [mul_pow, pow_mul Complex.I 2 j, Complex.I_sq]
      push_cast
      ring
    rw [hpow, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
    ring
  have hodd : f (2 * j + 1) = 0 := by
    simp only [f, one_pow, mul_one]
    have hpow : (2 * (Real.pi : ℂ) * Complex.I) ^ (2 * j + 1) =
        (((-1 : ℝ) ^ j * (2 * Real.pi) ^ (2 * j + 1) : ℝ) : ℂ) * Complex.I := by
      rw [pow_succ, mul_pow, pow_mul Complex.I 2 j, Complex.I_sq]
      push_cast
      ring
    have hprod : (((-1 : ℝ) ^ j * (2 * Real.pi) ^ (2 * j + 1) : ℝ) : ℂ) * Complex.I *
        ((n + 1).choose (2 * j + 1) : ℂ) =
        ((((-1 : ℝ) ^ j * (2 * Real.pi) ^ (2 * j + 1) * ((n + 1).choose (2 * j + 1) : ℝ)) : ℝ) : ℂ) *
          Complex.I := by
      push_cast
      ring
    rw [hpow, hprod, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
  rw [heven, hodd, add_zero]

private lemma tsum_int_split {a : ℤ → ℂ} (ha : Summable a) :
    ∑' m : ℤ, a m = a 0 + (a 1 + a (-1)) + ∑' k : ℕ, (a (k + 2 : ℤ) + a (-(k + 2 : ℤ))) := by
  have hpos : Summable (fun k : ℕ => a (k + 1 : ℤ)) :=
    ha.comp_injective (fun _ _ h => by omega)
  have hneg : Summable (fun k : ℕ => a (-(k + 1 : ℤ))) :=
    ha.comp_injective (fun _ _ h => by omega)
  have h1 : ∑' m : ℤ, a m = a 0 + ∑' k : ℕ, a (k + 1 : ℤ) + ∑' k : ℕ, a (-(k + 1 : ℤ)) := by
    rw [tsum_int_eq_zero_add_tsum_pnat ha]
    have hp1 : ∑' k : ℕ+, a k = ∑' k : ℕ, a (k + 1 : ℤ) := by
      refine Equiv.tsum_eq (Equiv.pnatEquivNat.symm) (fun k => a (k : ℤ)) |>.symm.trans ?_
      rfl
    have hp2 : ∑' k : ℕ+, a (-k) = ∑' k : ℕ, a (-(k + 1 : ℤ)) := by
      refine Equiv.tsum_eq (Equiv.pnatEquivNat.symm) (fun k => a (-(k : ℤ))) |>.symm.trans ?_
      rfl
    rw [hp1, hp2]
  rw [h1, hpos.tsum_eq_zero_add, hneg.tsum_eq_zero_add]
  have hpos2 : Summable (fun k : ℕ => a (k + 2 : ℤ)) :=
    ha.comp_injective (fun _ _ h => by omega)
  have hneg2 : Summable (fun k : ℕ => a (-(k + 2 : ℤ))) :=
    ha.comp_injective (fun _ _ h => by omega)
  have hcomb : (∑' k : ℕ, a (k + 2 : ℤ)) + (∑' k : ℕ, a (-(k + 2 : ℤ))) =
      ∑' k : ℕ, (a (k + 2 : ℤ) + a (-(k + 2 : ℤ))) := (hpos2.tsum_add hneg2).symm
  have hidx1 : (fun k : ℕ => a ((k + 1 : ℕ) + 1 : ℤ)) = (fun k : ℕ => a (k + 2 : ℤ)) := by
    ext k; congr 1
  have hidx2 : (fun k : ℕ => a (-(((k + 1 : ℕ) : ℤ) + 1))) = (fun k : ℕ => a (-(k + 2 : ℤ))) := by
    ext k; congr 1
  simp only [Nat.cast_zero, zero_add]
  rw [hidx1, hidx2]
  linear_combination hcomb

private lemma two_pow_le_two_mul_four_pow {k : ℕ} (hk : 3 ≤ k) :
    (2 : ℝ) ^ k ≤ 2 * (4 : ℝ) ^ (k - 2) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hsub : 3 + r - 2 = r + 1 := by omega
  rw [hsub]
  clear hk hsub
  induction r with
  | zero => norm_num
  | succ r ih =>
    rw [show 3 + (r + 1) = (3 + r) + 1 by omega, pow_succ, pow_succ]
    have h4 : (0 : ℝ) ≤ (4 : ℝ) ^ (r + 1) := by positivity
    nlinarith

private lemma three_mul_two_pow_le_three_pow {k : ℕ} (hk : 3 ≤ k) :
    3 * (2 : ℝ) ^ k ≤ (3 : ℝ) ^ k := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction r with
  | zero => norm_num
  | succ r ih =>
    rw [show 3 + (r + 1) = (3 + r) + 1 by omega, pow_succ, pow_succ]
    have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ (3 + r) := by positivity
    nlinarith

private lemma tsum_inv_pow_tail_le {k : ℕ} (hk : 3 ≤ k) :
    (∑' j : ℕ, (1 : ℝ) / ((j + 2 : ℕ) : ℝ) ^ k) ≤ 2 / (2 : ℝ) ^ k := by
  have h4pow : (2 : ℝ) ^ k ≤ 2 * (4 : ℝ) ^ (k - 2) := two_pow_le_two_mul_four_pow hk
  have h3pow : 3 * (2 : ℝ) ^ k ≤ (3 : ℝ) ^ k := three_mul_two_pow_le_three_pow hk
  have hs : Summable (fun j : ℕ => (1 : ℝ) / ((j + 2 : ℕ) : ℝ) ^ k) := by
    have hnat : Summable (fun m : ℕ => (1 : ℝ) / (m : ℝ) ^ k) := by
      simpa using (Real.summable_one_div_nat_pow (p := k)).mpr (by omega : 1 < k)
    exact hnat.comp_injective (fun _ _ h => by omega)
  rw [hs.tsum_eq_zero_add]
  have hs1 : Summable (fun j : ℕ => (1 : ℝ) / (((j + 1) + 2 : ℕ) : ℝ) ^ k) :=
    hs.comp_injective (fun _ _ h => by omega)
  rw [hs1.tsum_eq_zero_add]
  have htel : HasSum (fun j : ℕ => (1 : ℝ) / ((j + 3 : ℕ) : ℝ) - 1 / ((j + 4 : ℕ) : ℝ)) (1 / 3) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg]
    · have hsum_tel : ∀ N : ℕ,
          ∑ j ∈ Finset.range N, ((1 : ℝ) / ((j + 3 : ℕ) : ℝ) - 1 / ((j + 4 : ℕ) : ℝ)) =
            1 / 3 - 1 / ((N + 3 : ℕ) : ℝ) := by
        intro N
        induction N with
        | zero => norm_num
        | succ N ih =>
          rw [Finset.sum_range_succ, ih]
          push_cast
          ring
      simp_rw [hsum_tel]
      have h0 : Tendsto (fun N : ℕ => (1 : ℝ) / ((N + 3 : ℕ) : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 3))
      simpa using tendsto_const_nhds.sub h0
    · intro j
      apply sub_nonneg.mpr
      gcongr
      norm_cast
  have htail_le :
      (∑' j : ℕ, (1 : ℝ) / ((((j + 1) + 1) + 2 : ℕ) : ℝ) ^ k) ≤ (2 / (2 : ℝ) ^ k) * (1 / 3) := by
    have hdom : HasSum
        (fun j : ℕ => (2 / (2 : ℝ) ^ k) * ((1 : ℝ) / ((j + 3 : ℕ) : ℝ) - 1 / ((j + 4 : ℕ) : ℝ)))
        ((2 / (2 : ℝ) ^ k) * (1 / 3)) :=
      htel.mul_left _
    rw [← hdom.tsum_eq]
    have hs2 : Summable (fun j : ℕ => (1 : ℝ) / ((((j + 1) + 1) + 2 : ℕ) : ℝ) ^ k) :=
      hs1.comp_injective (fun _ _ h => by omega)
    refine Summable.tsum_le_tsum (fun j => ?_) hs2 hdom.summable
    have hdiff : (1 : ℝ) / ((j + 3 : ℕ) : ℝ) - 1 / ((j + 4 : ℕ) : ℝ) =
        1 / (((j + 3 : ℕ) : ℝ) * ((j + 4 : ℕ) : ℝ)) := by
      have h1 : ((j + 3 : ℕ) : ℝ) ≠ 0 := by positivity
      have h2 : ((j + 4 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [h1, h2]
      push_cast
      ring
    rw [hdiff]
    have hidx : ((((j + 1) + 1) + 2 : ℕ) : ℝ) = ((j + 4 : ℕ) : ℝ) := by push_cast; ring
    rw [hidx]
    have hpow_ge : (4 : ℝ) ^ (k - 2) * (((j + 3 : ℕ) : ℝ) * ((j + 4 : ℕ) : ℝ)) ≤
        ((j + 4 : ℕ) : ℝ) ^ k := by
      have hsplit : ((j + 4 : ℕ) : ℝ) ^ k = ((j + 4 : ℕ) : ℝ) ^ (k - 2) * ((j + 4 : ℕ) : ℝ) ^ 2 := by
        rw [← pow_add]
        congr 1
        omega
      rw [hsplit, sq]
      refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
      · exact pow_le_pow_left₀ (by positivity) (by norm_cast; omega) _
      · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        norm_cast
        omega
    have hkey : (2 : ℝ) ^ k * (((j + 3 : ℕ) : ℝ) * ((j + 4 : ℕ) : ℝ)) ≤
        2 * ((j + 4 : ℕ) : ℝ) ^ k := by
      calc
        (2 : ℝ) ^ k * (((j + 3 : ℕ) : ℝ) * ((j + 4 : ℕ) : ℝ))
          ≤ (2 * (4 : ℝ) ^ (k - 2)) * (((j + 3 : ℕ) : ℝ) * ((j + 4 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right h4pow (by positivity)
        _ = 2 * ((4 : ℝ) ^ (k - 2) * (((j + 3 : ℕ) : ℝ) * ((j + 4 : ℕ) : ℝ))) := by ring
        _ ≤ 2 * ((j + 4 : ℕ) : ℝ) ^ k := mul_le_mul_of_nonneg_left hpow_ge (by positivity)
    have hp1 : 0 < ((j + 4 : ℕ) : ℝ) ^ k := by positivity
    have hp2 : 0 < (2 : ℝ) ^ k * (((j + 3 : ℕ) : ℝ) * ((j + 4 : ℕ) : ℝ)) := by positivity
    rw [div_mul_div_comm, mul_one, div_le_div_iff₀ hp1 hp2]
    linarith
  have h3inv : (1 : ℝ) / (3 : ℝ) ^ k ≤ 1 / (3 * (2 : ℝ) ^ k) :=
    one_div_le_one_div_of_le (by positivity) h3pow
  simp only [Nat.cast_add, zero_add, Nat.cast_ofNat, Nat.cast_one] at htail_le ⊢
  have h3eq : (1 : ℝ) + 2 = 3 := by ring
  rw [h3eq]
  have h13 : (1 : ℝ) / (3 * (2 : ℝ) ^ k) = (1 / 3) * (1 / (2 : ℝ) ^ k) := by ring
  have h2div : (2 : ℝ) / (2 : ℝ) ^ k = 2 * (1 / (2 : ℝ) ^ k) := by ring
  linarith

end OMA_mse_5133875_R1_H1

theorem OMA.solution : OMA.R_mse_5133875_R1.H1 := by
  intro n hn
  dsimp only
  set m : ℕ := n + 1 with hm_def
  set s : ℝ := 1 + 4 * Real.pi ^ 2 with hs_def
  set L : ℝ := 2 * (n.factorial : ℝ) * (Real.exp 1 - 1) ^ m / s ^ m with hL_def
  have he : 0 < Real.exp 1 - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by norm_num))
  have hs_pos : 0 < s := by positivity
  have hfact_pos : 0 < (n.factorial : ℝ) := by positivity
  have hL_pos : 0 < L := by positivity
  have hpoiss := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable
    (OMA_mse_5133875_R1_H1.continuous_bumpExp (by omega : 1 ≤ n))
    (by norm_num : (1 : ℝ) < 2)
    (OMA_mse_5133875_R1_H1.isBigO_bumpExp_rpow n)
    (OMA_mse_5133875_R1_H1.summable_fourier_bumpExp hn) 0
  simp only [zero_add, QuotientAddGroup.mk_zero, fourier_eval_zero, mul_one] at hpoiss
  -- Simplify LHS of Poisson summation to the real series cast to ℂ
  have hlhs : ∑' k : ℤ, OMA_mse_5133875_R1_H1.bumpExp n (k : ℝ) =
      ((∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ n * Real.exp (-((k + 1 : ℕ) : ℝ)) : ℝ) : ℂ) := by
    have hsum_bump : Summable (fun k : ℤ => OMA_mse_5133875_R1_H1.bumpExp n (k : ℝ)) := by
      have hbig := (OMA_mse_5133875_R1_H1.isBigO_bumpExp_rpow n).comp_tendsto
        Int.tendsto_coe_cofinite
      exact summable_of_isBigO (Real.summable_abs_int_rpow (by norm_num : (1 : ℝ) < 2)) hbig
    rw [tsum_int_eq_zero_add_tsum_pnat hsum_bump]
    have h0 : OMA_mse_5133875_R1_H1.bumpExp n (0 : ℤ) = 0 := by
      simp [OMA_mse_5133875_R1_H1.bumpExp]
    have hneg : ∀ k : ℕ+, OMA_mse_5133875_R1_H1.bumpExp n ((-k : ℤ) : ℝ) = 0 := by
      intro k
      simp [OMA_mse_5133875_R1_H1.bumpExp]
    simp_rw [h0, hneg, tsum_zero, zero_add, add_zero]
    have hp : ∑' k : ℕ+, OMA_mse_5133875_R1_H1.bumpExp n ((k : ℤ) : ℝ) =
        ∑' k : ℕ, (((((k + 1 : ℕ) : ℝ) ^ n * Real.exp (-((k + 1 : ℕ) : ℝ)) : ℝ)) : ℂ) := by
      refine (Equiv.tsum_eq Equiv.pnatEquivNat.symm
        (fun k : ℕ+ => OMA_mse_5133875_R1_H1.bumpExp n ((k : ℤ) : ℝ))).symm.trans ?_
      congr 1
      ext k
      have hval : ((Equiv.pnatEquivNat.symm k : ℕ+) : ℤ) = ((k + 1 : ℕ) : ℤ) := by
        simp [Equiv.pnatEquivNat]
      have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      rw [hval, Int.cast_natCast, OMA_mse_5133875_R1_H1.bumpExp, if_pos hpos]
      push_cast
      rfl
    rw [hp, Complex.ofReal_tsum]
  -- Rewrite RHS using fourier_bumpExp and split out m = 0, 1, -1
  let a : ℤ → ℂ := fun k =>
    (n.factorial : ℂ) / (1 + 2 * (Real.pi : ℂ) * (k : ℂ) * Complex.I) ^ m
  have ha_eq : (fun k : ℤ => 𝓕 (OMA_mse_5133875_R1_H1.bumpExp n) (k : ℝ)) = a := by
    ext k
    exact OMA_mse_5133875_R1_H1.fourier_bumpExp n k
  have ha_sum : Summable a := ha_eq ▸ OMA_mse_5133875_R1_H1.summable_fourier_bumpExp hn
  rw [hlhs, ha_eq, OMA_mse_5133875_R1_H1.tsum_int_split ha_sum] at hpoiss
  -- Evaluate a 0 and a 1 + a (-1)
  have ha0 : a 0 = ((n.factorial : ℝ) : ℂ) := by
    simp [a]
  have ha1 : a 1 + a (-1) = ((2 * (n.factorial : ℝ) * OMA.S_mse_5133875.P n / s ^ m : ℝ) : ℂ) := by
    let w : ℂ := 1 + 2 * (Real.pi : ℂ) * Complex.I
    have hw_conj : starRingEnd ℂ w = 1 - 2 * (Real.pi : ℂ) * Complex.I := by
      simp [w, map_ofNat]
      ring
    have hw_mul : w * starRingEnd ℂ w = (s : ℂ) := by
      rw [hw_conj]
      simp only [w, s]
      push_cast
      ring_nf
      rw [Complex.I_sq]
      ring
    have hw_ne : w ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      simp [w] at this
    have hwc_ne : starRingEnd ℂ w ≠ 0 := (map_ne_zero _).mpr hw_ne
    have h1 : a 1 = (n.factorial : ℂ) * (starRingEnd ℂ w) ^ m / (s : ℂ) ^ m := by
      have ha1_def : a 1 = (n.factorial : ℂ) / w ^ m := by simp [a, w]
      rw [ha1_def]
      have : (s : ℂ) ^ m = w ^ m * (starRingEnd ℂ w) ^ m := by rw [← mul_pow, hw_mul]
      rw [this]
      field_simp [pow_ne_zero m hw_ne, pow_ne_zero m hwc_ne]
    have h2 : a (-1) = (n.factorial : ℂ) * w ^ m / (s : ℂ) ^ m := by
      have ha_neg : (1 : ℂ) + 2 * (Real.pi : ℂ) * ((-1 : ℤ) : ℂ) * Complex.I = starRingEnd ℂ w := by
        rw [hw_conj]
        push_cast
        ring
      simp only [a, ha_neg]
      have : (s : ℂ) ^ m = w ^ m * (starRingEnd ℂ w) ^ m := by rw [← mul_pow, hw_mul]
      rw [this]
      field_simp [pow_ne_zero m hw_ne, pow_ne_zero m hwc_ne]
    rw [h1, h2, ← add_div, ← mul_add, ← map_pow, add_comm ((starRingEnd ℂ) (w ^ m)),
      Complex.add_conj, OMA_mse_5133875_R1_H1.P_eq_re_pow n]
    simp only [w, hm_def]
    push_cast
    ring
  -- Subtract a 0 + (a 1 + a (-1)) to isolate the real difference = complex tail sum
  have hQ : OMA.S_mse_5133875.Q n / (Real.exp 1 - 1) ^ m =
      (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ n * Real.exp (-((k + 1 : ℕ) : ℝ))) - (n.factorial : ℝ) :=
    OMA_mse_5133875_R1_H1.Q_div_eq_tsum n
  have hdiff_eq :
      ((OMA.S_mse_5133875.Q n / (Real.exp 1 - 1) ^ m -
        2 * (n.factorial : ℝ) * OMA.S_mse_5133875.P n / s ^ m : ℝ) : ℂ) =
      ∑' k : ℕ, (a (k + 2 : ℤ) + a (-(k + 2 : ℤ))) := by
    rw [hQ]
    rw [ha0, ha1] at hpoiss
    rw [Complex.ofReal_sub, Complex.ofReal_sub]
    linear_combination hpoiss
  -- Take norms on both sides
  have hnorm_eq :
      |OMA.S_mse_5133875.Q n / (Real.exp 1 - 1) ^ m -
        2 * (n.factorial : ℝ) * OMA.S_mse_5133875.P n / s ^ m| =
      ‖∑' k : ℕ, (a (k + 2 : ℤ) + a (-(k + 2 : ℤ)))‖ := by
    rw [← hdiff_eq, Complex.norm_real, Real.norm_eq_abs]
  -- Bound the tail norm termwise
  have hterm_bound : ∀ k : ℕ,
      ‖a (k + 2 : ℤ) + a (-(k + 2 : ℤ))‖ ≤
        (2 * (n.factorial : ℝ) / (2 * Real.pi) ^ m) * (1 / ((k + 2 : ℕ) : ℝ) ^ m) := by
    intro k
    have hnorm1 : ‖a (k + 2 : ℤ)‖ ≤ (n.factorial : ℝ) / (2 * Real.pi * ((k + 2 : ℕ) : ℝ)) ^ m := by
      simp only [a, norm_div, norm_pow, Complex.norm_natCast]
      have hge := OMA_mse_5133875_R1_H1.norm_one_add_two_pi_mul_I_ge (k + 2 : ℤ)
      have habs : |((k + 2 : ℤ) : ℝ)| = ((k + 2 : ℕ) : ℝ) := by
        rw [abs_of_nonneg (by positivity)]
        push_cast
        ring
      rw [habs] at hge
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
        (pow_le_pow_left₀ (by positivity) hge m)
    have hnorm2 : ‖a (-(k + 2 : ℤ))‖ ≤ (n.factorial : ℝ) / (2 * Real.pi * ((k + 2 : ℕ) : ℝ)) ^ m := by
      simp only [a, norm_div, norm_pow, Complex.norm_natCast]
      have hge := OMA_mse_5133875_R1_H1.norm_one_add_two_pi_mul_I_ge (-(k + 2 : ℤ))
      have habs : |((-(k + 2 : ℤ) : ℤ) : ℝ)| = ((k + 2 : ℕ) : ℝ) := by
        rw [Int.cast_neg, abs_neg, abs_of_nonneg (by positivity)]
        push_cast
        ring
      rw [habs] at hge
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
        (pow_le_pow_left₀ (by positivity) hge m)
    calc
      ‖a (k + 2 : ℤ) + a (-(k + 2 : ℤ))‖
        ≤ ‖a (k + 2 : ℤ)‖ + ‖a (-(k + 2 : ℤ))‖ := norm_add_le _ _
      _ ≤ (n.factorial : ℝ) / (2 * Real.pi * ((k + 2 : ℕ) : ℝ)) ^ m +
          (n.factorial : ℝ) / (2 * Real.pi * ((k + 2 : ℕ) : ℝ)) ^ m := add_le_add hnorm1 hnorm2
      _ = (2 * (n.factorial : ℝ) / (2 * Real.pi) ^ m) * (1 / ((k + 2 : ℕ) : ℝ) ^ m) := by
          rw [mul_pow]
          ring
  have hsum_tail_rhs : Summable (fun k : ℕ => (1 : ℝ) / ((k + 2 : ℕ) : ℝ) ^ m) := by
    have hnat : Summable (fun j : ℕ => (1 : ℝ) / (j : ℝ) ^ m) := by
      simpa using (Real.summable_one_div_nat_pow (p := m)).mpr (by omega : 1 < m)
    exact hnat.comp_injective (fun _ _ h => by omega)
  have hsum_norm : Summable (fun k : ℕ => ‖a (k + 2 : ℤ) + a (-(k + 2 : ℤ))‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_bound
      (hsum_tail_rhs.mul_left _)
  have hbound1 :
      |OMA.S_mse_5133875.Q n / (Real.exp 1 - 1) ^ m -
        2 * (n.factorial : ℝ) * OMA.S_mse_5133875.P n / s ^ m| ≤
      (2 * (n.factorial : ℝ) / (2 * Real.pi) ^ m) * (2 / (2 : ℝ) ^ m) := by
    rw [hnorm_eq]
    calc
      ‖∑' k : ℕ, (a (k + 2 : ℤ) + a (-(k + 2 : ℤ)))‖
        ≤ ∑' k : ℕ, ‖a (k + 2 : ℤ) + a (-(k + 2 : ℤ))‖ := norm_tsum_le_tsum_norm hsum_norm
      _ ≤ ∑' k : ℕ, (2 * (n.factorial : ℝ) / (2 * Real.pi) ^ m) * (1 / ((k + 2 : ℕ) : ℝ) ^ m) :=
          Summable.tsum_le_tsum hterm_bound hsum_norm (hsum_tail_rhs.mul_left _)
      _ = (2 * (n.factorial : ℝ) / (2 * Real.pi) ^ m) * ∑' k : ℕ, (1 / ((k + 2 : ℕ) : ℝ) ^ m) :=
          tsum_mul_left
      _ ≤ (2 * (n.factorial : ℝ) / (2 * Real.pi) ^ m) * (2 / (2 : ℝ) ^ m) :=
          mul_le_mul_of_nonneg_left (OMA_mse_5133875_R1_H1.tsum_inv_pow_tail_le (by omega))
            (by positivity)
  -- Divide through by 2 * n! / s^m to obtain the bound on |Q n / L - P n|
  set c : ℝ := 2 * (n.factorial : ℝ) / s ^ m
  have hc_pos : 0 < c := by positivity
  have hdiv_lhs :
      |OMA.S_mse_5133875.Q n / L - OMA.S_mse_5133875.P n| =
      |OMA.S_mse_5133875.Q n / (Real.exp 1 - 1) ^ m -
        2 * (n.factorial : ℝ) * OMA.S_mse_5133875.P n / s ^ m| / c := by
    rw [← abs_of_pos hc_pos, ← abs_div]
    congr 1
    simp only [c, L]
    have hne1 : (Real.exp 1 - 1) ^ m ≠ 0 := pow_ne_zero _ he.ne'
    have hne2 : s ^ m ≠ 0 := pow_ne_zero _ hs_pos.ne'
    have hne3 : (n.factorial : ℝ) ≠ 0 := hfact_pos.ne'
    field_simp [hne1, hne2, hne3]
  rw [hdiv_lhs]
  have hpi_bound : s / (4 * Real.pi) ≤ 7 / 2 := by
    have hgt : 3.14 < Real.pi := Real.pi_gt_d2
    have hlt : Real.pi < 3.15 := Real.pi_lt_d2
    rw [div_le_iff₀ (by positivity : 0 < 4 * Real.pi)]
    simp only [s]
    nlinarith
  calc
    |OMA.S_mse_5133875.Q n / (Real.exp 1 - 1) ^ m -
      2 * (n.factorial : ℝ) * OMA.S_mse_5133875.P n / s ^ m| / c
      ≤ ((2 * (n.factorial : ℝ) / (2 * Real.pi) ^ m) * (2 / (2 : ℝ) ^ m)) / c :=
        div_le_div_of_nonneg_right hbound1 hc_pos.le
    _ = 2 * (s / (4 * Real.pi)) ^ m := by
        simp only [c]
        rw [div_pow, show (4 * Real.pi) ^ m = (2 * Real.pi) ^ m * (2 : ℝ) ^ m by
          rw [← mul_pow]; congr 1; ring]
        have hne1 : (2 * Real.pi) ^ m ≠ 0 := by positivity
        have hne2 : (2 : ℝ) ^ m ≠ 0 := by positivity
        have hne3 : s ^ m ≠ 0 := pow_ne_zero _ hs_pos.ne'
        have hne4 : (n.factorial : ℝ) ≠ 0 := hfact_pos.ne'
        field_simp [hne1, hne2, hne3, hne4]
    _ ≤ 2 * (7 / 2 : ℝ) ^ m := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact pow_le_pow_left₀ (by positivity) hpi_bound m
