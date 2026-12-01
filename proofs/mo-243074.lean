import OMAStatements.S_mo_243074
import Mathlib

/-!
Proof of mo-243074. From a sequence e with e n * x -> x build u n = r n • e n with
r n = (1/2)^n / (1 + ‖e n‖), the positive element h = ∑' n, u n * star (u n), and
a k = cfcₙ (f k) h with the cutoff f k (0 up to (1/2)^(k+1), 1 from (1/2)^k on).
Key estimate, without a unit: with Phi a q = q - q a - a q + a q a (that is (1-a) q (1-a)),
‖u - a u‖^2 = ‖Phi a (u u^*)‖ ≤ ‖Phi a h‖ = ‖cfcₙ (t (1 - f k t)^2) h‖ ≤ (1/2)^k
whenever u u^* ≤ h and a = a k.
-/

namespace OMA.P_mo_243074

open Filter Topology

universe u

/-- The cutoff function: `0` for `t ≤ (1/2)^(k+1)`, `1` for `t ≥ (1/2)^k`, linear in between. -/
noncomputable def f (k : ℕ) (t : ℝ) : ℝ := min 1 (max 0 (2 ^ (k + 1) * t - 1))

lemma f_cont (k : ℕ) : Continuous (f k) := by
  unfold f
  fun_prop

@[simp] lemma f_zero (k : ℕ) : f k 0 = 0 := by simp [f]

lemma f_nonneg (k : ℕ) (t : ℝ) : 0 ≤ f k t := le_min zero_le_one (le_max_left _ _)

lemma f_le_one (k : ℕ) (t : ℝ) : f k t ≤ 1 := min_le_left _ _

lemma f_eq_zero {k : ℕ} {t : ℝ} (h : t ≤ (1 / 2) ^ (k + 1)) : f k t = 0 := by
  have h1 : (2 : ℝ) ^ (k + 1) * (1 / 2) ^ (k + 1) = 1 := by
    rw [← mul_pow]; norm_num
  have h2 : (2 : ℝ) ^ (k + 1) * t ≤ 1 := by
    calc (2 : ℝ) ^ (k + 1) * t ≤ 2 ^ (k + 1) * (1 / 2) ^ (k + 1) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = 1 := h1
  unfold f
  rw [max_eq_left (by linarith)]
  simp

lemma f_eq_one {k : ℕ} {t : ℝ} (h : (1 / 2) ^ k ≤ t) : f k t = 1 := by
  have h0 : (2 : ℝ) ^ k * (1 / 2) ^ k = 1 := by
    rw [← mul_pow]; norm_num
  have h1 : (2 : ℝ) ^ (k + 1) * (1 / 2) ^ k = 2 := by
    rw [pow_succ]; linear_combination 2 * h0
  have h2 : 2 ≤ (2 : ℝ) ^ (k + 1) * t := by
    calc (2 : ℝ) = 2 ^ (k + 1) * (1 / 2) ^ k := h1.symm
      _ ≤ 2 ^ (k + 1) * t := mul_le_mul_of_nonneg_left h (by positivity)
  unfold f
  rw [max_eq_right (by linarith)]
  exact min_eq_left (by linarith)

lemma f_mul (k : ℕ) (t : ℝ) : f (k + 1) t * f k t = f k t := by
  rcases le_total t ((1 / 2) ^ (k + 1)) with h | h
  · rw [f_eq_zero h, mul_zero]
  · rw [f_eq_one h, one_mul]

lemma f_mono (k : ℕ) (t : ℝ) : f k t ≤ f (k + 1) t := by
  rcases le_total t ((1 / 2) ^ (k + 1)) with h | h
  · rw [f_eq_zero h]; exact f_nonneg _ _
  · rw [f_eq_one h]; exact f_le_one _ _

lemma g_bound (k : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    ‖t - t * f k t - f k t * t + f k t * t * f k t‖ ≤ (1 / 2) ^ k := by
  have e1 : t - t * f k t - f k t * t + f k t * t * f k t = t * (1 - f k t) ^ 2 := by ring
  rw [e1, Real.norm_eq_abs]
  rcases le_total ((1 / 2 : ℝ) ^ k) t with h | h
  · rw [f_eq_one h]; simp
  · have h0 := f_nonneg k t
    have h1 := f_le_one k t
    have h2 : (1 - f k t) ^ 2 ≤ 1 := by nlinarith
    have h3 : 0 ≤ (1 - f k t) ^ 2 := sq_nonneg _
    rw [abs_of_nonneg (mul_nonneg ht h3)]
    calc t * (1 - f k t) ^ 2 ≤ t * 1 := mul_le_mul_of_nonneg_left h2 ht
      _ = t := mul_one t
      _ ≤ (1 / 2) ^ k := h

/-- `Phi a q` is `(1 - a) q (1 - a)`, written without a unit. -/
def Phi {A : Type u} [NonUnitalRing A] (a q : A) : A := q - q * a - a * q + a * q * a

lemma Phi_star_mul_self {A : Type u} [NonUnitalRing A] [StarRing A] (a s : A)
    (ha : IsSelfAdjoint a) :
    Phi a (star s * s) = star (s - s * a) * (s - s * a) := by
  simp only [Phi, star_sub, star_mul, ha.star_eq, mul_sub, sub_mul, mul_assoc]
  abel

lemma Phi_mul_star_self {A : Type u} [NonUnitalRing A] [StarRing A] (a u : A)
    (ha : IsSelfAdjoint a) :
    Phi a (u * star u) = (u - a * u) * star (u - a * u) := by
  simp only [Phi, star_sub, star_mul, ha.star_eq, mul_sub, sub_mul, mul_assoc]
  abel

lemma Phi_sub {A : Type u} [NonUnitalRing A] (a b c : A) :
    Phi a (c - b) = Phi a c - Phi a b := by
  simp only [Phi, mul_sub, sub_mul]
  abel

variable {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

lemma Phi_nonneg (a q : A) (ha : IsSelfAdjoint a) (hq : 0 ≤ q) : 0 ≤ Phi a q := by
  obtain ⟨s, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hq
  rw [Phi_star_mul_self a s ha]
  exact star_mul_self_nonneg _

lemma Phi_mono (a b c : A) (ha : IsSelfAdjoint a) (h : b ≤ c) : Phi a b ≤ Phi a c := by
  have := Phi_nonneg a (c - b) ha (sub_nonneg.mpr h)
  rw [Phi_sub] at this
  exact sub_nonneg.mp this

lemma Phi_cfc (h : A) (hh : 0 ≤ h) (k : ℕ) :
    Phi (cfcₙ (f k) h) h =
      cfcₙ (fun t : ℝ => t - t * f k t - f k t * t + f k t * t * f k t) h := by
  have c1 : Continuous (f k) := f_cont k
  have hsa : IsSelfAdjoint h := IsSelfAdjoint.of_nonneg hh
  rw [cfcₙ_add (fun t => t - t * f k t - f k t * t) (fun t => f k t * t * f k t) h,
    cfcₙ_sub (fun t => t - t * f k t) (fun t => f k t * t) h,
    cfcₙ_sub (fun t => t) (fun t => t * f k t) h,
    cfcₙ_mul (fun t => t) (f k) h,
    cfcₙ_mul (f k) (fun t => t) h,
    cfcₙ_mul (fun t => f k t * t) (f k) h,
    cfcₙ_mul (f k) (fun t => t) h,
    cfcₙ_id' ℝ h]
  rfl

lemma key (h : A) (hh : 0 ≤ h) (k : ℕ) (u : A) (hu : u * star u ≤ h) :
    ‖u - cfcₙ (f k) h * u‖ ≤ Real.sqrt ((1 / 2) ^ k) := by
  have ha0 : 0 ≤ cfcₙ (f k) h := cfcₙ_nonneg (fun t _ => f_nonneg k t)
  have ha : IsSelfAdjoint (cfcₙ (f k) h) := IsSelfAdjoint.of_nonneg ha0
  apply Real.le_sqrt_of_sq_le
  have h1 : ‖u - cfcₙ (f k) h * u‖ ^ 2 = ‖Phi (cfcₙ (f k) h) (u * star u)‖ := by
    rw [Phi_mul_star_self _ _ ha, CStarRing.norm_self_mul_star, sq]
  rw [h1]
  have h2 : ‖Phi (cfcₙ (f k) h) (u * star u)‖ ≤ ‖Phi (cfcₙ (f k) h) h‖ :=
    CStarAlgebra.norm_le_norm_of_nonneg_of_le
      (Phi_nonneg _ _ ha (mul_star_self_nonneg u)) (Phi_mono _ _ _ ha hu)
  refine h2.trans ?_
  rw [Phi_cfc h hh k]
  exact norm_cfcₙ_le (fun t ht => g_bound k t (quasispectrum_nonneg_of_nonneg h hh t ht))

theorem exists_approx_unit (e : ℕ → A) (he : ∀ x : A, Tendsto (fun n => e n * x) atTop (𝓝 x)) :
    ∃ a : ℕ → A, (∀ x : A, Tendsto (fun n => a n * x) atTop (𝓝 x)) ∧
      (∀ x : A, Tendsto (fun n => x * a n) atTop (𝓝 x)) ∧
      (∀ n, 0 ≤ a n) ∧ (∀ n, ‖a n‖ ≤ 1) ∧ Monotone a ∧ (∀ m n, a m * a n = a n * a m) ∧
      ∀ n, a (n + 1) * a n = a n := by
  -- the weights and the weighted sequence
  set r : ℕ → ℝ := fun n => (1 / 2) ^ n / (1 + ‖e n‖) with hr
  have hrpos : ∀ n, 0 < r n := fun n => by
    have : 0 ≤ ‖e n‖ := norm_nonneg _
    simp only [hr]; positivity
  set u : ℕ → A := fun n => ((r n : ℝ) : ℂ) • e n with hu
  have hun : ∀ n, ‖u n‖ ≤ (1 / 2) ^ n := fun n => by
    have h0 : 0 ≤ ‖e n‖ := norm_nonneg _
    simp only [hu, hr, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_pos (by positivity), div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have : (0 : ℝ) ≤ (1 / 2) ^ n := by positivity
    nlinarith
  have hsum : Summable (fun n => u n * star (u n)) := by
    refine Summable.of_norm_bounded (g := fun n : ℕ => ((1 : ℝ) / 2) ^ n)
      summable_geometric_two (fun n => ?_)
    have h1 : ((1 : ℝ) / 2) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h0 : (0 : ℝ) ≤ (1 / 2) ^ n := by positivity
    calc ‖u n * star (u n)‖ ≤ ‖u n‖ * ‖star (u n)‖ := norm_mul_le _ _
      _ = ‖u n‖ * ‖u n‖ := by rw [norm_star]
      _ ≤ (1 / 2) ^ n * (1 / 2) ^ n :=
          mul_le_mul (hun n) (hun n) (norm_nonneg _) h0
      _ ≤ (1 / 2) ^ n * 1 := mul_le_mul_of_nonneg_left h1 h0
      _ = (1 / 2) ^ n := mul_one _
  set h : A := ∑' n, u n * star (u n) with hh_def
  have hh : 0 ≤ h := tsum_nonneg (fun n => mul_star_self_nonneg _)
  have hule : ∀ n, u n * star (u n) ≤ h := fun n =>
    hsum.le_tsum n (fun j _ => mul_star_self_nonneg _)
  -- the approximate unit
  refine ⟨fun k => cfcₙ (f k) h, ?_⟩
  have ha0 : ∀ k, 0 ≤ cfcₙ (f k) h := fun k => cfcₙ_nonneg (fun t _ => f_nonneg k t)
  have hasa : ∀ k, IsSelfAdjoint (cfcₙ (f k) h) := fun k => IsSelfAdjoint.of_nonneg (ha0 k)
  have han : ∀ k, ‖cfcₙ (f k) h‖ ≤ 1 := fun k =>
    norm_cfcₙ_le (fun t _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (f_nonneg k t)]; exact f_le_one k t)
  have hsq : Tendsto (fun k : ℕ => Real.sqrt ((1 / 2) ^ k)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ => ((1 : ℝ) / 2) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have h2 := (Real.continuous_sqrt.tendsto 0).comp h1
    rw [Real.sqrt_zero] at h2
    exact h2
  have hen : ∀ n k, ‖e n - cfcₙ (f k) h * e n‖ ≤ (r n)⁻¹ * Real.sqrt ((1 / 2) ^ k) := by
    intro n k
    have h1 := key h hh k (u n) (hule n)
    have h2 : u n - cfcₙ (f k) h * u n = ((r n : ℝ) : ℂ) • (e n - cfcₙ (f k) h * e n) := by
      simp only [hu, mul_smul_comm, smul_sub]
    rw [h2, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hrpos n)] at h1
    rw [inv_mul_eq_div, le_div_iff₀ (hrpos n), mul_comm]
    exact h1
  have hleft : ∀ x : A, Tendsto (fun k => cfcₙ (f k) h * x) atTop (𝓝 x) := by
    intro x
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨n, hn⟩ := Metric.tendsto_atTop.mp (he x) (ε / 4) (by positivity)
    have hn' : ‖x - e n * x‖ < ε / 4 := by
      have := hn n le_rfl
      rwa [dist_eq_norm, norm_sub_rev] at this
    have ht : Tendsto (fun k : ℕ => (r n)⁻¹ * Real.sqrt ((1 / 2) ^ k) * ‖x‖) atTop (𝓝 0) := by
      have := (hsq.const_mul (r n)⁻¹).mul_const ‖x‖
      simpa using this
    obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually_lt_const (half_pos hε))
    refine ⟨N, fun k hk => ?_⟩
    rw [dist_eq_norm, norm_sub_rev]
    have hdecomp : x - cfcₙ (f k) h * x =
        (x - e n * x) - cfcₙ (f k) h * (x - e n * x) + (e n - cfcₙ (f k) h * e n) * x := by
      simp only [mul_sub, sub_mul, mul_assoc]
      abel
    have b1 : ‖cfcₙ (f k) h * (x - e n * x)‖ ≤ ‖x - e n * x‖ := by
      calc ‖cfcₙ (f k) h * (x - e n * x)‖ ≤ ‖cfcₙ (f k) h‖ * ‖x - e n * x‖ := norm_mul_le _ _
        _ ≤ 1 * ‖x - e n * x‖ := mul_le_mul_of_nonneg_right (han k) (norm_nonneg _)
        _ = ‖x - e n * x‖ := one_mul _
    have b2 : ‖(e n - cfcₙ (f k) h * e n) * x‖ ≤ (r n)⁻¹ * Real.sqrt ((1 / 2) ^ k) * ‖x‖ := by
      calc ‖(e n - cfcₙ (f k) h * e n) * x‖ ≤ ‖e n - cfcₙ (f k) h * e n‖ * ‖x‖ := norm_mul_le _ _
        _ ≤ (r n)⁻¹ * Real.sqrt ((1 / 2) ^ k) * ‖x‖ :=
          mul_le_mul_of_nonneg_right (hen n k) (norm_nonneg _)
    have b3 := hN k hk
    calc ‖x - cfcₙ (f k) h * x‖
        = ‖(x - e n * x) - cfcₙ (f k) h * (x - e n * x) + (e n - cfcₙ (f k) h * e n) * x‖ := by
          rw [← hdecomp]
      _ ≤ ‖(x - e n * x) - cfcₙ (f k) h * (x - e n * x)‖ + ‖(e n - cfcₙ (f k) h * e n) * x‖ :=
          norm_add_le _ _
      _ ≤ ‖x - e n * x‖ + ‖cfcₙ (f k) h * (x - e n * x)‖ + ‖(e n - cfcₙ (f k) h * e n) * x‖ :=
          add_le_add_left (norm_sub_le _ _) _
      _ < ε := by linarith
  refine ⟨hleft, ?_, ha0, han, ?_, ?_, ?_⟩
  · intro x
    have h1 := (continuous_star.tendsto (star x)).comp (hleft (star x))
    rw [star_star] at h1
    refine h1.congr (fun k => ?_)
    simp only [Function.comp_apply, star_mul, star_star, (hasa k).star_eq]
  · refine monotone_nat_of_le_succ (fun k => ?_)
    have c1 : Continuous (f k) := f_cont k
    have c2 : Continuous (f (k + 1)) := f_cont (k + 1)
    exact cfcₙ_mono (fun t _ => f_mono k t)
  · intro m n
    exact (cfcₙ_commute_cfcₙ (f m) (f n) h).eq
  · intro k
    have c1 : Continuous (f k) := f_cont k
    have c2 : Continuous (f (k + 1)) := f_cont (k + 1)
    rw [← cfcₙ_mul (f (k + 1)) (f k) h]
    exact cfcₙ_congr (fun t _ => f_mul k t)

end OMA.P_mo_243074

theorem OMA.solution : type_of% @OMA.S_mo_243074.main := by
  intro A _ _ _ ⟨e, he⟩
  have he' : ∀ x : A, Filter.Tendsto (fun n => e n * x) Filter.atTop (nhds x) :=
    fun x => Filter.tendsto_map'_iff.mp (he.tendsto_mul_right x)
  obtain ⟨a, h1, h2, h3, h4, h5, h6, h7⟩ := OMA.P_mo_243074.exists_approx_unit e he'
  refine ⟨a, ?_, h3, h4, h5, h6, h7⟩
  exact
    { tendsto_mul_left := fun m => Filter.tendsto_map'_iff.mpr (h2 m)
      tendsto_mul_right := fun m => Filter.tendsto_map'_iff.mpr (h1 m) }
