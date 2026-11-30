import OMAStatements.S_oeis_a294508

open Nat hiding log
open Real Finset
open ArithmeticFunction hiding log id
open scoped Chebyshev

namespace OEIS_A294508_Proof

/-! ### Section 1: Elementary `log` bounds, decay monotonicity, and Stirling telescoping -/

private lemma log_two_lo : (0.693147 : ℝ) < Real.log 2 :=
  lt_trans (by norm_num) Real.log_two_gt_d9

private lemma log_two_hi : Real.log 2 < (0.693148 : ℝ) :=
  lt_trans Real.log_two_lt_d9 (by norm_num)

private lemma sub_sq_div_two_le_log_one_add {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 2 / 2 ≤ Real.log (1 + x) := by
  let g : ℝ → ℝ := fun t => Real.log (1 + t) - (t - t ^ 2 / 2)
  have hderiv : ∀ t : ℝ, 0 ≤ t → HasDerivAt g ((1 + t)⁻¹ - (1 - t)) t := by
    intro t ht
    have h1 : (0 : ℝ) < 1 + t := by linarith
    have hd1 : HasDerivAt (fun s : ℝ => Real.log (1 + s)) ((1 + t)⁻¹ * 1) t :=
      (Real.hasDerivAt_log h1.ne').comp t ((hasDerivAt_id t).const_add 1)
    have hd2 : HasDerivAt (fun s : ℝ => s - s ^ 2 / 2) (1 - (2 * t ^ (2 - 1) / 2)) t :=
      (hasDerivAt_id t).sub ((hasDerivAt_pow 2 t).div_const 2)
    have hsub := hd1.sub hd2
    have hval : (1 + t)⁻¹ * 1 - (1 - 2 * t ^ (2 - 1) / 2) = (1 + t)⁻¹ - (1 - t) := by
      norm_num
    rwa [hval] at hsub
  have hmono : MonotoneOn g (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun t ht => (hderiv t (Set.mem_Ici.mp ht)).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      exact (hderiv t (Set.mem_Ioi.mp ht).le).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have ht0 : 0 < t := Set.mem_Ioi.mp ht
      rw [(hderiv t ht0.le).deriv]
      have h1 : (0 : ℝ) < 1 + t := by linarith
      have : (1 + t)⁻¹ - (1 - t) = t ^ 2 / (1 + t) := by field_simp; ring
      rw [this]; positivity
  have h0 : g 0 ≤ g x := hmono (Set.mem_Ici.mpr le_rfl) hx hx
  simp only [g, add_zero, Real.log_one, sub_zero, zero_pow two_ne_zero, zero_div] at h0
  linarith

private lemma log_one_add_ge_pade {x : ℝ} (hx : 0 ≤ x) :
    2 * x / (2 + x) ≤ Real.log (1 + x) := by
  let g : ℝ → ℝ := fun t => Real.log (1 + t) - 2 * t / (2 + t)
  have hderiv : ∀ t : ℝ, 0 ≤ t →
      HasDerivAt g ((1 + t)⁻¹ - (2 * (2 + t) - 2 * t * 1) / (2 + t) ^ 2) t := by
    intro t ht
    have h1 : (0 : ℝ) < 1 + t := by linarith
    have h2 : (0 : ℝ) < 2 + t := by linarith
    have hd1 : HasDerivAt (fun s : ℝ => Real.log (1 + s)) ((1 + t)⁻¹ * 1) t :=
      (Real.hasDerivAt_log h1.ne').comp t ((hasDerivAt_id t).const_add 1)
    have hd2 : HasDerivAt (fun s : ℝ => 2 * s / (2 + s))
        ((2 * 1 * (2 + t) - (2 * t) * 1) / (2 + t) ^ 2) t :=
      ((hasDerivAt_id t).const_mul 2).div ((hasDerivAt_id t).const_add 2) h2.ne'
    have hsub := hd1.sub hd2
    have hval : (1 + t)⁻¹ * 1 - (2 * 1 * (2 + t) - 2 * t * 1) / (2 + t) ^ 2 =
        (1 + t)⁻¹ - (2 * (2 + t) - 2 * t * 1) / (2 + t) ^ 2 := by ring
    rwa [hval] at hsub
  have hmono : MonotoneOn g (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun t ht => (hderiv t (Set.mem_Ici.mp ht)).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      exact (hderiv t (Set.mem_Ioi.mp ht).le).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have ht0 : 0 < t := Set.mem_Ioi.mp ht
      rw [(hderiv t ht0.le).deriv]
      have h1 : (0 : ℝ) < 1 + t := by linarith
      have h2 : (0 : ℝ) < 2 + t := by linarith
      have : (1 + t)⁻¹ - (2 * (2 + t) - 2 * t * 1) / (2 + t) ^ 2 =
          t ^ 2 / ((1 + t) * (2 + t) ^ 2) := by field_simp; ring
      rw [this]; positivity
  have h0 : g 0 ≤ g x := hmono (Set.mem_Ici.mpr le_rfl) hx hx
  simp only [g, add_zero, Real.log_one, mul_zero, zero_div, sub_zero] at h0
  linarith

private lemma log_five_bounds : (1.60934 : ℝ) < Real.log 5 ∧ Real.log 5 < (1.60945 : ℝ) := by
  have h1 : Real.log (128 / 125 : ℝ) = 7 * Real.log 2 - 3 * Real.log 5 := by
    rw [Real.log_div (by norm_num) (by norm_num),
      show (128 : ℝ) = 2 ^ 7 by norm_num, show (125 : ℝ) = 5 ^ 3 by norm_num,
      Real.log_pow, Real.log_pow]; push_cast; ring
  have hlo : (3 / 125 : ℝ) - (3 / 125 : ℝ) ^ 2 / 2 ≤ Real.log (1 + 3 / 125) :=
    sub_sq_div_two_le_log_one_add (by norm_num)
  have hhi : Real.log (128 / 125 : ℝ) ≤ 128 / 125 - 1 :=
    Real.log_le_sub_one_of_pos (by norm_num)
  rw [show (1 : ℝ) + 3 / 125 = 128 / 125 by norm_num] at hlo
  have h2l := log_two_lo; have h2h := log_two_hi
  constructor <;> linarith

private lemma log_three_bounds : (1.09858 : ℝ) < Real.log 3 ∧ Real.log 3 < (1.09864 : ℝ) := by
  have h1 : Real.log (81 / 80 : ℝ) = 4 * Real.log 3 - 4 * Real.log 2 - Real.log 5 := by
    rw [Real.log_div (by norm_num) (by norm_num),
      show (81 : ℝ) = 3 ^ 4 by norm_num, show (80 : ℝ) = 2 ^ 4 * 5 by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
    push_cast; ring
  have hlo : (1 / 80 : ℝ) - (1 / 80 : ℝ) ^ 2 / 2 ≤ Real.log (1 + 1 / 80) :=
    sub_sq_div_two_le_log_one_add (by norm_num)
  have hhi : Real.log (81 / 80 : ℝ) ≤ 81 / 80 - 1 :=
    Real.log_le_sub_one_of_pos (by norm_num)
  rw [show (1 : ℝ) + 1 / 80 = 81 / 80 by norm_num] at hlo
  have h2l := log_two_lo; have h2h := log_two_hi
  have ⟨h5l, h5h⟩ := log_five_bounds
  constructor <;> linarith

private lemma antitoneOn_log_pow_div_rpow (m : ℕ) (a : ℝ) (ha : 0 < a)
    {x0 : ℝ} (hx0 : 1 < x0) (hlog : (m : ℝ) ≤ a * Real.log x0) :
    AntitoneOn (fun x : ℝ => Real.log x ^ m / x ^ a) (Set.Ici x0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici x0)
  · intro x hx
    have hx0' : 0 < x := lt_trans zero_lt_one (lt_of_lt_of_le hx0 hx)
    exact (((Real.continuousAt_log hx0'.ne').pow m).div
      (continuousAt_rpow_const x a (Or.inl hx0'.ne')) (rpow_pos_of_pos hx0' a).ne').continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hx0' : 0 < x := lt_trans zero_lt_one (lt_trans hx0 hx)
    exact ((((Real.hasDerivAt_log hx0'.ne').pow m).div
      (hasDerivAt_rpow_const (Or.inl hx0'.ne')) (rpow_pos_of_pos hx0' a).ne')).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hx1 : 1 < x := lt_trans hx0 hx
    have hx0' : 0 < x := lt_trans zero_lt_one hx1
    have hd : HasDerivAt (fun y : ℝ => Real.log y ^ m / y ^ a)
        ((↑m * Real.log x ^ (m - 1) * x⁻¹ * x ^ a - Real.log x ^ m * (a * x ^ (a - 1))) /
          (x ^ a) ^ 2) x :=
      ((Real.hasDerivAt_log hx0'.ne').pow m).div
        (hasDerivAt_rpow_const (Or.inl hx0'.ne')) (rpow_pos_of_pos hx0' a).ne'
    rw [hd.deriv]
    have hlogx : (m : ℝ) ≤ a * Real.log x :=
      le_trans hlog (mul_le_mul_of_nonneg_left (Real.log_le_log (lt_trans zero_lt_one hx0) hx.le) ha.le)
    have hln : 0 ≤ Real.log x := Real.log_nonneg hx1.le
    have hpow : 0 < x ^ a := rpow_pos_of_pos hx0' a
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    rcases m with _ | m
    · simp only [pow_zero, Nat.cast_zero, zero_mul, zero_sub]
      have : 0 ≤ a * x ^ (a - 1) := mul_nonneg ha.le (rpow_nonneg hx0'.le _)
      linarith
    · have hxa : x ^ a = x * x ^ (a - 1) := by
        rw [← rpow_one_add' hx0'.le (by linarith : (1 : ℝ) + (a - 1) ≠ 0)]
        congr 1; ring
      simp only [Nat.add_sub_cancel]
      have hnum : (↑(m + 1) * Real.log x ^ m * x⁻¹) * x ^ a -
          Real.log x ^ (m + 1) * (a * x ^ (a - 1)) =
          Real.log x ^ m * x ^ (a - 1) * ((↑(m + 1) : ℝ) - a * Real.log x) := by
        rw [hxa, pow_succ]
        field_simp [hx0'.ne']
      rw [hnum]
      exact mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (pow_nonneg hln m) (rpow_nonneg hx0'.le _)) (by linarith)

/-- `T n = ∑_{k=1}^n log k`. -/
private noncomputable def T (n : ℕ) : ℝ := ∑ k ∈ Icc 1 n, Real.log k

private lemma T_zero : T 0 = 0 := by simp [T]

private lemma T_succ (n : ℕ) : T (n + 1) = T n + Real.log (n + 1 : ℕ) := by
  unfold T
  rw [show Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) by
    ext k; simp only [mem_Icc, mem_insert]; omega]
  rw [sum_insert (by simp), add_comm]

private lemma T_ge {n : ℕ} (hn : 1 ≤ n) : (n : ℝ) * Real.log n - n + 1 ≤ T n := by
  induction n with
  | zero => omega
  | succ k ih =>
    rcases k with _ | k
    · simp [T]
    · have hk : 1 ≤ k + 1 := by omega
      have ih' := ih hk
      rw [T_succ]
      have hpos : (0 : ℝ) < k + 1 := by positivity
      have hlog : Real.log (((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) ≤
          ((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_div (by positivity) (by positivity)] at hlog
      have hmul : ((k + 1 : ℕ) : ℝ) * (Real.log (k + 2 : ℕ) - Real.log (k + 1 : ℕ)) ≤ 1 := by
        have := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ))
        have h1 : ((k + 1 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) - 1) = 1 := by
          push_cast; field_simp; ring
        linarith
      push_cast at ih' hmul ⊢
      rw [show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring]
      linarith

private lemma T_le {n : ℕ} (hn : 1 ≤ n) :
    T n ≤ (n : ℝ) * Real.log n - n + 1 + Real.log n / 2 := by
  induction n with
  | zero => omega
  | succ k ih =>
    rcases k with _ | k
    · simp [T]
    · have hk : 1 ≤ k + 1 := by omega
      have ih' := ih hk
      rw [T_succ]
      have hpos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
      have hpade := log_one_add_ge_pade (x := 1 / (k + 1 : ℝ)) (by positivity)
      have h1 : (1 : ℝ) + 1 / (k + 1 : ℝ) = (k + 2 : ℝ) / (k + 1 : ℝ) := by field_simp; ring
      have h2 : 2 * (1 / (k + 1 : ℝ)) / (2 + 1 / (k + 1 : ℝ)) = 1 / ((k + 1 : ℝ) + 1 / 2) := by
        field_simp
      rw [h1, h2, Real.log_div (by positivity) (by positivity)] at hpade
      have hmul : 1 ≤ ((k + 1 : ℝ) + 1 / 2) * (Real.log (k + 2 : ℝ) - Real.log (k + 1 : ℝ)) := by
        have := mul_le_mul_of_nonneg_left hpade (by positivity : (0 : ℝ) ≤ (k + 1 : ℝ) + 1 / 2)
        have h3 : ((k + 1 : ℝ) + 1 / 2) * (1 / ((k + 1 : ℝ) + 1 / 2)) = 1 := by field_simp
        linarith
      push_cast at ih' ⊢
      rw [show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring]
      linarith

private lemma stirling_hi_mono {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    a * Real.log a - a + 1 + Real.log a / 2 ≤ b * Real.log b - b + 1 + Real.log b / 2 := by
  let g : ℝ → ℝ := fun t => t * Real.log t - t + 1 + Real.log t / 2
  have hmono : MonotoneOn g (Set.Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
    · intro t ht
      have ht0 : (0 : ℝ) < t := lt_of_lt_of_le zero_lt_one ht
      exact ((((continuousAt_id.mul (Real.continuousAt_log ht0.ne')).sub continuousAt_id).add
        continuousAt_const).add ((Real.continuousAt_log ht0.ne').div_const 2)).continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have ht0 : (0 : ℝ) < t := lt_trans zero_lt_one ht
      exact ((((hasDerivAt_id t).mul (Real.hasDerivAt_log ht0.ne')).sub (hasDerivAt_id t)).add
        (hasDerivAt_const t 1) |>.add ((Real.hasDerivAt_log ht0.ne').div_const 2)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have ht1 : 1 < t := ht
      have ht0 : (0 : ℝ) < t := lt_trans zero_lt_one ht1
      have hd : HasDerivAt g (Real.log t + (2 * t)⁻¹) t := by
        have h := ((((hasDerivAt_id t).mul (Real.hasDerivAt_log ht0.ne')).sub (hasDerivAt_id t)).add
          (hasDerivAt_const t 1)).add ((Real.hasDerivAt_log ht0.ne').div_const 2)
        simp only [id_eq] at h
        have hval : 1 * Real.log t + t * t⁻¹ - 1 + 0 + t⁻¹ / 2 = Real.log t + (2 * t)⁻¹ := by
          field_simp [ht0.ne']; ring
        rwa [hval] at h
      rw [hd.deriv]
      have := Real.log_nonneg ht1.le
      positivity
  exact hmono ha (le_trans ha hab) hab

private lemma stirling_lo_shift {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (hba : b - a ≤ 1) :
    b * Real.log b - b + 1 - Real.log b ≤ a * Real.log a - a + 1 := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · have := Real.log_nonneg ha; linarith
  let f : ℝ → ℝ := fun t => t * Real.log t - t + 1
  have hcont : ContinuousOn f (Set.Icc a b) := by
    intro t ht
    have ht0 : (0 : ℝ) < t := lt_of_lt_of_le zero_lt_one (le_trans ha ht.1)
    exact (((continuousAt_id.mul (Real.continuousAt_log ht0.ne')).sub continuousAt_id).add
      continuousAt_const).continuousWithinAt
  have hderiv : ∀ t ∈ Set.Ioo a b, HasDerivAt f (Real.log t) t := by
    intro t ht
    have ht0 : (0 : ℝ) < t := lt_of_lt_of_le zero_lt_one (le_trans ha ht.1.le)
    have h := (((hasDerivAt_id t).mul (Real.hasDerivAt_log ht0.ne')).sub (hasDerivAt_id t)).add
      (hasDerivAt_const t 1)
    simp only [id_eq] at h
    have hval : 1 * Real.log t + t * t⁻¹ - 1 + 0 = Real.log t := by
      field_simp [ht0.ne']; ring
    rwa [hval] at h
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f _ hlt hcont hderiv
  have hcb : Real.log c ≤ Real.log b :=
    Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_trans ha hc.1.le)) hc.2.le
  have hfb : f b - f a = Real.log c * (b - a) := by
    rw [eq_div_iff (sub_pos.mpr hlt).ne'] at hslope; linarith
  have hlb : 0 ≤ Real.log b := Real.log_nonneg (le_trans ha hab)
  have : Real.log c * (b - a) ≤ Real.log b := by
    calc Real.log c * (b - a) ≤ Real.log b * (b - a) :=
          mul_le_mul_of_nonneg_right hcb (sub_nonneg.mpr hab)
      _ ≤ Real.log b * 1 := mul_le_mul_of_nonneg_left hba hlb
      _ = Real.log b := mul_one _
  simp only [f] at hfb; linarith

/-! ### Section 2: Chebyshev 30-identity, `psi` and `theta` bounds -/

private lemma T_eq_sum_vonMangoldt (n : ℕ) :
    T n = ∑ k ∈ Icc 1 n, Λ k * ((n / k : ℕ) : ℝ) := by
  unfold T
  have h1 : ∀ m ∈ Icc 1 n, Real.log (m : ℝ) = ∑ k ∈ m.divisors, Λ k := fun m _ =>
    (vonMangoldt_sum).symm
  rw [sum_congr rfl h1]
  have h2 : ∑ m ∈ Icc 1 n, ∑ k ∈ m.divisors, Λ k =
      ∑ k ∈ Icc 1 n, ∑ m ∈ (Icc 1 n).filter (fun m => k ∣ m), Λ k := by
    trans ∑ m ∈ Icc 1 n, ∑ k ∈ (Icc 1 n).filter (fun k => k ∣ m), Λ k
    · refine sum_congr rfl fun m hm => sum_congr ?_ fun _ _ => rfl
      ext k; simp only [Nat.mem_divisors, mem_filter, mem_Icc]
      have hm1 : 1 ≤ m := (mem_Icc.mp hm).1
      have hmn : m ≤ n := (mem_Icc.mp hm).2
      constructor
      · rintro ⟨hk, -⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos hk (by omega), le_trans (Nat.le_of_dvd (by omega) hk) hmn⟩, hk⟩
      · rintro ⟨-, hk⟩; exact ⟨hk, by omega⟩
    · simp_rw [sum_filter]
      rw [sum_comm]
  rw [h2]
  refine sum_congr rfl fun k hk => ?_
  rw [sum_const, nsmul_eq_mul, mul_comm]
  congr 1
  norm_cast
  have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
  have hcard : ((Icc 1 n).filter (fun m => k ∣ m)).card = n / k := by
    have hbij : (Icc 1 n).filter (fun m => k ∣ m) = (Icc 1 (n / k)).image (fun q => k * q) := by
      ext m; simp only [mem_filter, mem_Icc, mem_image]
      constructor
      · rintro ⟨⟨hm1, hmn⟩, q, rfl⟩
        exact ⟨q, ⟨by nlinarith, (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)⟩, rfl⟩
      · rintro ⟨q, ⟨hq1, hq2⟩, rfl⟩
        exact ⟨⟨by nlinarith, by rw [mul_comm]; exact (Nat.le_div_iff_mul_le (by omega)).mp hq2⟩, ⟨q, rfl⟩⟩
    rw [hbij, Finset.card_image_of_injective _ (fun a b hab => Nat.eq_of_mul_eq_mul_left (by omega) hab)]
    simp
  exact hcard

private noncomputable def U (n : ℕ) : ℝ := T n - T (n / 2) - T (n / 3) - T (n / 5) + T (n / 30)

private lemma T_div_eq_sum (n d : ℕ) :
    T (n / d) = ∑ k ∈ Icc 1 n, Λ k * (((n / k) / d : ℕ) : ℝ) := by
  rw [T_eq_sum_vonMangoldt]
  have hcongr : ∑ k ∈ Icc 1 (n / d), Λ k * (((n / d) / k : ℕ) : ℝ) =
      ∑ k ∈ Icc 1 (n / d), Λ k * (((n / k) / d : ℕ) : ℝ) := by
    refine sum_congr rfl fun k _ => ?_
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm d k]
  rw [hcongr]
  refine sum_subset (Icc_subset_Icc_right (Nat.div_le_self n d)) fun k hk hnot => ?_
  simp only [mem_Icc] at hk hnot
  have hgt : n / d < k := by omega
  have hzero : (n / k) / d = 0 := by
    rw [Nat.div_div_eq_div_mul, mul_comm, ← Nat.div_div_eq_div_mul]
    exact Nat.div_eq_of_lt hgt
  simp [hzero]

private lemma U_eq_sum (n : ℕ) :
    U n = ∑ k ∈ Icc 1 n,
      Λ k * (((n / k : ℕ) : ℝ) - (((n / k) / 2 : ℕ) : ℝ) -
        (((n / k) / 3 : ℕ) : ℝ) - (((n / k) / 5 : ℕ) : ℝ) + (((n / k) / 30 : ℕ) : ℝ)) := by
  unfold U
  rw [T_eq_sum_vonMangoldt n, T_div_eq_sum n 2,
    T_div_eq_sum n 3, T_div_eq_sum n 5, T_div_eq_sum n 30]
  simp only [← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => by ring

private lemma U_le_psi (n : ℕ) : U n ≤ ψ n := by
  rw [U_eq_sum, Chebyshev.psi]
  rw [show Ioc 0 ⌊(n : ℝ)⌋₊ = Icc 1 n by rw [Nat.floor_natCast]; ext k; simp; omega]
  refine sum_le_sum fun k _ => ?_
  have hc : (((n / k : ℕ) : ℝ) - (((n / k) / 2 : ℕ) : ℝ) -
      (((n / k) / 3 : ℕ) : ℝ) - (((n / k) / 5 : ℕ) : ℝ) + (((n / k) / 30 : ℕ) : ℝ)) ≤ 1 := by
    have hq : ((n / k : ℕ) : ℤ) - ((n / k) / 2 : ℕ) - ((n / k) / 3 : ℕ) -
        ((n / k) / 5 : ℕ) + ((n / k) / 30 : ℕ) ≤ 1 := by omega
    have hr := (Int.cast_le (R := ℝ)).mpr hq
    push_cast at hr; exact hr
  calc Λ k * _ ≤ Λ k * 1 := mul_le_mul_of_nonneg_left hc vonMangoldt_nonneg
    _ = Λ k := mul_one _

private lemma psi_sub_psi_div6_le_U (n : ℕ) : ψ n - ψ (n / 6 : ℕ) ≤ U n := by
  rw [U_eq_sum, Chebyshev.psi, Chebyshev.psi]
  rw [show Ioc 0 ⌊(n : ℝ)⌋₊ = Icc 1 n by rw [Nat.floor_natCast]; ext k; simp; omega]
  rw [show Ioc 0 ⌊((n / 6 : ℕ) : ℝ)⌋₊ = Icc 1 (n / 6) by rw [Nat.floor_natCast]; ext k; simp; omega]
  have hsplit : ∑ k ∈ Icc 1 n, Λ k = ∑ k ∈ Icc 1 (n / 6), Λ k + ∑ k ∈ Ioc (n / 6) n, Λ k := by
    rw [← sum_union]
    · congr 1; ext k; simp only [mem_Icc, mem_Ioc, mem_union]; omega
    · rw [Finset.disjoint_left]; intro k h1 h2; simp only [mem_Icc, mem_Ioc] at h1 h2; omega
  rw [hsplit, add_sub_cancel_left]
  have hsub : Ioc (n / 6) n ⊆ Icc 1 n := by
    intro k hk; simp only [mem_Ioc, mem_Icc] at hk ⊢; omega
  calc ∑ k ∈ Ioc (n / 6) n, Λ k
      = ∑ k ∈ Ioc (n / 6) n,
          Λ k * (((n / k : ℕ) : ℝ) - (((n / k) / 2 : ℕ) : ℝ) -
            (((n / k) / 3 : ℕ) : ℝ) - (((n / k) / 5 : ℕ) : ℝ) + (((n / k) / 30 : ℕ) : ℝ)) := by
        refine sum_congr rfl fun k hk => ?_
        simp only [mem_Ioc] at hk
        have hq1 : 1 ≤ n / k := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
        have hq5 : n / k ≤ 5 := by
          have : n < 6 * k := by
            have := (Nat.div_lt_iff_lt_mul (by norm_num : 0 < 6)).mp hk.1
            omega
          exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega))
        have hq : ((n / k : ℕ) : ℤ) - ((n / k) / 2 : ℕ) - ((n / k) / 3 : ℕ) -
            ((n / k) / 5 : ℕ) + ((n / k) / 30 : ℕ) = 1 := by omega
        have hqr : (((n / k : ℕ) : ℝ) - (((n / k) / 2 : ℕ) : ℝ) -
            (((n / k) / 3 : ℕ) : ℝ) - (((n / k) / 5 : ℕ) : ℝ) + (((n / k) / 30 : ℕ) : ℝ)) = 1 := by
          have hr := congrArg (Int.cast (R := ℝ)) hq
          push_cast at hr; exact hr
        rw [hqr, mul_one]
    _ ≤ _ := by
        refine sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => ?_
        have hq : (0 : ℤ) ≤ ((n / k : ℕ) : ℤ) - ((n / k) / 2 : ℕ) - ((n / k) / 3 : ℕ) -
            ((n / k) / 5 : ℕ) + ((n / k) / 30 : ℕ) := by omega
        have hqr : (0 : ℝ) ≤ (((n / k : ℕ) : ℝ) - (((n / k) / 2 : ℕ) : ℝ) -
            (((n / k) / 3 : ℕ) : ℝ) - (((n / k) / 5 : ℕ) : ℝ) + (((n / k) / 30 : ℕ) : ℝ)) := by
          have hr := (Int.cast_le (R := ℝ)).mpr hq
          push_cast at hr; exact hr
        exact mul_nonneg vonMangoldt_nonneg hqr

private noncomputable def A_const : ℝ :=
  (14 * Real.log 2 + 9 * Real.log 3 + 5 * Real.log 5) / 30

private lemma A_const_bounds : (0.92126 : ℝ) < A_const ∧ A_const < (0.92131 : ℝ) := by
  unfold A_const
  have h2l := log_two_lo; have h2h := log_two_hi
  have ⟨h3l, h3h⟩ := log_three_bounds
  have ⟨h5l, h5h⟩ := log_five_bounds
  constructor <;> linarith

private lemma T_div_le {n d : ℕ} (hd : 1 ≤ d) (hnd : d ≤ n) :
    T (n / d) ≤ ((n : ℝ) / d) * Real.log ((n : ℝ) / d) - ((n : ℝ) / d) + 1 +
      Real.log ((n : ℝ) / d) / 2 := by
  have h1 : 1 ≤ n / d := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hle := T_le h1
  have ha : (1 : ℝ) ≤ ((n / d : ℕ) : ℝ) := by exact_mod_cast h1
  have hab : ((n / d : ℕ) : ℝ) ≤ (n : ℝ) / d := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self n d
  exact le_trans hle (stirling_hi_mono ha hab)

private lemma T_div_ge {n d : ℕ} (hd : 1 ≤ d) (hnd : d ≤ n) :
    ((n : ℝ) / d) * Real.log ((n : ℝ) / d) - ((n : ℝ) / d) + 1 - Real.log ((n : ℝ) / d) ≤
      T (n / d) := by
  have h1 : 1 ≤ n / d := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hge := T_ge h1
  have ha : (1 : ℝ) ≤ ((n / d : ℕ) : ℝ) := by exact_mod_cast h1
  have hab : ((n / d : ℕ) : ℝ) ≤ (n : ℝ) / d := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self n d
  have hba : (n : ℝ) / d - ((n / d : ℕ) : ℝ) ≤ 1 := by
    have hlt : n < (n / d + 1) * d := by
      have := Nat.div_add_mod n d
      have := Nat.mod_lt n (show 0 < d by omega)
      nlinarith
    have hlt' : (n : ℝ) < (((n / d : ℕ) : ℝ) + 1) * (d : ℝ) := by exact_mod_cast hlt
    rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
    linarith
  exact le_trans (stirling_lo_shift ha hab hba) hge

private lemma U_ge_analytic {n : ℕ} (hn : 30 ≤ n) :
    A_const * n - 2.5 * Real.log n ≤ U n := by
  unfold U
  have h1 := T_ge (show 1 ≤ n by omega)
  have h2 := T_div_le (n := n) (d := 2) (by norm_num) (by omega)
  have h3 := T_div_le (n := n) (d := 3) (by norm_num) (by omega)
  have h5 := T_div_le (n := n) (d := 5) (by norm_num) (by omega)
  have h30 := T_div_ge (n := n) (d := 30) (by norm_num) (by omega)
  push_cast at h2 h3 h5 h30
  have hn0 : (0 : ℝ) < n := by positivity
  rw [Real.log_div hn0.ne' (by norm_num : (2 : ℝ) ≠ 0)] at h2
  rw [Real.log_div hn0.ne' (by norm_num : (3 : ℝ) ≠ 0)] at h3
  rw [Real.log_div hn0.ne' (by norm_num : (5 : ℝ) ≠ 0)] at h5
  rw [Real.log_div hn0.ne' (by norm_num : (30 : ℝ) ≠ 0)] at h30
  have hl30 : Real.log 30 = Real.log 2 + Real.log 3 + Real.log 5 := by
    rw [show (30 : ℝ) = 2 * 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num)]
  rw [hl30] at h30
  have h2l := log_two_lo; have ⟨h3l, _⟩ := log_three_bounds; have ⟨h5l, _⟩ := log_five_bounds
  unfold A_const
  linarith

private lemma U_le_analytic {n : ℕ} (hn : 30 ≤ n) :
    U n ≤ A_const * n + 4 * Real.log n - 6.1 := by
  unfold U
  have h1 := T_le (show 1 ≤ n by omega)
  have h2 := T_div_ge (n := n) (d := 2) (by norm_num) (by omega)
  have h3 := T_div_ge (n := n) (d := 3) (by norm_num) (by omega)
  have h5 := T_div_ge (n := n) (d := 5) (by norm_num) (by omega)
  have h30 := T_div_le (n := n) (d := 30) (by norm_num) (by omega)
  push_cast at h2 h3 h5 h30
  have hn0 : (0 : ℝ) < n := by positivity
  rw [Real.log_div hn0.ne' (by norm_num : (2 : ℝ) ≠ 0)] at h2
  rw [Real.log_div hn0.ne' (by norm_num : (3 : ℝ) ≠ 0)] at h3
  rw [Real.log_div hn0.ne' (by norm_num : (5 : ℝ) ≠ 0)] at h5
  rw [Real.log_div hn0.ne' (by norm_num : (30 : ℝ) ≠ 0)] at h30
  have hl30 : Real.log 30 = Real.log 2 + Real.log 3 + Real.log 5 := by
    rw [show (30 : ℝ) = 2 * 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num)]
  rw [hl30] at h30
  have h2l := log_two_lo; have ⟨h3l, _⟩ := log_three_bounds; have ⟨h5l, _⟩ := log_five_bounds
  unfold A_const
  linarith

private lemma psi_ge_analytic {n : ℕ} (hn : 30 ≤ n) :
    (0.9212 : ℝ) * n - 2.5 * Real.log n ≤ ψ n := by
  have h1 := U_ge_analytic hn
  have h2 := U_le_psi n
  have ⟨hAl, _⟩ := A_const_bounds
  have hn0 : (0 : ℝ) ≤ n := by positivity
  nlinarith

private lemma psi_le_of_lcm_le {b k : ℕ} (h : Nat.lcmUpto b ≤ 2 ^ k) :
    ψ b ≤ (k : ℝ) * Real.log 2 := by
  rw [Chebyshev.psi_eq_log_lcmUpto]
  calc Real.log (Nat.lcmUpto b : ℝ)
      ≤ Real.log ((2 ^ k : ℕ) : ℝ) := Real.log_le_log (by exact_mod_cast Nat.lcmUpto_pos b) (by exact_mod_cast h)
    _ = (k : ℝ) * Real.log 2 := by rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]

private lemma lcmUpto_le_of_dvd {b M : ℕ} (hM : 0 < M) (hd : ∀ m ∈ Icc 1 b, m ∣ M) :
    Nat.lcmUpto b ≤ M :=
  Nat.le_of_dvd hM (Finset.lcm_dvd hd)

private lemma psi_le_analytic_base {n : ℕ} (hn1 : 1 ≤ n) (hn29 : n ≤ 29) :
    ψ n ≤ (1.106 : ℝ) * n + 1.2 * Real.log n ^ 2 := by
  have h2h := log_two_hi
  have h2l := log_two_lo
  have ⟨h3l, _⟩ := log_three_bounds
  have step : ∀ {a b k : ℕ}, 1 ≤ a → a ≤ n → n ≤ b → Nat.lcmUpto b ≤ 2 ^ k →
      (k : ℝ) * 0.693148 ≤ (1.106 : ℝ) * a + 1.2 * Real.log a ^ 2 →
      ψ n ≤ (1.106 : ℝ) * n + 1.2 * Real.log n ^ 2 := by
    intro a b k ha1_nat ha hb hlcm hnum
    have hpsi : ψ n ≤ ψ b := Chebyshev.psi_mono (by exact_mod_cast hb)
    have hpsi2 : ψ b ≤ (k : ℝ) * Real.log 2 := psi_le_of_lcm_le hlcm
    have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha1_nat
    have han : (a : ℝ) ≤ n := by exact_mod_cast ha
    have hlog : Real.log a ≤ Real.log n := Real.log_le_log (by positivity) han
    have hlog0 : 0 ≤ Real.log a := Real.log_nonneg ha1
    have hsq : Real.log a ^ 2 ≤ Real.log n ^ 2 := by nlinarith
    have hk0 : (0 : ℝ) ≤ k := by positivity
    nlinarith
  by_cases h1 : n ≤ 2
  · exact step (a := 1) (b := 2) (k := 1) (by omega) hn1 h1
      (le_trans (lcmUpto_le_of_dvd (M := 2) (by norm_num) (by decide)) (by norm_num)) (by simp; norm_num)
  by_cases h2 : n ≤ 6
  · exact step (a := 3) (b := 6) (k := 6) (by omega) (by omega) h2
      (le_trans (lcmUpto_le_of_dvd (M := 60) (by norm_num) (by decide)) (by norm_num)) (by push_cast; nlinarith)
  by_cases h3 : n ≤ 12
  · have hl7 : Real.log 6 ≤ Real.log 7 := Real.log_le_log (by norm_num) (by norm_num)
    have hl6 : Real.log 6 = Real.log 2 + Real.log 3 := by
      rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    exact step (a := 7) (b := 12) (k := 15) (by omega) (by omega) h3
      (le_trans (lcmUpto_le_of_dvd (M := 27720) (by norm_num) (by decide)) (by norm_num)) (by push_cast; nlinarith)
  by_cases h4 : n ≤ 22
  · have hl13 : Real.log 12 ≤ Real.log 13 := Real.log_le_log (by norm_num) (by norm_num)
    have hl12 : Real.log 12 = 2 * Real.log 2 + Real.log 3 := by
      rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num),
        Real.log_pow]; push_cast; ring
    exact step (a := 13) (b := 22) (k := 28) (by omega) (by omega) h4
      (le_trans (lcmUpto_le_of_dvd (M := 232792560) (by norm_num) (by decide)) (by norm_num)) (by push_cast; nlinarith)
  · have hl23 : Real.log 16 ≤ Real.log 23 := Real.log_le_log (by norm_num) (by norm_num)
    have hl16 : Real.log 16 = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; push_cast; ring
    exact step (a := 23) (b := 29) (k := 42) (by omega) (by omega) hn29
      (le_trans (lcmUpto_le_of_dvd (M := 2329089562800) (by norm_num) (by decide)) (by norm_num)) (by push_cast; nlinarith)

private lemma psi_le_analytic : ∀ n : ℕ, 1 ≤ n →
    ψ n ≤ (1.106 : ℝ) * n + 1.2 * Real.log n ^ 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn1
    by_cases h30 : n < 30
    · exact psi_le_analytic_base hn1 (by omega)
    replace h30 : 30 ≤ n := by omega
    have h6pos : 1 ≤ n / 6 := by omega
    have h6lt : n / 6 < n := by omega
    have hih := ih (n / 6) h6lt h6pos
    have hstep := psi_sub_psi_div6_le_U n
    have hU := U_le_analytic h30
    have ⟨_, hAh⟩ := A_const_bounds
    have hdiv_le : ((n / 6 : ℕ) : ℝ) ≤ (n : ℝ) / 6 := by
      rw [le_div_iff₀ (by norm_num)]; exact_mod_cast Nat.div_mul_le_self n 6
    have hlog_div : Real.log ((n / 6 : ℕ) : ℝ) ≤ Real.log n - Real.log 6 := by
      calc Real.log ((n / 6 : ℕ) : ℝ) ≤ Real.log ((n : ℝ) / 6) :=
            Real.log_le_log (by exact_mod_cast h6pos) hdiv_le
        _ = Real.log n - Real.log 6 := Real.log_div (by positivity) (by norm_num)
    have hlog6 : Real.log 6 = Real.log 2 + Real.log 3 := by
      rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    have h2l := log_two_lo; have h2h := log_two_hi
    have ⟨h3l, h3h⟩ := log_three_bounds
    have hlog_div_nn : 0 ≤ Real.log ((n / 6 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast h6pos)
    have hsq : Real.log ((n / 6 : ℕ) : ℝ) ^ 2 ≤ (Real.log n - Real.log 6) ^ 2 := by nlinarith
    have hn0 : (0 : ℝ) ≤ n := by positivity
    have hln0 : (0 : ℝ) ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn1)
    nlinarith

private lemma psi_le_analytic_real {x : ℝ} (hx : 1 ≤ x) :
    ψ x ≤ (1.106 : ℝ) * x + 1.2 * Real.log x ^ 2 := by
  rw [Chebyshev.psi_eq_psi_coe_floor]
  have hf1 : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
  have hfl : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
  have h1 := psi_le_analytic ⌊x⌋₊ hf1
  have hlog : Real.log (⌊x⌋₊ : ℝ) ≤ Real.log x := Real.log_le_log (by exact_mod_cast hf1) hfl
  have hlog0 : 0 ≤ Real.log (⌊x⌋₊ : ℝ) := Real.log_nonneg (by exact_mod_cast hf1)
  nlinarith

private lemma theta_le_analytic {n : ℕ} (hn : 1 ≤ n) :
    θ n ≤ (1.106 : ℝ) * n + 1.2 * Real.log n ^ 2 :=
  (Chebyshev.theta_le_psi n).trans (psi_le_analytic n hn)

private lemma theta_ge_analytic {n : ℕ} (hn : 30 ≤ n) :
    (0.9212 : ℝ) * n - 2.5 * Real.log n -
      1.106 * (Real.sqrt n + 2 * (n : ℝ) ^ ((1 : ℝ) / 3)) - 0.5 * Real.log n ^ 2 ≤ θ n := by
  have hpsi := psi_ge_analytic hn
  have hcp := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi (n : ℝ)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have h12 : (1 : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ)⁻¹) := Real.one_le_rpow hn1 (by norm_num)
  have h13 : (1 : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ)⁻¹) := Real.one_le_rpow hn1 (by norm_num)
  have h15 : (1 : ℝ) ≤ (n : ℝ) ^ ((5 : ℝ)⁻¹) := Real.one_le_rpow hn1 (by norm_num)
  have hp2 := psi_le_analytic_real h12
  have hp3 := psi_le_analytic_real h13
  have hp5 := psi_le_analytic_real h15
  rw [Real.log_rpow (by positivity)] at hp2 hp3 hp5
  have h53 : (n : ℝ) ^ ((5 : ℝ)⁻¹) ≤ (n : ℝ) ^ ((3 : ℝ)⁻¹) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  have hsqrt : (n : ℝ) ^ ((2 : ℝ)⁻¹) = Real.sqrt n := by
    rw [Real.sqrt_eq_rpow]; norm_num
  have h3eq : (n : ℝ) ^ ((3 : ℝ)⁻¹) = (n : ℝ) ^ ((1 : ℝ) / 3) := by norm_num
  rw [hsqrt] at hp2 hcp
  rw [h3eq] at hp3 h53 hcp
  have hsq : 0 ≤ Real.log (n : ℝ) ^ 2 := sq_nonneg _
  nlinarith

/-! ### Section 3: Fast kernel primality and prime counting -/

private def primes139 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79,
   83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139]

private def P11 : ℕ := 2310

private def P139 : ℕ := primes139.prod

private def fastPrime (n : ℕ) : Bool :=
  if n < 2 then false
  else if n ≤ 11 then n == 2 || n == 3 || n == 5 || n == 7 || n == 11
  else if n ≤ 139 then Nat.gcd n P11 == 1
  else Nat.gcd n P139 == 1

private lemma prime_dvd_list_prod {p : ℕ} (hp : Nat.Prime p) :
    ∀ {L : List ℕ}, p ∣ L.prod → ∃ q ∈ L, p ∣ q
  | [], h => by simp at h; exact absurd h hp.ne_one
  | a :: t, h => by
    rw [List.prod_cons] at h
    rcases hp.dvd_mul.mp h with h1 | h2
    · exact ⟨a, List.mem_cons_self .., h1⟩
    · obtain ⟨q, hq, hd⟩ := prime_dvd_list_prod hp h2
      exact ⟨q, List.mem_cons_of_mem _ hq, hd⟩

private lemma fastPrime_small : ∀ n ≤ 11,
    (if n < 2 then false else n == 2 || n == 3 || n == 5 || n == 7 || n == 11) = true ↔ Nat.Prime n := by
  decide

private lemma primes139_complete : ∀ p < 149, Nat.Prime p → p ∈ primes139 := by decide

private lemma primes139_pos_le : ∀ q ∈ primes139, 0 < q ∧ q ≤ 139 := by decide

private lemma primes11_complete : ∀ p < 13, Nat.Prime p → p ∣ P11 := by decide

private lemma P11_eq_prod : P11 = ([2, 3, 5, 7, 11] : List ℕ).prod := by decide

private lemma fastPrime_iff {n : ℕ} (hn : n < 22201) : fastPrime n = true ↔ Nat.Prime n := by
  unfold fastPrime
  by_cases h2 : n < 2
  · simp only [h2, ↓reduceIte, Bool.false_eq_true, false_iff]
    exact fun hp => by have := hp.two_le; omega
  simp only [h2, ↓reduceIte]
  by_cases h11 : n ≤ 11
  · simp only [h11, ↓reduceIte]
    have := fastPrime_small n h11
    simpa [h2] using this
  simp only [h11, ↓reduceIte]
  by_cases h139 : n ≤ 139
  · simp only [h139, ↓reduceIte, beq_iff_eq]
    constructor
    · intro hgcd
      by_contra hnp
      have hmf := Nat.minFac_prime (by omega : n ≠ 1)
      have hsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
      have hlt : n.minFac < 13 := by nlinarith
      have hd1 : n.minFac ∣ n := Nat.minFac_dvd n
      have hd2 : n.minFac ∣ P11 := primes11_complete _ hlt hmf
      have hd3 : n.minFac ∣ Nat.gcd n P11 := Nat.dvd_gcd hd1 hd2
      rw [hgcd] at hd3
      exact hmf.ne_one (Nat.dvd_one.mp hd3)
    · intro hp
      rw [← Nat.coprime_iff_gcd_eq_one]
      refine hp.coprime_iff_not_dvd.mpr fun hd => ?_
      rw [P11_eq_prod] at hd
      obtain ⟨q, hq, hdq⟩ := prime_dvd_list_prod hp hd
      have hqle : 0 < q ∧ q ≤ 11 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl <;> omega
      have := Nat.le_of_dvd hqle.1 hdq
      omega
  · simp only [h139, ↓reduceIte, beq_iff_eq]
    constructor
    · intro hgcd
      by_contra hnp
      have hmf := Nat.minFac_prime (by omega : n ≠ 1)
      have hsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
      have hlt : n.minFac < 149 := by nlinarith
      have hmem : n.minFac ∈ primes139 := primes139_complete _ hlt hmf
      have hd1 : n.minFac ∣ n := Nat.minFac_dvd n
      have hd2 : n.minFac ∣ P139 := List.dvd_prod hmem
      have hd3 : n.minFac ∣ Nat.gcd n P139 := Nat.dvd_gcd hd1 hd2
      rw [hgcd] at hd3
      exact hmf.ne_one (Nat.dvd_one.mp hd3)
    · intro hp
      rw [← Nat.coprime_iff_gcd_eq_one]
      refine hp.coprime_iff_not_dvd.mpr fun hd => ?_
      obtain ⟨q, hq, hdq⟩ := prime_dvd_list_prod hp hd
      have hqle := primes139_pos_le q hq
      have := Nat.le_of_dvd hqle.1 hdq
      omega

private def countPow2 : ℕ → ℕ → ℕ
  | 0, lo => if fastPrime lo then 1 else 0
  | d + 1, lo => countPow2 d lo + countPow2 d (lo + 2 ^ d)

private def countRangeFuel : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | d + 1, lo, len =>
    if len < 2 ^ d then countRangeFuel d lo len
    else countPow2 d lo + countRangeFuel d (lo + 2 ^ d) (len - 2 ^ d)

private def countFast (lo len : ℕ) : ℕ := countRangeFuel 15 lo len

private lemma countPow2_eq : ∀ d lo : ℕ, lo + 2 ^ d ≤ 22201 →
    countPow2 d lo = ((Ico lo (lo + 2 ^ d)).filter Nat.Prime).card
  | 0, lo, hle => by
    simp only [countPow2, pow_zero]
    rw [show Ico lo (lo + 1) = {lo} by ext x; simp]
    rw [filter_singleton]
    by_cases hp : Nat.Prime lo
    · have hf : fastPrime lo = true := (fastPrime_iff (by omega)).mpr hp
      simp [hf, hp]
    · have hf : fastPrime lo = false := by
        cases h : fastPrime lo
        · rfl
        · exact absurd ((fastPrime_iff (by omega)).mp h) hp
      simp [hf, hp]
  | d + 1, lo, hle => by
    simp only [countPow2]
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
    have hle' : lo + 2 ^ d + 2 ^ d ≤ 22201 := by linarith
    rw [countPow2_eq d lo (le_trans (Nat.le_add_right _ _) hle'), countPow2_eq d (lo + 2 ^ d) hle']
    rw [← card_union_of_disjoint]
    · congr 1; ext x; simp only [mem_union, mem_filter, mem_Ico]
      constructor
      · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩) <;> exact ⟨⟨by omega, by omega⟩, hp⟩
      · rintro ⟨⟨h1, h2⟩, hp⟩
        by_cases hx : x < lo + 2 ^ d
        · exact Or.inl ⟨⟨h1, hx⟩, hp⟩
        · exact Or.inr ⟨⟨by omega, by omega⟩, hp⟩
    · rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [mem_filter, mem_Ico] at hx1 hx2; omega

private lemma countRangeFuel_eq : ∀ d lo len : ℕ, len < 2 ^ d → lo + len ≤ 22201 →
    countRangeFuel d lo len = ((Ico lo (lo + len)).filter Nat.Prime).card
  | 0, lo, len, hlen, _ => by
    have : len = 0 := by simp at hlen; omega
    subst this; simp [countRangeFuel]
  | d + 1, lo, len, hlen, hle => by
    simp only [countRangeFuel]
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
    split_ifs with hlt
    · exact countRangeFuel_eq d lo len hlt hle
    · rw [countPow2_eq d lo (by omega), countRangeFuel_eq d (lo + 2 ^ d) (len - 2 ^ d) (by omega) (by omega)]
      rw [← card_union_of_disjoint]
      · congr 1; ext x; simp only [mem_union, mem_filter, mem_Ico]
        constructor
        · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩) <;> exact ⟨⟨by omega, by omega⟩, hp⟩
        · rintro ⟨⟨h1, h2⟩, hp⟩
          by_cases hx : x < lo + 2 ^ d
          · exact Or.inl ⟨⟨h1, hx⟩, hp⟩
          · exact Or.inr ⟨⟨by omega, by omega⟩, hp⟩
      · rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [mem_filter, mem_Ico] at hx1 hx2; omega

private lemma countFast_eq (len lo : ℕ) (h : lo + len ≤ 22201) :
    countFast lo len = ((Ico lo (lo + len)).filter Nat.Prime).card :=
  countRangeFuel_eq 15 lo len (by omega) h

private lemma primeCounting_eq_countFast {n : ℕ} (hn : n < 22201) :
    Nat.primeCounting n = countFast 0 (n + 1) := by
  rw [countFast_eq (n + 1) 0 (by omega), zero_add]
  simp only [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  congr 1; ext x; simp

private lemma primeCounting_sub_eq_countFast {a b : ℕ} (hab : a ≤ b) (hb : b < 22201) :
    Nat.primeCounting b - Nat.primeCounting a = countFast (a + 1) (b - a) := by
  have h1 := primeCounting_eq_countFast (by omega : a < 22201)
  have h2 := primeCounting_eq_countFast hb
  have h3 := countFast_eq (b - a) (a + 1) (by omega)
  have h4 := countFast_eq (a + 1) 0 (by omega)
  have h5 := countFast_eq (b + 1) 0 (by omega)
  rw [h1, h2, h4, h5, h3]
  have hsplit : (Ico 0 (0 + (b + 1))).filter Nat.Prime =
      (Ico 0 (0 + (a + 1))).filter Nat.Prime ∪ (Ico (a + 1) (a + 1 + (b - a))).filter Nat.Prime := by
    ext x; simp only [mem_union, mem_filter, mem_Ico]
    constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩
      by_cases hx : x < a + 1
      · exact Or.inl ⟨⟨h1, by omega⟩, hp⟩
      · exact Or.inr ⟨⟨by omega, by omega⟩, hp⟩
    · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩) <;> exact ⟨⟨by omega, by omega⟩, hp⟩
  rw [hsplit, card_union_of_disjoint]
  · omega
  · rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [mem_filter, mem_Ico] at hx1 hx2; omega

private lemma pi_16 : Nat.primeCounting 16 = 6 := by rw [primeCounting_eq_countFast (by omega)]; decide
private lemma pi_32 : Nat.primeCounting 32 = 11 := by rw [primeCounting_eq_countFast (by omega)]; decide
private lemma pi_64 : Nat.primeCounting 64 = 18 := by rw [primeCounting_eq_countFast (by omega)]; decide
private lemma pi_128 : Nat.primeCounting 128 = 31 := by rw [primeCounting_eq_countFast (by omega)]; decide
private lemma pi_256 : Nat.primeCounting 256 = 54 := by rw [primeCounting_eq_countFast (by omega)]; decide
private lemma pi_409 : Nat.primeCounting 409 = 80 := by rw [primeCounting_eq_countFast (by omega)]; decide
private lemma pi_512 : Nat.primeCounting 512 = 97 := by rw [primeCounting_eq_countFast (by omega)]; decide
private lemma pi_1024 : Nat.primeCounting 1024 = 172 := by rw [primeCounting_eq_countFast (by omega)]; decide
private lemma pi_2000 : Nat.primeCounting 2000 = 303 := by rw [primeCounting_eq_countFast (by omega)]; decide

/-! ### Section 4: Discrete Abel summation and explicit `pi` bounds -/

private lemma primeCounting_succ_sub (n : ℕ) :
    ((Nat.primeCounting (n + 1) : ℝ) - Nat.primeCounting n) =
      if (n + 1).Prime then 1 else 0 := by
  simp only [Nat.primeCounting, Nat.primeCounting', Nat.count_succ]
  split_ifs <;> simp

private lemma theta_succ_sub (n : ℕ) :
    θ (n + 1 : ℕ) - θ n = if (n + 1).Prime then Real.log (n + 1 : ℕ) else 0 := by
  unfold Chebyshev.theta
  rw [Nat.floor_natCast, Nat.floor_natCast]
  rw [show Ioc 0 (n + 1) = insert (n + 1) (Ioc 0 n) by ext x; simp; omega]
  rw [filter_insert]
  split_ifs with hp
  · rw [sum_insert (by simp)]; ring
  · ring

private lemma abel_sum {x0 N : ℕ} (hx0 : 2 ≤ x0) (hN : x0 ≤ N) :
    (Nat.primeCounting N : ℝ) - Nat.primeCounting x0 =
      θ N / Real.log N - θ x0 / Real.log x0 +
        ∑ k ∈ Ico x0 N, θ k * (1 / Real.log k - 1 / Real.log (k + 1 : ℕ)) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Ico_succ_top hk]
    have hlogk1 : Real.log ((k + 1 : ℕ) : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (show 1 < k + 1 by omega))).ne'
    have hstep : (Nat.primeCounting (k + 1) : ℝ) - Nat.primeCounting k =
        (θ (k + 1 : ℕ) - θ k) / Real.log (k + 1 : ℕ) := by
      rw [primeCounting_succ_sub, theta_succ_sub]
      split_ifs with hp
      · exact (div_self hlogk1).symm
      · simp
    have hring : θ (k + 1 : ℕ) / Real.log (k + 1 : ℕ) - θ k / Real.log k +
        θ k * (1 / Real.log k - 1 / Real.log (k + 1 : ℕ)) =
        (θ (k + 1 : ℕ) - θ k) / Real.log (k + 1 : ℕ) := by ring
    linarith

private lemma theta_sub_eq_sum_Ioc {a b : ℕ} (hab : a ≤ b) :
    θ b - θ a = ∑ p ∈ (Ioc a b).filter Nat.Prime, Real.log p := by
  unfold Chebyshev.theta
  rw [Nat.floor_natCast, Nat.floor_natCast]
  have hsplit : (Ioc 0 b).filter Nat.Prime = (Ioc 0 a).filter Nat.Prime ∪ (Ioc a b).filter Nat.Prime := by
    ext p; simp only [mem_union, mem_filter, mem_Ioc]
    constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩
      by_cases h : p ≤ a
      · exact Or.inl ⟨⟨h1, h⟩, hp⟩
      · exact Or.inr ⟨⟨by omega, h2⟩, hp⟩
    · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩) <;> exact ⟨⟨by omega, by omega⟩, hp⟩
  rw [hsplit, sum_union]
  · ring
  · rw [Finset.disjoint_left]; intro p h1 h2; simp only [mem_filter, mem_Ioc] at h1 h2; omega

private lemma card_primes_Ioc {a b : ℕ} (hab : a ≤ b) :
    ((Ioc a b).filter Nat.Prime).card = Nat.primeCounting b - Nat.primeCounting a := by
  simp only [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  have hsplit : (range (b + 1)).filter Nat.Prime =
      (range (a + 1)).filter Nat.Prime ∪ (Ioc a b).filter Nat.Prime := by
    ext p; simp only [mem_union, mem_filter, mem_range, mem_Ioc]
    constructor
    · rintro ⟨h1, hp⟩
      by_cases h : p < a + 1
      · exact Or.inl ⟨h, hp⟩
      · exact Or.inr ⟨⟨by omega, by omega⟩, hp⟩
    · rintro (⟨h1, hp⟩ | ⟨⟨h1, h2⟩, hp⟩) <;> exact ⟨by omega, hp⟩
  rw [hsplit, card_union_of_disjoint]
  · exact (Nat.add_sub_cancel_left _ _).symm
  · rw [Finset.disjoint_left]; intro p h1 h2; simp only [mem_filter, mem_range, mem_Ioc] at h1 h2; omega

private lemma theta_sub_ge {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ((Nat.primeCounting b - Nat.primeCounting a : ℕ) : ℝ) * Real.log a ≤ θ b - θ a := by
  rw [theta_sub_eq_sum_Ioc hab, ← card_primes_Ioc hab, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun p hp => ?_
  simp only [mem_filter, mem_Ioc] at hp
  exact Real.log_le_log (by exact_mod_cast ha) (by exact_mod_cast hp.1.1.le)

private lemma theta_sub_le {a b : ℕ} (hab : a ≤ b) :
    θ b - θ a ≤ ((Nat.primeCounting b - Nat.primeCounting a : ℕ) : ℝ) * Real.log b := by
  rw [theta_sub_eq_sum_Ioc hab, ← card_primes_Ioc hab, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun p hp => ?_
  simp only [mem_filter, mem_Ioc] at hp
  exact Real.log_le_log (by exact_mod_cast hp.2.pos) (by exact_mod_cast hp.1.2)

private lemma theta_409_ge : 501 * Real.log 2 ≤ θ 409 := by
  have h0 : 6 * Real.log 2 ≤ θ 16 := by
    have h := theta_sub_ge (a := 1) (b := 16) (by norm_num) (by norm_num)
    -- use p >= 2 directly on Ioc 0 16
    have h16 : θ 16 = ∑ p ∈ (Ioc 0 16).filter Nat.Prime, Real.log p := by
      simpa using theta_sub_eq_sum_Ioc (a := 0) (b := 16) (by norm_num)
    rw [h16]
    have hcard : ((Ioc 0 16).filter Nat.Prime).card = 6 := by
      rw [card_primes_Ioc (by norm_num), pi_16]; simp
    calc (6 : ℝ) * Real.log 2 = ∑ _p ∈ (Ioc 0 16).filter Nat.Prime, Real.log 2 := by
          rw [sum_const, hcard, nsmul_eq_mul]; norm_num
      _ ≤ _ := sum_le_sum fun p hp =>
          Real.log_le_log (by norm_num) (by exact_mod_cast (mem_filter.mp hp).2.two_le)
  have h1 := theta_sub_ge (a := 16) (b := 64) (by norm_num) (by norm_num)
  have h2 := theta_sub_ge (a := 64) (b := 128) (by norm_num) (by norm_num)
  have h3 := theta_sub_ge (a := 128) (b := 256) (by norm_num) (by norm_num)
  have h4 := theta_sub_ge (a := 256) (b := 409) (by norm_num) (by norm_num)
  rw [pi_16, pi_64] at h1; rw [pi_64, pi_128] at h2
  rw [pi_128, pi_256] at h3; rw [pi_256, pi_409] at h4
  have hl16 : Real.log (16 : ℕ) = 4 * Real.log 2 := by
    rw [show ((16 : ℕ) : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
  have hl64 : Real.log (64 : ℕ) = 6 * Real.log 2 := by
    rw [show ((64 : ℕ) : ℝ) = 2 ^ 6 by norm_num, Real.log_pow]; norm_num
  have hl128 : Real.log (128 : ℕ) = 7 * Real.log 2 := by
    rw [show ((128 : ℕ) : ℝ) = 2 ^ 7 by norm_num, Real.log_pow]; norm_num
  have hl256 : Real.log (256 : ℕ) = 8 * Real.log 2 := by
    rw [show ((256 : ℕ) : ℝ) = 2 ^ 8 by norm_num, Real.log_pow]; norm_num
  rw [hl16] at h1; rw [hl64] at h2; rw [hl128] at h3; rw [hl256] at h4
  norm_num at h1 h2 h3 h4
  linarith

private lemma theta_2000_le : θ 2000 ≤ 2980 * Real.log 2 := by
  have h0 := theta_sub_le (a := 0) (b := 32) (by norm_num)
  have h1 := theta_sub_le (a := 32) (b := 128) (by norm_num)
  have h2 := theta_sub_le (a := 128) (b := 512) (by norm_num)
  have h3 := theta_sub_le (a := 512) (b := 1024) (by norm_num)
  have h4 := theta_sub_le (a := 1024) (b := 2000) (by norm_num)
  simp only [Nat.cast_zero, Chebyshev.theta_zero, sub_zero, Nat.primeCounting_zero, Nat.sub_zero] at h0
  rw [pi_32] at h0 h1; rw [pi_128] at h1 h2; rw [pi_512] at h2 h3
  rw [pi_1024] at h3 h4; rw [pi_2000] at h4
  have hl32 : Real.log (32 : ℕ) = 5 * Real.log 2 := by
    rw [show ((32 : ℕ) : ℝ) = 2 ^ 5 by norm_num, Real.log_pow]; norm_num
  have hl128 : Real.log (128 : ℕ) = 7 * Real.log 2 := by
    rw [show ((128 : ℕ) : ℝ) = 2 ^ 7 by norm_num, Real.log_pow]; norm_num
  have hl512 : Real.log (512 : ℕ) = 9 * Real.log 2 := by
    rw [show ((512 : ℕ) : ℝ) = 2 ^ 9 by norm_num, Real.log_pow]; norm_num
  have hl1024 : Real.log (1024 : ℕ) = 10 * Real.log 2 := by
    rw [show ((1024 : ℕ) : ℝ) = 2 ^ 10 by norm_num, Real.log_pow]; norm_num
  have hl2000 : Real.log (2000 : ℕ) ≤ 11 * Real.log 2 := by
    calc Real.log (2000 : ℕ) ≤ Real.log ((2 ^ 11 : ℕ) : ℝ) := Real.log_le_log (by norm_num) (by norm_num)
      _ = 11 * Real.log 2 := by rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]; norm_num
  rw [hl32] at h0; rw [hl128] at h1; rw [hl512] at h2; rw [hl1024] at h3
  norm_num at h0 h1 h2 h3 h4 hl2000
  linarith

private lemma log_409_bounds : (6.003 : ℝ) < Real.log 409 ∧ Real.log 409 < (6.020 : ℝ) := by
  have h2l := log_two_lo; have h2h := log_two_hi
  have ⟨h3l, h3h⟩ := log_three_bounds; have ⟨h5l, h5h⟩ := log_five_bounds
  constructor
  · have h1 : Real.log (3 ^ 4 * 5 : ℝ) ≤ Real.log 409 := Real.log_le_log (by norm_num) (by norm_num)
    rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow] at h1; push_cast at h1; linarith
  · have h2 : Real.log ((409 : ℝ) ^ 2) ≤ Real.log (2 * 3 ^ 3 * 5 ^ 5 : ℝ) :=
      Real.log_le_log (by norm_num) (by norm_num)
    rw [Real.log_pow, Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow] at h2
    push_cast at h2; linarith

private lemma log_2000_bounds : (7.6006 : ℝ) < Real.log 2000 ∧ Real.log 2000 < (7.6010 : ℝ) := by
  have h2l := log_two_lo; have h2h := log_two_hi
  have ⟨h5l, h5h⟩ := log_five_bounds
  have h : Real.log (2000 : ℝ) = 4 * Real.log 2 + 3 * Real.log 5 := by
    rw [show (2000 : ℝ) = 2 ^ 4 * 5 ^ 3 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow]; push_cast; ring
  constructor <;> linarith

private noncomputable def F_fn (t : ℝ) : ℝ := t / Real.log t ^ 2 + 4.5 * t / Real.log t ^ 3

private noncomputable def G_fn (t : ℝ) : ℝ := t / Real.log t ^ 2

private lemma hasDerivAt_F {t : ℝ} (ht : 1 < t) :
    HasDerivAt F_fn (1 / Real.log t ^ 2 + (2.5 * Real.log t - 13.5) / Real.log t ^ 4) t := by
  have ht0 : 0 < t := lt_trans zero_lt_one ht
  have hl0 : 0 < Real.log t := Real.log_pos ht
  have hd1 : HasDerivAt (fun s => s / Real.log s ^ 2)
      ((1 * Real.log t ^ 2 - t * (2 * Real.log t ^ (2 - 1) * t⁻¹)) / (Real.log t ^ 2) ^ 2) t :=
    (hasDerivAt_id t).div ((Real.hasDerivAt_log ht0.ne').pow 2) (pow_ne_zero 2 hl0.ne')
  have hd2 : HasDerivAt (fun s => 4.5 * s / Real.log s ^ 3)
      ((4.5 * 1 * Real.log t ^ 3 - (4.5 * t) * (3 * Real.log t ^ (3 - 1) * t⁻¹)) / (Real.log t ^ 3) ^ 2) t :=
    ((hasDerivAt_id t).const_mul 4.5).div ((Real.hasDerivAt_log ht0.ne').pow 3) (pow_ne_zero 3 hl0.ne')
  have hsum := hd1.add hd2
  have hval : (1 * Real.log t ^ 2 - t * (2 * Real.log t ^ (2 - 1) * t⁻¹)) / (Real.log t ^ 2) ^ 2 +
      (4.5 * 1 * Real.log t ^ 3 - 4.5 * t * (3 * Real.log t ^ (3 - 1) * t⁻¹)) / (Real.log t ^ 3) ^ 2 =
      1 / Real.log t ^ 2 + (2.5 * Real.log t - 13.5) / Real.log t ^ 4 := by
    norm_num
    field_simp [ht0.ne', hl0.ne']
    ring
  rwa [hval] at hsum

private lemma hasDerivAt_G {t : ℝ} (ht : 1 < t) :
    HasDerivAt G_fn (1 / Real.log t ^ 2 - 2 / Real.log t ^ 3) t := by
  have ht0 : 0 < t := lt_trans zero_lt_one ht
  have hl0 : 0 < Real.log t := Real.log_pos ht
  have hd1 : HasDerivAt (fun s => s / Real.log s ^ 2)
      ((1 * Real.log t ^ 2 - t * (2 * Real.log t ^ (2 - 1) * t⁻¹)) / (Real.log t ^ 2) ^ 2) t :=
    (hasDerivAt_id t).div ((Real.hasDerivAt_log ht0.ne').pow 2) (pow_ne_zero 2 hl0.ne')
  have hval : (1 * Real.log t ^ 2 - t * (2 * Real.log t ^ (2 - 1) * t⁻¹)) / (Real.log t ^ 2) ^ 2 =
      1 / Real.log t ^ 2 - 2 / Real.log t ^ 3 := by
    norm_num
    field_simp [ht0.ne', hl0.ne']
  rwa [hval] at hd1

private lemma F_step {k : ℕ} (hk : 409 ≤ k) :
    (k : ℝ) * (1 / Real.log k - 1 / Real.log (k + 1 : ℕ)) ≤ F_fn (k + 1 : ℕ) - F_fn k := by
  have hk_r : (409 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hk1 : (k : ℝ) < ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hcont : ContinuousOn F_fn (Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ)) := fun t ht =>
    (hasDerivAt_F (by linarith [ht.1])).continuousAt.continuousWithinAt
  have hderiv : ∀ t ∈ Set.Ioo (k : ℝ) ((k + 1 : ℕ) : ℝ),
      HasDerivAt F_fn (1 / Real.log t ^ 2 + (2.5 * Real.log t - 13.5) / Real.log t ^ 4) t :=
    fun t ht => hasDerivAt_F (by linarith [ht.1])
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F_fn _ hk1 hcont hderiv
  have hdiff : F_fn (k + 1 : ℕ) - F_fn k =
      1 / Real.log c ^ 2 + (2.5 * Real.log c - 13.5) / Real.log c ^ 4 := by
    have hsub : ((k + 1 : ℕ) : ℝ) - k = 1 := by push_cast; ring
    rw [hsub, div_one] at hslope
    linarith
  rw [hdiff]
  have hlk6 : (6 : ℝ) < Real.log k :=
    lt_of_lt_of_le (by linarith [log_409_bounds.1]) (Real.log_le_log (by norm_num) hk_r)
  have hlk_le_lc : Real.log k ≤ Real.log c := Real.log_le_log hk0 hc.1.le
  have hlc_le_lk1 : Real.log c ≤ Real.log (k + 1 : ℕ) :=
    Real.log_le_log (by linarith [hc.1]) hc.2.le
  have hlog_step : Real.log (k + 1 : ℕ) - Real.log k ≤ 1 / (k : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((k + 1 : ℕ) : ℝ) / k by positivity)
    rw [Real.log_div (by positivity) hk0.ne'] at h
    have h1 : ((k + 1 : ℕ) : ℝ) / k - 1 = 1 / k := by push_cast; field_simp; ring
    linarith
  have hlhs : (k : ℝ) * (1 / Real.log k - 1 / Real.log (k + 1 : ℕ)) ≤ 1 / Real.log k ^ 2 := by
    have h1 : (k : ℝ) * (1 / Real.log k - 1 / Real.log (k + 1 : ℕ)) =
        (k : ℝ) * (Real.log (k + 1 : ℕ) - Real.log k) / (Real.log k * Real.log (k + 1 : ℕ)) := by
      set a := Real.log (k : ℝ); set b := Real.log ((k + 1 : ℕ) : ℝ)
      have ha : a ≠ 0 := by linarith
      have hb : b ≠ 0 := by linarith
      field_simp [ha, hb]
    rw [h1]
    have hnum : (k : ℝ) * (Real.log (k + 1 : ℕ) - Real.log k) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hlog_step hk0.le
      have : (k : ℝ) * (1 / k) = 1 := by field_simp
      linarith
    have hden : Real.log k ^ 2 ≤ Real.log k * Real.log (k + 1 : ℕ) := by nlinarith
    calc (k : ℝ) * (Real.log (k + 1 : ℕ) - Real.log k) / (Real.log k * Real.log (k + 1 : ℕ))
        ≤ 1 / (Real.log k * Real.log (k + 1 : ℕ)) :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ 1 / Real.log k ^ 2 := div_le_div_of_nonneg_left zero_le_one (by positivity) hden
  -- Now show 1 / log k ^ 2 <= 1 / log c ^ 2 + (2.5 * log c - 13.5) / log c ^ 4
  have hlc_bound : Real.log c ≤ 0.6 * (k : ℝ) := by
    have h1 : Real.log ((k + 1 : ℕ) : ℝ) = Real.log 2 + Real.log (((k + 1 : ℕ) : ℝ) / 2) := by
      rw [← Real.log_mul (by norm_num) (by positivity)]; congr 1; ring
    have h2 : Real.log (((k + 1 : ℕ) : ℝ) / 2) ≤ ((k + 1 : ℕ) : ℝ) / 2 - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have h2h := log_two_hi
    have hlc_le' : Real.log c ≤ Real.log ((k : ℝ) + 1) := by exact_mod_cast hlc_le_lk1
    push_cast at h1 h2
    linarith
  have hlc_ratio : Real.log c ≤ 1.01 * Real.log k := by
    have : (1 : ℝ) / k ≤ 0.01 * Real.log k := by
      rw [div_le_iff₀ hk0]; nlinarith
    linarith
  have hmain : 1 / Real.log k ^ 2 ≤ 1 / Real.log c ^ 2 + (2.5 * Real.log c - 13.5) / Real.log c ^ 4 := by
    have hlk_pos : 0 < Real.log k := by linarith
    have hlc_pos : 0 < Real.log c := by linarith
    rw [← sub_nonneg]
    have hrew : 1 / Real.log c ^ 2 + (2.5 * Real.log c - 13.5) / Real.log c ^ 4 - 1 / Real.log k ^ 2 =
        (Real.log k ^ 2 * (2.5 * Real.log c - 13.5) -
          Real.log c ^ 2 * (Real.log c - Real.log k) * (Real.log c + Real.log k)) /
        (Real.log k ^ 2 * Real.log c ^ 4) := by
      field_simp [hlk_pos.ne', hlc_pos.ne']; ring
    rw [hrew]
    apply div_nonneg _ (by positivity)
    have hdiff_c : (k : ℝ) * (Real.log c - Real.log k) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left (show Real.log c - Real.log k ≤ 1 / k by linarith) hk0.le
      have : (k : ℝ) * (1 / k) = 1 := by field_simp
      linarith
    have h1 : Real.log c ^ 2 ≤ 1.0201 * Real.log k ^ 2 := by nlinarith
    have h2 : Real.log c ^ 2 * (Real.log c - Real.log k) * (Real.log c + Real.log k) ≤
        1.0201 * Real.log k ^ 2 * (1 / k) * (2 * Real.log c) := by
      have hdiff_le : Real.log c - Real.log k ≤ 1 / k := by linarith
      have hsum_le : Real.log c + Real.log k ≤ 2 * Real.log c := by linarith
      have ha : 0 ≤ Real.log c - Real.log k := by linarith
      have hb : Real.log c ^ 2 * (Real.log c - Real.log k) ≤ 1.0201 * Real.log k ^ 2 * (1 / k) :=
        mul_le_mul h1 hdiff_le ha (by positivity)
      exact mul_le_mul hb hsum_le (by positivity) (by positivity)
    have h3 : (1 / (k : ℝ)) * (2 * Real.log c) ≤ 1.2 := by
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hk0]; linarith
    have h4 : 1.0201 * Real.log k ^ 2 * (1 / k) * (2 * Real.log c) =
        1.0201 * Real.log k ^ 2 * ((1 / k) * (2 * Real.log c)) := by ring
    nlinarith
  exact le_trans hlhs hmain

private lemma G_step {k : ℕ} (hk : 2000 ≤ k) :
    G_fn (k + 1 : ℕ) - G_fn k ≤ (k : ℝ) * (1 / Real.log k - 1 / Real.log (k + 1 : ℕ)) := by
  have hk_r : (2000 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hk1 : (k : ℝ) < ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hcont : ContinuousOn G_fn (Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ)) := fun t ht =>
    (hasDerivAt_G (by linarith [ht.1])).continuousAt.continuousWithinAt
  have hderiv : ∀ t ∈ Set.Ioo (k : ℝ) ((k + 1 : ℕ) : ℝ),
      HasDerivAt G_fn (1 / Real.log t ^ 2 - 2 / Real.log t ^ 3) t :=
    fun t ht => hasDerivAt_G (by linarith [ht.1])
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope G_fn _ hk1 hcont hderiv
  have hdiff : G_fn (k + 1 : ℕ) - G_fn k = 1 / Real.log c ^ 2 - 2 / Real.log c ^ 3 := by
    have hsub : ((k + 1 : ℕ) : ℝ) - k = 1 := by push_cast; ring
    rw [hsub, div_one] at hslope
    linarith
  rw [hdiff]
  have hlk7 : (7 : ℝ) < Real.log k :=
    lt_of_lt_of_le (by linarith [log_2000_bounds.1]) (Real.log_le_log (by norm_num) hk_r)
  have hlk_le_lc : Real.log k ≤ Real.log c := Real.log_le_log hk0 hc.1.le
  have hlc_le_lk1 : Real.log c ≤ Real.log (k + 1 : ℕ) :=
    Real.log_le_log (by linarith [hc.1]) hc.2.le
  have hlog_lo : 1 / ((k + 1 : ℕ) : ℝ) ≤ Real.log (k + 1 : ℕ) - Real.log k := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (k : ℝ) / ((k + 1 : ℕ) : ℝ) by positivity)
    rw [Real.log_div hk0.ne' (by positivity)] at h
    have h1 : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -(1 / ((k + 1 : ℕ) : ℝ)) := by
      push_cast; field_simp; ring
    linarith
  have hlog_hi : Real.log (k + 1 : ℕ) - Real.log k ≤ 1 / (k : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((k + 1 : ℕ) : ℝ) / k by positivity)
    rw [Real.log_div (by positivity) hk0.ne'] at h
    have h1 : ((k + 1 : ℕ) : ℝ) / k - 1 = 1 / k := by push_cast; field_simp; ring
    linarith
  have hlk_pos : 0 < Real.log (k : ℝ) := by linarith
  have hlc_pos : 0 < Real.log c := by linarith
  have hlk1_pos : 0 < Real.log (k + 1 : ℕ) := by linarith
  have hrhs : ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) / Real.log (k + 1 : ℕ) ^ 2 ≤
      (k : ℝ) * (1 / Real.log k - 1 / Real.log (k + 1 : ℕ)) := by
    have h1 : (k : ℝ) * (1 / Real.log k - 1 / Real.log (k + 1 : ℕ)) =
        (k : ℝ) * (Real.log (k + 1 : ℕ) - Real.log k) / (Real.log k * Real.log (k + 1 : ℕ)) := by
      set a := Real.log (k : ℝ); set b := Real.log ((k + 1 : ℕ) : ℝ)
      field_simp [hlk_pos.ne', hlk1_pos.ne']
    rw [h1]
    have hnum : (k : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ (k : ℝ) * (Real.log (k + 1 : ℕ) - Real.log k) := by
      have := mul_le_mul_of_nonneg_left hlog_lo hk0.le
      rw [mul_one_div] at this; exact this
    have hden : Real.log k * Real.log (k + 1 : ℕ) ≤ Real.log (k + 1 : ℕ) ^ 2 := by nlinarith
    calc ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) / Real.log (k + 1 : ℕ) ^ 2
        ≤ ((k : ℝ) * (Real.log (k + 1 : ℕ) - Real.log k)) / Real.log (k + 1 : ℕ) ^ 2 :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ ((k : ℝ) * (Real.log (k + 1 : ℕ) - Real.log k)) / (Real.log k * Real.log (k + 1 : ℕ)) :=
          div_le_div_of_nonneg_left (by nlinarith) (mul_pos hlk_pos hlk1_pos) hden
  refine le_trans ?_ hrhs
  rw [← sub_nonneg]
  have hrew : ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) / Real.log (k + 1 : ℕ) ^ 2 -
      (1 / Real.log c ^ 2 - 2 / Real.log c ^ 3) =
      ((k : ℝ) * Real.log c ^ 3 - ((k + 1 : ℕ) : ℝ) * (Real.log c - 2) * Real.log (k + 1 : ℕ) ^ 2) /
      (((k + 1 : ℕ) : ℝ) * Real.log (k + 1 : ℕ) ^ 2 * Real.log c ^ 3) := by
    field_simp [show ((k + 1 : ℕ) : ℝ) ≠ 0 by positivity, hlk1_pos.ne', hlc_pos.ne']
  rw [hrew]
  apply div_nonneg _ (by positivity)
  have hlk1_sq : Real.log (k + 1 : ℕ) ^ 2 ≤ Real.log c ^ 2 + 3 * Real.log c / (k : ℝ) := by
    have hd : Real.log (k + 1 : ℕ) - Real.log c ≤ 1 / (k : ℝ) := by linarith
    have hs : Real.log (k + 1 : ℕ) + Real.log c ≤ 3 * Real.log c := by
      have : (1 : ℝ) / k ≤ Real.log c := by rw [div_le_iff₀ hk0]; nlinarith
      linarith
    have hprod : (Real.log (k + 1 : ℕ) - Real.log c) * (Real.log (k + 1 : ℕ) + Real.log c) ≤
        (1 / (k : ℝ)) * (3 * Real.log c) :=
      mul_le_mul hd hs (by positivity) (by positivity)
    linarith [show (1 / (k : ℝ)) * (3 * Real.log c) = 3 * Real.log c / k by ring]
  have hlc_le_k : Real.log c ≤ (k : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((k + 1 : ℕ) : ℝ) by positivity)
    have h2 : ((k + 1 : ℕ) : ℝ) - 1 = k := by push_cast; ring
    linarith
  have hk1_cast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  rw [hk1_cast]
  have hmul : ((k : ℝ) + 1) * (Real.log c - 2) * Real.log (k + 1 : ℕ) ^ 2 ≤
      ((k : ℝ) + 1) * (Real.log c - 2) * (Real.log c ^ 2 + 3 * Real.log c / k) :=
    mul_le_mul_of_nonneg_left hlk1_sq (by nlinarith)
  have hdiv_bound : ((k : ℝ) + 1) * (3 * Real.log c / (k : ℝ)) ≤ 4 * Real.log c := by
    have h1 : ((k : ℝ) + 1) * (3 * Real.log c / k) = (3 + 3 / k) * Real.log c := by
      field_simp [hk0.ne']
    rw [h1]
    have h2 : (3 : ℝ) / k ≤ 1 := by rw [div_le_iff₀ hk0]; linarith
    nlinarith
  have hmul2 : ((k : ℝ) + 1) * (Real.log c - 2) * (3 * Real.log c / (k : ℝ)) ≤
      4 * Real.log c * (Real.log c - 2) := by
    have : ((k : ℝ) + 1) * (Real.log c - 2) * (3 * Real.log c / k) =
        ((k : ℝ) + 1) * (3 * Real.log c / k) * (Real.log c - 2) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hdiv_bound (by linarith)
  push_cast at hmul ⊢
  nlinarith

private lemma sum_Ico_telescoping (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Ico a b, (f (k + 1) - f k) = f b - f a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ k hk ih => rw [Finset.sum_Ico_succ_top hk, ih]; ring

private lemma log_sq_div_le {x0 : ℝ} (hx0 : 409 ≤ x0) {x : ℝ} (hx : x0 ≤ x) :
    Real.log x ^ 2 / x ≤ Real.log x0 ^ 2 / x0 := by
  have hx0_gt1 : 1 < x0 := by linarith
  have hlog : (2 : ℝ) ≤ 1 * Real.log x0 := by
    have := Real.log_le_log (by norm_num) hx0
    linarith [log_409_bounds.1]
  have hanti := antitoneOn_log_pow_div_rpow 2 1 zero_lt_one hx0_gt1 hlog
  have h := hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  simpa only [rpow_one] using h

private lemma log_cube_div_le {x0 : ℝ} (hx0 : 409 ≤ x0) {x : ℝ} (hx : x0 ≤ x) :
    Real.log x ^ 3 / x ≤ Real.log x0 ^ 3 / x0 := by
  have hx0_gt1 : 1 < x0 := by linarith
  have hlog : (3 : ℝ) ≤ 1 * Real.log x0 := by
    have := Real.log_le_log (by norm_num) hx0
    linarith [log_409_bounds.1]
  have hanti := antitoneOn_log_pow_div_rpow 3 1 zero_lt_one hx0_gt1 hlog
  have h := hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  simpa only [rpow_one] using h

private lemma log_div_sqrt_le {x0 : ℝ} (hx0 : 409 ≤ x0) {x : ℝ} (hx : x0 ≤ x) :
    Real.log x / Real.sqrt x ≤ Real.log x0 / Real.sqrt x0 := by
  have hx0_gt1 : 1 < x0 := by linarith
  have hlog : ((1 : ℕ) : ℝ) ≤ (1 / 2 : ℝ) * Real.log x0 := by
    have := Real.log_le_log (by norm_num) hx0
    norm_num; linarith [log_409_bounds.1]
  have hanti := antitoneOn_log_pow_div_rpow 1 (1 / 2) (by norm_num) hx0_gt1 hlog
  have h := hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  simpa only [pow_one, Real.sqrt_eq_rpow] using h

private lemma log_div_rpow23_le {x0 : ℝ} (hx0 : 409 ≤ x0) {x : ℝ} (hx : x0 ≤ x) :
    Real.log x / x ^ ((2 : ℝ) / 3) ≤ Real.log x0 / x0 ^ ((2 : ℝ) / 3) := by
  have hx0_gt1 : 1 < x0 := by linarith
  have hlog : ((1 : ℕ) : ℝ) ≤ (2 / 3 : ℝ) * Real.log x0 := by
    have := Real.log_le_log (by norm_num) hx0
    norm_num; linarith [log_409_bounds.1]
  have hanti := antitoneOn_log_pow_div_rpow 1 (2 / 3) (by norm_num) hx0_gt1 hlog
  have h := hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  simpa only [pow_one] using h

private lemma pi_hi_409 {N : ℕ} (hN : 409 ≤ N) :
    (Nat.primeCounting N : ℝ) ≤
      (1.106 : ℝ) * N / Real.log N + 1.2 * Real.log N + 1.215 * F_fn N := by
  have habel := abel_sum (x0 := 409) (N := N) (by norm_num) hN
  rw [pi_409] at habel
  have hthN : θ N ≤ (1.106 : ℝ) * N + 1.2 * Real.log N ^ 2 := theta_le_analytic (by omega)
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hthN_div : θ N / Real.log N ≤ (1.106 : ℝ) * N / Real.log N + 1.2 * Real.log N := by
    calc θ N / Real.log N ≤ ((1.106 : ℝ) * N + 1.2 * Real.log N ^ 2) / Real.log N :=
          div_le_div_of_nonneg_right hthN hlogN.le
      _ = (1.106 : ℝ) * N / Real.log N + 1.2 * Real.log N := by field_simp [hlogN.ne']
  have hsum : ∑ k ∈ Ico 409 N, θ k * (1 / Real.log k - 1 / Real.log (k + 1 : ℕ)) ≤
      1.215 * (F_fn N - F_fn 409) := by
    have htele := sum_Ico_telescoping (fun k : ℕ => F_fn k) hN
    calc ∑ k ∈ Ico 409 N, θ k * (1 / Real.log k - 1 / Real.log (k + 1 : ℕ))
        ≤ ∑ k ∈ Ico 409 N, (1.215 * (k : ℝ)) * (1 / Real.log k - 1 / Real.log (k + 1 : ℕ)) := by
          refine sum_le_sum fun k hk => ?_
          have hk409 : 409 ≤ k := (mem_Ico.mp hk).1
          have hthk := theta_le_analytic (show 1 ≤ k by omega)
          have hsq := log_sq_div_le (x0 := 409) le_rfl (show (409 : ℝ) ≤ k by exact_mod_cast hk409)
          have hl409 := log_409_bounds.2
          have hsq_num : Real.log (k : ℝ) ^ 2 / k ≤ 6.020 ^ 2 / 409 := by
            have h1 : Real.log (409 : ℝ) ^ 2 ≤ 6.020 ^ 2 := by nlinarith [log_409_bounds.1]
            exact le_trans hsq (div_le_div_of_nonneg_right h1 (by norm_num))
          have hthk_lin : θ k ≤ 1.215 * (k : ℝ) := by
            have hk0 : (0 : ℝ) < k := by positivity
            have hmul := mul_le_mul_of_nonneg_right hsq_num hk0.le
            rw [div_mul_cancel₀ _ hk0.ne'] at hmul
            linarith
          have hdiff_nn : 0 ≤ 1 / Real.log k - 1 / Real.log (k + 1 : ℕ) := by
            have hlk : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < k by omega))
            have hle : Real.log (k : ℝ) ≤ Real.log (k + 1 : ℕ) :=
              Real.log_le_log (by positivity) (by push_cast; linarith)
            exact sub_nonneg.mpr (one_div_le_one_div_of_le hlk hle)
          exact mul_le_mul_of_nonneg_right hthk_lin hdiff_nn
      _ ≤ ∑ k ∈ Ico 409 N, 1.215 * (F_fn (k + 1 : ℕ) - F_fn k) := by
          refine sum_le_sum fun k hk => ?_
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (F_step (mem_Ico.mp hk).1) (by norm_num)
      _ = 1.215 * (F_fn N - F_fn 409) := by rw [← mul_sum, htele]; norm_num
  have hconst : (80 : ℝ) - θ 409 / Real.log 409 - 1.215 * F_fn 409 ≤ 0 := by
    have h409 := theta_409_ge
    have h2l := log_two_lo
    have ⟨hl1, hl2⟩ := log_409_bounds
    have hd1 : 501 * (0.693147 : ℝ) / 6.020 ≤ θ 409 / Real.log 409 := by
      calc 501 * (0.693147 : ℝ) / 6.020
          ≤ (501 * Real.log 2) / 6.020 := div_le_div_of_nonneg_right (by linarith) (by norm_num)
        _ ≤ θ 409 / 6.020 := div_le_div_of_nonneg_right h409 (by norm_num)
        _ ≤ θ 409 / Real.log 409 := div_le_div_of_nonneg_left (Chebyshev.theta_nonneg _) (by linarith) hl2.le
    have hF : (409 : ℝ) / 6.020 ^ 2 + 4.5 * 409 / 6.020 ^ 3 ≤ F_fn 409 := by
      unfold F_fn
      have hsq : Real.log (409 : ℝ) ^ 2 ≤ 6.020 ^ 2 := by nlinarith
      have hcb : Real.log (409 : ℝ) ^ 3 ≤ 6.020 ^ 3 := by nlinarith
      have h1 : (409 : ℝ) / 6.020 ^ 2 ≤ 409 / Real.log 409 ^ 2 :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hsq
      have h2 : 4.5 * (409 : ℝ) / 6.020 ^ 3 ≤ 4.5 * 409 / Real.log 409 ^ 3 :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hcb
      linarith
    norm_num at hd1 hF
    linarith
  simp only [Nat.cast_ofNat] at habel
  linarith

private lemma pi_hi_two_of_base {N0 N : ℕ} {L_lo L_hi B : ℝ}
    (h409 : 409 ≤ N0) (hN : N0 ≤ N)
    (hLlo : L_lo ≤ Real.log N0) (hLhi : Real.log N0 ≤ L_hi) (hLlo_pos : 0 < L_lo)
    (hB : 1.2 * L_hi ^ 3 / (N0 : ℝ) + 1.215 + 1.215 * 4.5 / L_lo ≤ B) :
    (Nat.primeCounting N : ℝ) ≤ (1.106 : ℝ) * N / Real.log N + B * N / Real.log N ^ 2 := by
  have hhi := pi_hi_409 (le_trans h409 hN)
  have hN0_r : (409 : ℝ) ≤ N0 := by exact_mod_cast h409
  have hNN0 : (N0 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hlogN : L_lo ≤ Real.log N := le_trans hLlo (Real.log_le_log (by linarith) hNN0)
  have hlogN_pos : 0 < Real.log (N : ℝ) := lt_of_lt_of_le hLlo_pos hlogN
  have hcb := log_cube_div_le hN0_r hNN0
  have hcb_num : Real.log (N : ℝ) ^ 3 / N ≤ L_hi ^ 3 / (N0 : ℝ) := by
    have hl0 : 0 ≤ Real.log (N0 : ℝ) := le_trans hLlo_pos.le hLlo
    have h1 : Real.log (N0 : ℝ) ^ 3 ≤ L_hi ^ 3 := pow_le_pow_left₀ hl0 hLhi 3
    exact le_trans hcb (div_le_div_of_nonneg_right h1 (by linarith))
  have hterm1 : 1.2 * Real.log (N : ℝ) ≤ (1.2 * L_hi ^ 3 / (N0 : ℝ)) * (N / Real.log N ^ 2) := by
    have := mul_le_mul_of_nonneg_left hcb_num (by norm_num : (0 : ℝ) ≤ 1.2)
    have hmul := mul_le_mul_of_nonneg_right this (show 0 ≤ (N : ℝ) / Real.log N ^ 2 by positivity)
    have hsimp : 1.2 * (Real.log (N : ℝ) ^ 3 / N) * (N / Real.log N ^ 2) = 1.2 * Real.log N := by
      field_simp [hNpos.ne', hlogN_pos.ne']
    have hrew : 1.2 * (L_hi ^ 3 / (N0 : ℝ)) * ((N : ℝ) / Real.log N ^ 2) =
        1.2 * L_hi ^ 3 / (N0 : ℝ) * ((N : ℝ) / Real.log N ^ 2) := by ring
    linarith
  have hterm2 : 1.215 * F_fn N ≤ (1.215 + 1.215 * 4.5 / L_lo) * (N / Real.log N ^ 2) := by
    unfold F_fn
    have hinv : 4.5 / Real.log (N : ℝ) ≤ 4.5 / L_lo :=
      div_le_div_of_nonneg_left (by norm_num) hLlo_pos hlogN
    have h1 : 4.5 * (N : ℝ) / Real.log N ^ 3 ≤ (4.5 / L_lo) * (N / Real.log N ^ 2) := by
      have : 4.5 * (N : ℝ) / Real.log N ^ 3 = (4.5 / Real.log N) * (N / Real.log N ^ 2) := by
        field_simp [hlogN_pos.ne']
      rw [this]
      exact mul_le_mul_of_nonneg_right hinv (by positivity)
    have h2 : 1.215 * ((N : ℝ) / Real.log N ^ 2 + (4.5 / L_lo) * (N / Real.log N ^ 2)) =
        (1.215 + 1.215 * 4.5 / L_lo) * (N / Real.log N ^ 2) := by ring
    linarith
  have hsum : (1.2 * L_hi ^ 3 / (N0 : ℝ) + (1.215 + 1.215 * 4.5 / L_lo)) * ((N : ℝ) / Real.log N ^ 2) ≤
      B * (N / Real.log N ^ 2) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have heq : B * (N : ℝ) / Real.log N ^ 2 = B * ((N : ℝ) / Real.log N ^ 2) := by ring
  linarith

private lemma pi_hi_two {N : ℕ} (hN : 409 ≤ N) :
    (Nat.primeCounting N : ℝ) ≤ (1.106 : ℝ) * N / Real.log N + 2.77 * N / Real.log N ^ 2 :=
  pi_hi_two_of_base (N0 := 409) (L_lo := 6.003) (L_hi := 6.020) le_rfl hN
    log_409_bounds.1.le log_409_bounds.2.le (by norm_num) (by norm_num)

private lemma pi_hi_add_one_two {N : ℕ} (hN : 409 ≤ N) :
    (Nat.primeCounting N : ℝ) + 1 ≤ (1.106 : ℝ) * N / Real.log N + 2.89 * N / Real.log N ^ 2 := by
  have h1 := pi_hi_two hN
  have hsq := log_sq_div_le (x0 := 409) le_rfl (show (409 : ℝ) ≤ N by exact_mod_cast hN)
  have hl409 := log_409_bounds.2
  have hsq_num : Real.log (N : ℝ) ^ 2 / N ≤ 0.12 := by
    have : Real.log (409 : ℝ) ^ 2 ≤ 6.020 ^ 2 := by nlinarith [log_409_bounds.1]
    have : Real.log (409 : ℝ) ^ 2 / 409 ≤ 6.020 ^ 2 / 409 := div_le_div_of_nonneg_right this (by norm_num)
    linarith
  have hNpos : (0 : ℝ) < N := by positivity
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have h1le : (1 : ℝ) ≤ 0.12 * N / Real.log N ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right hsq_num hNpos.le
    rw [div_mul_cancel₀ _ hNpos.ne'] at this
    linarith
  have : 2.77 * (N : ℝ) / Real.log N ^ 2 + 0.12 * N / Real.log N ^ 2 = 2.89 * N / Real.log N ^ 2 := by ring
  linarith

private lemma pi_hi_single {N : ℕ} (hN : 409 ≤ N) :
    (Nat.primeCounting N : ℝ) + 1 ≤ (1.59 : ℝ) * N / Real.log N := by
  have h1 := pi_hi_add_one_two hN
  have hlog6 : (6.003 : ℝ) ≤ Real.log N :=
    le_trans log_409_bounds.1.le (Real.log_le_log (by norm_num) (by exact_mod_cast hN))
  have hNpos : (0 : ℝ) < N := by positivity
  have h2 : 2.89 * (N : ℝ) / Real.log N ^ 2 ≤ (2.89 / 6.003) * (N / Real.log N) := by
    have : 2.89 * (N : ℝ) / Real.log N ^ 2 = (2.89 / Real.log N) * (N / Real.log N) := by
      field_simp [show Real.log (N : ℝ) ≠ 0 by linarith]
    rw [this]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlog6) (by positivity)
  have h3 : (2.89 / 6.003 : ℝ) * ((N : ℝ) / Real.log N) ≤ 0.484 * (N / Real.log N) :=
    mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have : (1.106 : ℝ) * N / Real.log N + 0.484 * (N / Real.log N) = 1.59 * N / Real.log N := by ring
  linarith

private lemma log_2500_bounds : (7.8236 : ℝ) < Real.log 2500 ∧ Real.log 2500 < (7.8242 : ℝ) := by
  have h2l := log_two_lo; have h2h := log_two_hi
  have ⟨h5l, h5h⟩ := log_five_bounds
  have h : Real.log (2500 : ℝ) = 2 * Real.log 2 + 4 * Real.log 5 := by
    rw [show (2500 : ℝ) = 2 ^ 2 * 5 ^ 4 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow]; push_cast; ring
  constructor <;> linarith

private lemma log_8200_bounds : (9.010 : ℝ) < Real.log 8200 ∧ Real.log 8200 < (9.065 : ℝ) := by
  have h2l := log_two_lo; have h2h := log_two_hi
  have ⟨_, h3h⟩ := log_three_bounds; have ⟨_, h5h⟩ := log_five_bounds
  constructor
  · have h1 : Real.log (2 ^ 13 : ℝ) ≤ Real.log 8200 := Real.log_le_log (by norm_num) (by norm_num)
    rw [Real.log_pow] at h1; push_cast at h1; linarith
  · have h2 : Real.log (8200 : ℝ) ≤ Real.log (2 ^ 6 * 3 ^ 3 * 5 : ℝ) :=
      Real.log_le_log (by norm_num) (by norm_num)
    rw [Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow] at h2; push_cast at h2; linarith

private lemma pi_hi_2500 {N : ℕ} (hN : 2500 ≤ N) :
    (Nat.primeCounting N : ℝ) ≤ (1.106 : ℝ) * N / Real.log N + 2.15 * N / Real.log N ^ 2 :=
  pi_hi_two_of_base (N0 := 2500) (L_lo := 7.8236) (L_hi := 7.8242) (by norm_num) hN
    log_2500_bounds.1.le log_2500_bounds.2.le (by norm_num) (by norm_num)

private lemma pi_hi_8200 {N : ℕ} (hN : 8200 ≤ N) :
    (Nat.primeCounting N : ℝ) ≤ (1.106 : ℝ) * N / Real.log N + 1.94 * N / Real.log N ^ 2 :=
  pi_hi_two_of_base (N0 := 8200) (L_lo := 9.010) (L_hi := 9.065) (by norm_num) hN
    log_8200_bounds.1.le log_8200_bounds.2.le (by norm_num) (by norm_num)

private lemma pi_lo_2000 {N : ℕ} (hN : 2000 ≤ N) :
    ((0.9212 : ℝ) * N - 2.5 * Real.log N -
      1.106 * (Real.sqrt N + 2 * (N : ℝ) ^ ((1 : ℝ) / 3)) - 0.5 * Real.log N ^ 2) / Real.log N +
      0.855 * G_fn N ≤ (Nat.primeCounting N : ℝ) := by
  have habel := abel_sum (x0 := 2000) (N := N) (by norm_num) hN
  rw [pi_2000] at habel
  have hthN := theta_ge_analytic (show 30 ≤ N by omega)
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hthN_div := div_le_div_of_nonneg_right hthN hlogN.le
  have hsum : 0.855 * (G_fn N - G_fn 2000) ≤
      ∑ k ∈ Ico 2000 N, θ k * (1 / Real.log k - 1 / Real.log (k + 1 : ℕ)) := by
    have htele := sum_Ico_telescoping (fun k : ℕ => G_fn k) hN
    calc 0.855 * (G_fn N - G_fn 2000)
        = ∑ k ∈ Ico 2000 N, 0.855 * (G_fn (k + 1 : ℕ) - G_fn k) := by rw [← mul_sum, htele]; norm_num
      _ ≤ ∑ k ∈ Ico 2000 N, (0.855 * (k : ℝ)) * (1 / Real.log k - 1 / Real.log (k + 1 : ℕ)) := by
          refine sum_le_sum fun k hk => ?_
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (G_step (mem_Ico.mp hk).1) (by norm_num)
      _ ≤ ∑ k ∈ Ico 2000 N, θ k * (1 / Real.log k - 1 / Real.log (k + 1 : ℕ)) := by
          refine sum_le_sum fun k hk => ?_
          have hk2000 : 2000 ≤ k := (mem_Ico.mp hk).1
          have hk_r : (2000 : ℝ) ≤ k := by exact_mod_cast hk2000
          have hk0 : (0 : ℝ) < k := by linarith
          have hthk := theta_ge_analytic (show 30 ≤ k by omega)
          -- Bound each negative term / k using antitoneOn at 2000:
          have h1 : Real.log (k : ℝ) / k ≤ Real.log 2000 / 2000 := by
            have hanti := antitoneOn_log_pow_div_rpow 1 1 zero_lt_one (by norm_num : (1 : ℝ) < 2000)
              (by norm_num; linarith [log_2000_bounds.1])
            simpa only [pow_one, rpow_one] using hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hk_r) hk_r
          have h2 : Real.log (k : ℝ) ^ 2 / k ≤ Real.log 2000 ^ 2 / 2000 :=
            log_sq_div_le (x0 := 2000) (by norm_num) hk_r
          have hsqrt : (44.7 : ℝ) ≤ Real.sqrt k := by
            rw [Real.le_sqrt (by norm_num) hk0.le]; linarith
          have hr23 : (158 : ℝ) ≤ (k : ℝ) ^ ((2 : ℝ) / 3) := by
            have hcube : (158 : ℝ) ^ 3 ≤ (k : ℝ) ^ 2 := by nlinarith
            have hpow := Real.rpow_le_rpow (by positivity) hcube (by norm_num : (0 : ℝ) ≤ 1 / 3)
            have hl : ((158 : ℝ) ^ 3) ^ ((1 : ℝ) / 3) = 158 := by
              rw [← Real.rpow_natCast (158 : ℝ) 3, ← Real.rpow_mul (by norm_num)]; norm_num
            have hr : ((k : ℝ) ^ 2) ^ ((1 : ℝ) / 3) = (k : ℝ) ^ ((2 : ℝ) / 3) := by
              rw [← Real.rpow_natCast (k : ℝ) 2, ← Real.rpow_mul hk0.le]; norm_num
            linarith
          have h13 : (k : ℝ) ^ ((1 : ℝ) / 3) * (k : ℝ) ^ ((2 : ℝ) / 3) = k := by
            rw [← Real.rpow_add hk0]; norm_num
          have hsqrt_le : Real.sqrt k ≤ (k : ℝ) / 44.7 := by
            rw [le_div_iff₀ (by norm_num)]
            have hsq : Real.sqrt k * Real.sqrt k = k := Real.mul_self_sqrt hk0.le
            nlinarith [Real.sqrt_nonneg (k : ℝ)]
          have hcbrt_le : (k : ℝ) ^ ((1 : ℝ) / 3) ≤ (k : ℝ) / 158 := by
            rw [le_div_iff₀ (by norm_num)]
            nlinarith [Real.rpow_nonneg hk0.le ((1 : ℝ) / 3)]
          have hl2000 := log_2000_bounds.2
          have hlog_le : Real.log (k : ℝ) ≤ (7.6010 / 2000) * k := by
            have := mul_le_mul_of_nonneg_right h1 hk0.le
            rw [div_mul_cancel₀ _ hk0.ne'] at this
            nlinarith
          have hlogsq_le : Real.log (k : ℝ) ^ 2 ≤ (7.6010 ^ 2 / 2000) * k := by
            have := mul_le_mul_of_nonneg_right h2 hk0.le
            rw [div_mul_cancel₀ _ hk0.ne'] at this
            have hsq2 : Real.log (2000 : ℝ) ^ 2 ≤ 7.6010 ^ 2 := by nlinarith [log_2000_bounds.1]
            have : Real.log (2000 : ℝ) ^ 2 / 2000 * k ≤ 7.6010 ^ 2 / 2000 * k :=
              mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hsq2 (by norm_num)) hk0.le
            linarith
          have hthk_lo : 0.855 * (k : ℝ) ≤ θ k := by
            norm_num at hsqrt_le hcbrt_le hlog_le hlogsq_le
            linarith
          have hdiff_nn : 0 ≤ 1 / Real.log k - 1 / Real.log (k + 1 : ℕ) := by
            have hlk : 0 < Real.log (k : ℝ) := Real.log_pos (by linarith)
            have hle : Real.log (k : ℝ) ≤ Real.log (k + 1 : ℕ) :=
              Real.log_le_log hk0 (by push_cast; linarith)
            exact sub_nonneg.mpr (one_div_le_one_div_of_le hlk hle)
          exact mul_le_mul_of_nonneg_right hthk_lo hdiff_nn
  have hconst : 0 ≤ (303 : ℝ) - θ 2000 / Real.log 2000 - 0.855 * G_fn 2000 := by
    have h2000 := theta_2000_le
    have h2h := log_two_hi
    have ⟨hl1, _⟩ := log_2000_bounds
    have hd1 : θ 2000 / Real.log 2000 ≤ 2980 * (0.693148 : ℝ) / 7.6006 := by
      calc θ 2000 / Real.log 2000
          ≤ (2980 * Real.log 2) / Real.log 2000 := div_le_div_of_nonneg_right h2000 (by linarith)
        _ ≤ (2980 * 0.693148) / Real.log 2000 := div_le_div_of_nonneg_right (by linarith) (by linarith)
        _ ≤ (2980 * 0.693148) / 7.6006 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hl1.le
    have hG : G_fn 2000 ≤ (2000 : ℝ) / 7.6006 ^ 2 := by
      unfold G_fn
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
    norm_num at hd1 hG
    linarith
  simp only [Nat.cast_ofNat] at habel
  linarith

private lemma pi_lo_two_of_base {N0 N : ℕ} {L_hi s_lo r23_lo B : ℝ}
    (h2000 : 2000 ≤ N0) (hN : N0 ≤ N)
    (hLhi : Real.log N0 ≤ L_hi)
    (hs : s_lo ≤ Real.sqrt N0) (hs_pos : 0 < s_lo)
    (hr : r23_lo ≤ (N0 : ℝ) ^ ((2 : ℝ) / 3)) (hr_pos : 0 < r23_lo)
    (hB : B ≤ 0.855 - (2.5 * L_hi ^ 2 / (N0 : ℝ) + 1.106 * (L_hi / s_lo + 2 * L_hi / r23_lo) +
      0.5 * L_hi ^ 3 / (N0 : ℝ))) :
    (0.9212 : ℝ) * N / Real.log N + B * N / Real.log N ^ 2 ≤ (Nat.primeCounting N : ℝ) := by
  have hlo := pi_lo_2000 (le_trans h2000 hN)
  have hN0_r : (409 : ℝ) ≤ N0 := by exact_mod_cast (show 409 ≤ N0 by omega)
  have hNN0 : (N0 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hN0pos : (0 : ℝ) < N0 := by linarith
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  have hlogN0_nn : 0 ≤ Real.log (N0 : ℝ) := Real.log_nonneg (by linarith)
  have hsq : Real.log (N : ℝ) ^ 2 / N ≤ L_hi ^ 2 / (N0 : ℝ) := by
    have h1 := log_sq_div_le hN0_r hNN0
    have h2 : Real.log (N0 : ℝ) ^ 2 ≤ L_hi ^ 2 := pow_le_pow_left₀ hlogN0_nn hLhi 2
    exact le_trans h1 (div_le_div_of_nonneg_right h2 hN0pos.le)
  have hcb : Real.log (N : ℝ) ^ 3 / N ≤ L_hi ^ 3 / (N0 : ℝ) := by
    have h1 := log_cube_div_le hN0_r hNN0
    have h2 : Real.log (N0 : ℝ) ^ 3 ≤ L_hi ^ 3 := pow_le_pow_left₀ hlogN0_nn hLhi 3
    exact le_trans h1 (div_le_div_of_nonneg_right h2 hN0pos.le)
  have hsqrt : Real.log (N : ℝ) / Real.sqrt N ≤ L_hi / s_lo := by
    have h1 := log_div_sqrt_le hN0_r hNN0
    have h2 : Real.log (N0 : ℝ) / Real.sqrt N0 ≤ L_hi / s_lo :=
      le_trans (div_le_div_of_nonneg_right hLhi (Real.sqrt_nonneg _))
        (div_le_div_of_nonneg_left (by linarith) hs_pos hs)
    exact le_trans h1 h2
  have hr23 : Real.log (N : ℝ) / (N : ℝ) ^ ((2 : ℝ) / 3) ≤ L_hi / r23_lo := by
    have h1 := log_div_rpow23_le hN0_r hNN0
    have h2 : Real.log (N0 : ℝ) / (N0 : ℝ) ^ ((2 : ℝ) / 3) ≤ L_hi / r23_lo :=
      le_trans (div_le_div_of_nonneg_right hLhi (Real.rpow_nonneg hN0pos.le _))
        (div_le_div_of_nonneg_left (by linarith) hr_pos hr)
    exact le_trans h1 h2
  have h13 : (N : ℝ) ^ ((1 : ℝ) / 3) * (N : ℝ) ^ ((2 : ℝ) / 3) = N := by
    rw [← Real.rpow_add hNpos]; norm_num
  have hsq_m : Real.log (N : ℝ) ^ 2 ≤ (L_hi ^ 2 / N0) * N := by
    have := mul_le_mul_of_nonneg_right hsq hNpos.le
    rwa [div_mul_cancel₀ _ hNpos.ne'] at this
  have hcb_m : Real.log (N : ℝ) ^ 3 ≤ (L_hi ^ 3 / N0) * N := by
    have := mul_le_mul_of_nonneg_right hcb hNpos.le
    rwa [div_mul_cancel₀ _ hNpos.ne'] at this
  have hsqrt_m : Real.sqrt N * Real.log N ≤ (L_hi / s_lo) * N := by
    have hsp : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNpos
    have := mul_le_mul_of_nonneg_right hsqrt hNpos.le
    have hrew : Real.log N / Real.sqrt N * N = Real.sqrt N * Real.log N := by
      have hss : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hNpos.le
      field_simp [hsp.ne']; nlinarith
    linarith
  have hr23_m : (N : ℝ) ^ ((1 : ℝ) / 3) * Real.log N ≤ (L_hi / r23_lo) * N := by
    have hrp : 0 < (N : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hNpos _
    have := mul_le_mul_of_nonneg_right hr23 hNpos.le
    have hrew : Real.log N / (N : ℝ) ^ ((2 : ℝ) / 3) * N = (N : ℝ) ^ ((1 : ℝ) / 3) * Real.log N := by
      field_simp [hrp.ne']; nlinarith
    linarith
  -- Multiply both sides by log N ^ 2 to clear denominators cleanly!
  have hgoal_mul : (0.9212 : ℝ) * N * Real.log N + B * N ≤
      ((0.9212 : ℝ) * N - 2.5 * Real.log N -
        1.106 * (Real.sqrt N + 2 * (N : ℝ) ^ ((1 : ℝ) / 3)) - 0.5 * Real.log N ^ 2) * Real.log N +
      0.855 * N := by
    have hBmul := mul_le_mul_of_nonneg_right hB hNpos.le
    have he1 : (2.5 * L_hi ^ 2 / (N0 : ℝ)) * (N : ℝ) = 2.5 * (L_hi ^ 2 / (N0 : ℝ) * N) := by ring
    have he2 : (0.5 * L_hi ^ 3 / (N0 : ℝ)) * (N : ℝ) = 0.5 * (L_hi ^ 3 / (N0 : ℝ) * N) := by ring
    have he3 : (1.106 * (L_hi / s_lo + 2 * L_hi / r23_lo)) * (N : ℝ) =
        1.106 * (L_hi / s_lo * N) + 1.106 * 2 * (L_hi / r23_lo * N) := by ring
    have he4 : (0.855 - (2.5 * L_hi ^ 2 / (N0 : ℝ) + 1.106 * (L_hi / s_lo + 2 * L_hi / r23_lo) +
        0.5 * L_hi ^ 3 / (N0 : ℝ))) * (N : ℝ) =
        0.855 * N - 2.5 * (L_hi ^ 2 / (N0 : ℝ) * N) -
          (1.106 * (L_hi / s_lo * N) + 1.106 * 2 * (L_hi / r23_lo * N)) -
          0.5 * (L_hi ^ 3 / (N0 : ℝ) * N) := by ring
    linarith
  have hdiv := div_le_div_of_nonneg_right hgoal_mul (sq_nonneg (Real.log (N : ℝ)))
  have hL : ((0.9212 : ℝ) * N * Real.log N + B * N) / Real.log N ^ 2 =
      0.9212 * N / Real.log N + B * N / Real.log N ^ 2 := by
    field_simp [hlogN_pos.ne']
  have hR : (((0.9212 : ℝ) * N - 2.5 * Real.log N -
        1.106 * (Real.sqrt N + 2 * (N : ℝ) ^ ((1 : ℝ) / 3)) - 0.5 * Real.log N ^ 2) * Real.log N +
      0.855 * N) / Real.log N ^ 2 =
      ((0.9212 : ℝ) * N - 2.5 * Real.log N -
        1.106 * (Real.sqrt N + 2 * (N : ℝ) ^ ((1 : ℝ) / 3)) - 0.5 * Real.log N ^ 2) / Real.log N +
      0.855 * G_fn N := by
    unfold G_fn; field_simp [hlogN_pos.ne']
  rw [hL, hR] at hdiv
  exact le_trans hdiv hlo

private lemma pi_lo_two {N : ℕ} (hN : 2000 ≤ N) :
    (0.9212 : ℝ) * N / Real.log N + 0.37 * N / Real.log N ^ 2 ≤ (Nat.primeCounting N : ℝ) := by
  have hs : (44.7 : ℝ) ≤ Real.sqrt (2000 : ℕ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; norm_num
  have hr : (158 : ℝ) ≤ ((2000 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) := by
    have h1 : ((158 : ℝ) ^ 3) ^ ((1 : ℝ) / 3) ≤ (((2000 : ℕ) : ℝ) ^ 2) ^ ((1 : ℝ) / 3) :=
      Real.rpow_le_rpow (by positivity) (by norm_num) (by norm_num)
    rw [← Real.rpow_natCast (158 : ℝ) 3, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast ((2000 : ℕ) : ℝ) 2, ← Real.rpow_mul (by positivity)] at h1
    norm_num at h1 ⊢; exact h1
  exact pi_lo_two_of_base (N0 := 2000) (L_hi := 7.6010) (s_lo := 44.7) (r23_lo := 158) (B := 0.37)
    le_rfl hN log_2000_bounds.2.le hs (by norm_num) hr (by norm_num) (by norm_num)

private lemma pi_lo_single {N : ℕ} (hN : 2000 ≤ N) :
    (0.9212 : ℝ) * N / Real.log N ≤ (Nat.primeCounting N : ℝ) := by
  have h := pi_lo_two hN
  have : (0 : ℝ) ≤ 0.37 * N / Real.log N ^ 2 := by positivity
  linarith

private lemma pi_lo_17500 {N : ℕ} (hN : 17500 ≤ N) :
    (0.9212 : ℝ) * N / Real.log N + 0.70 * N / Real.log N ^ 2 ≤ (Nat.primeCounting N : ℝ) := by
  have hL : Real.log (17500 : ℕ) ≤ 9.799 := by
    have h2h := log_two_hi; have ⟨_, h3h⟩ := log_three_bounds; have ⟨_, h5h⟩ := log_five_bounds
    have h1 : Real.log ((17500 : ℕ) : ℝ) ≤ Real.log (2 ^ 4 * 3 ^ 2 * 5 ^ 3 : ℝ) :=
      Real.log_le_log (by norm_num) (by norm_num)
    rw [Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow, Real.log_pow] at h1; push_cast at h1; linarith
  have hs : (132 : ℝ) ≤ Real.sqrt (17500 : ℕ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; norm_num
  have hr : (674 : ℝ) ≤ ((17500 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) := by
    have h1 : ((674 : ℝ) ^ 3) ^ ((1 : ℝ) / 3) ≤ (((17500 : ℕ) : ℝ) ^ 2) ^ ((1 : ℝ) / 3) :=
      Real.rpow_le_rpow (by positivity) (by norm_num) (by norm_num)
    rw [← Real.rpow_natCast (674 : ℝ) 3, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast ((17500 : ℕ) : ℝ) 2, ← Real.rpow_mul (by positivity)] at h1
    norm_num at h1 ⊢; exact h1
  exact pi_lo_two_of_base (N0 := 17500) (L_hi := 9.799) (s_lo := 132) (r23_lo := 674) (B := 0.70)
    (by norm_num) hN hL hs (by norm_num) hr (by norm_num) (by norm_num)

private lemma pi_lo_24600 {N : ℕ} (hN : 24600 ≤ N) :
    (0.9212 : ℝ) * N / Real.log N + 0.72 * N / Real.log N ^ 2 ≤ (Nat.primeCounting N : ℝ) := by
  have hL : Real.log (24600 : ℕ) ≤ 10.127 := by
    have h2h := log_two_hi; have ⟨_, h5h⟩ := log_five_bounds
    have h1 : Real.log ((24600 : ℕ) : ℝ) ≤ Real.log (2 ^ 3 * 5 ^ 5 : ℝ) :=
      Real.log_le_log (by norm_num) (by norm_num)
    rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow] at h1
    push_cast at h1; linarith
  have hs : (156 : ℝ) ≤ Real.sqrt (24600 : ℕ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; norm_num
  have hr : (845 : ℝ) ≤ ((24600 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) := by
    have h1 : ((845 : ℝ) ^ 3) ^ ((1 : ℝ) / 3) ≤ (((24600 : ℕ) : ℝ) ^ 2) ^ ((1 : ℝ) / 3) :=
      Real.rpow_le_rpow (by positivity) (by norm_num) (by norm_num)
    rw [← Real.rpow_natCast (845 : ℝ) 3, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast ((24600 : ℕ) : ℝ) 2, ← Real.rpow_mul (by positivity)] at h1
    norm_num at h1 ⊢; exact h1
  exact pi_lo_two_of_base (N0 := 24600) (L_hi := 10.127) (s_lo := 156) (r23_lo := 845) (B := 0.72)
    (by norm_num) hN hL hs (by norm_num) hr (by norm_num) (by norm_num)

/-! ### Section 5: Complete case analysis and main theorem -/

private lemma rowMin_le_of_witness {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    OMA.S_oeis_a294508.rowMin n ≤ (OMA.S_oeis_a294508.f n m : WithTop ℤ) :=
  Finset.min_le (Finset.mem_image.mpr ⟨m, Finset.mem_Icc.mpr ⟨hm1, hmn⟩, rfl⟩)

private lemma goal_of_witness {n m M : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n)
    (h : OMA.S_oeis_a294508.f n m ≤ OMA.S_oeis_a294508.f n M) :
    OMA.S_oeis_a294508.rowMin n ≤ (OMA.S_oeis_a294508.f n M : WithTop ℤ) :=
  le_trans (rowMin_le_of_witness hm1 hmn) (WithTop.coe_le_coe.mpr h)

private lemma goal_of_m1 {n M : ℕ} (hn : 1 ≤ n)
    (h : Nat.primeCounting n * (Nat.primeCounting M + 1) ≤ Nat.primeCounting (n * M)) :
    OMA.S_oeis_a294508.rowMin n ≤ (OMA.S_oeis_a294508.f n M : WithTop ℤ) := by
  refine goal_of_witness (m := 1) le_rfl hn ?_
  unfold OMA.S_oeis_a294508.f
  have hp1 : Nat.primeCounting 1 = 0 := by decide
  rw [mul_one, hp1]
  simp only [Nat.cast_zero, mul_zero, sub_zero]
  have hz : (Nat.primeCounting n : ℤ) * ((Nat.primeCounting M : ℤ) + 1) ≤
      (Nat.primeCounting (n * M) : ℤ) := by exact_mod_cast h
  linarith

private lemma goal_of_m1_real {n M : ℕ} (hn : 1 ≤ n)
    (h : (Nat.primeCounting n : ℝ) * ((Nat.primeCounting M : ℝ) + 1) ≤
      (Nat.primeCounting (n * M) : ℝ)) :
    OMA.S_oeis_a294508.rowMin n ≤ (OMA.S_oeis_a294508.f n M : WithTop ℤ) := by
  apply goal_of_m1 hn
  exact_mod_cast h

private lemma goal_of_rmin_real {n m M : ℕ} {r : ℤ} (hm1 : 1 ≤ m) (hmn : m ≤ n)
    (hr : OMA.S_oeis_a294508.f n m ≤ r)
    (h : (Nat.primeCounting n : ℝ) * (Nat.primeCounting M : ℝ) + (r : ℝ) ≤
      (Nat.primeCounting (n * M) : ℝ)) :
    OMA.S_oeis_a294508.rowMin n ≤ (OMA.S_oeis_a294508.f n M : WithTop ℤ) := by
  refine goal_of_witness hm1 hmn ?_
  have hz : (Nat.primeCounting n : ℤ) * (Nat.primeCounting M : ℤ) + r ≤
      (Nat.primeCounting (n * M) : ℤ) := by exact_mod_cast h
  unfold OMA.S_oeis_a294508.f at hr ⊢
  linarith

/-! #### Case A & B: `n = 1` and `n = 2` -/

private lemma case_n1 {M : ℕ} :
    OMA.S_oeis_a294508.rowMin 1 ≤ (OMA.S_oeis_a294508.f 1 M : WithTop ℤ) := by
  apply goal_of_m1 le_rfl
  have hp1 : Nat.primeCounting 1 = 0 := by decide
  simp [hp1]

private lemma case_n2 {M : ℕ} (hM : 2 < M) :
    OMA.S_oeis_a294508.rowMin 2 ≤ (OMA.S_oeis_a294508.f 2 M : WithTop ℤ) := by
  apply goal_of_m1 (by norm_num)
  have hp2 : Nat.primeCounting 2 = 1 := by decide
  rw [hp2, one_mul]
  obtain ⟨p, hp, hMp, hp2M⟩ := Nat.exists_prime_lt_and_le_two_mul M (by omega)
  simp only [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  have hss : (range (M + 1)).filter Nat.Prime ⊂ (range (2 * M + 1)).filter Nat.Prime := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun x hx => ?_, fun heq => ?_⟩
    · simp only [mem_filter, mem_range] at hx ⊢
      exact ⟨by omega, hx.2⟩
    · have hmem : p ∈ (range (2 * M + 1)).filter Nat.Prime := by
        simp only [mem_filter, mem_range]; exact ⟨by omega, hp⟩
      rw [← heq, mem_filter, mem_range] at hmem
      omega
  exact Finset.card_lt_card hss

/-! #### Case C: `409 ≤ n < M` -/

private lemma case_ge409 {n M : ℕ} (hn : 409 ≤ n) (hM : n < M) :
    OMA.S_oeis_a294508.rowMin n ≤ (OMA.S_oeis_a294508.f n M : WithTop ℤ) := by
  apply goal_of_m1_real (by omega)
  have hpin := pi_hi_single hn
  have hpiM := pi_hi_single (show 409 ≤ M by omega)
  have hpinM := pi_lo_single (show 2000 ≤ n * M by nlinarith)
  have hln6 : (6 : ℝ) ≤ Real.log n := calc
    (6 : ℝ) ≤ Real.log 409 := by linarith [log_409_bounds.1]
    _ ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have hlM6 : (6 : ℝ) ≤ Real.log M := calc
    (6 : ℝ) ≤ Real.log 409 := by linarith [log_409_bounds.1]
    _ ≤ Real.log M := Real.log_le_log (by norm_num) (by exact_mod_cast (show 409 ≤ M by omega))
  have hln_pos : 0 < Real.log (n : ℝ) := by linarith
  have hlM_pos : 0 < Real.log (M : ℝ) := by linarith
  have hlog_mul : Real.log ((n * M : ℕ) : ℝ) = Real.log n + Real.log M := by
    rw [Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega))]
  rw [hlog_mul, Nat.cast_mul] at hpinM
  have hprod : (Nat.primeCounting n : ℝ) * ((Nat.primeCounting M : ℝ) + 1) ≤
      (1.59 * n / Real.log n) * (1.59 * M / Real.log M) := by
    have h1 : (Nat.primeCounting n : ℝ) ≤ 1.59 * n / Real.log n := by linarith
    exact mul_le_mul h1 hpiM (by positivity) (by positivity)
  have hkey : (1.59 : ℝ) ^ 2 * (Real.log n + Real.log M) ≤ 0.9212 * Real.log n * Real.log M := by
    nlinarith
  have hcmp : (1.59 * (n : ℝ) / Real.log n) * (1.59 * M / Real.log M) ≤
      0.9212 * ((n : ℝ) * M) / (Real.log n + Real.log M) := by
    rw [_root_.div_mul_div_comm, div_le_div_iff₀ (mul_pos hln_pos hlM_pos) (by linarith)]
    have hnM0 : (0 : ℝ) ≤ (n : ℝ) * M := by positivity
    nlinarith
  exact le_trans hprod (le_trans hcmp hpinM)

/-! #### Single-pass O(N) binary-tree sweep for 1-D checks up to 511 -/

private def sweepPiPow2 (p : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → Bool × ℕ
  | 0, lo, acc =>
    let acc' := if fastPrime lo then acc + 1 else acc
    (p lo acc', acc')
  | d + 1, lo, acc =>
    let r1 := sweepPiPow2 p d lo acc
    let r2 := sweepPiPow2 p d (lo + 2 ^ d) r1.2
    (r1.1 && r2.1, r2.2)

private lemma sweepPiPow2_spec (p : ℕ → ℕ → Bool) : ∀ d lo acc : ℕ, lo + 2 ^ d ≤ 22201 →
    (sweepPiPow2 p d lo acc).2 = acc + ((Ico lo (lo + 2 ^ d)).filter Nat.Prime).card ∧
    ((sweepPiPow2 p d lo acc).1 = true →
      ∀ x, lo ≤ x → x < lo + 2 ^ d →
        p x (acc + ((Ico lo (x + 1)).filter Nat.Prime).card) = true)
  | 0, lo, acc, hle => by
    simp only [sweepPiPow2, pow_zero]
    have h1 : Ico lo (lo + 1) = {lo} := by ext x; simp
    constructor
    · rw [h1, filter_singleton]
      by_cases hp : Nat.Prime lo
      · have hf : fastPrime lo = true := (fastPrime_iff (by omega)).mpr hp
        simp [hf, hp]
      · have hf : fastPrime lo = false := by
          cases h : fastPrime lo
          · rfl
          · exact absurd ((fastPrime_iff (by omega)).mp h) hp
        simp [hf, hp]
    · intro h x hx1 hx2
      have hxeq : x = lo := by omega
      subst hxeq
      rw [h1, filter_singleton]
      by_cases hp : Nat.Prime x
      · have hf : fastPrime x = true := (fastPrime_iff (by omega)).mpr hp
        simpa [hf, hp] using h
      · have hf : fastPrime x = false := by
          cases hf0 : fastPrime x
          · rfl
          · exact absurd ((fastPrime_iff (by omega)).mp hf0) hp
        simpa [hf, hp] using h
  | d + 1, lo, acc, hle => by
    simp only [sweepPiPow2]
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
    have hle' : lo + 2 ^ d + 2 ^ d ≤ 22201 := by linarith
    have ih1 := sweepPiPow2_spec p d lo acc (le_trans (Nat.le_add_right _ _) hle')
    have ih2 := sweepPiPow2_spec p d (lo + 2 ^ d) (sweepPiPow2 p d lo acc).2 hle'
    constructor
    · rw [ih2.1, ih1.1, add_assoc]
      congr 1
      rw [← card_union_of_disjoint]
      · congr 1; ext x; simp only [mem_union, mem_filter, mem_Ico]
        constructor
        · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩) <;> exact ⟨⟨by omega, by omega⟩, hp⟩
        · rintro ⟨⟨h1, h2⟩, hp⟩
          by_cases hx : x < lo + 2 ^ d
          · exact Or.inl ⟨⟨h1, hx⟩, hp⟩
          · exact Or.inr ⟨⟨by omega, by omega⟩, hp⟩
      · rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [mem_filter, mem_Ico] at hx1 hx2; omega
    · intro h x hx1 hx2
      simp only [Bool.and_eq_true] at h
      by_cases hx : x < lo + 2 ^ d
      · exact ih1.2 h.1 x hx1 hx
      · have h2 := ih2.2 h.2 x (by omega) (by omega)
        rw [ih1.1, add_assoc] at h2
        have hsplit : (Ico lo (x + 1)).filter Nat.Prime =
            (Ico lo (lo + 2 ^ d)).filter Nat.Prime ∪ (Ico (lo + 2 ^ d) (x + 1)).filter Nat.Prime := by
          ext y; simp only [mem_union, mem_filter, mem_Ico]
          constructor
          · rintro ⟨⟨h1, h2⟩, hp⟩
            by_cases hy : y < lo + 2 ^ d
            · exact Or.inl ⟨⟨h1, hy⟩, hp⟩
            · exact Or.inr ⟨⟨by omega, h2⟩, hp⟩
          · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩) <;> exact ⟨⟨by omega, by omega⟩, hp⟩
        rw [hsplit, card_union_of_disjoint]
        · exact h2
        · rw [Finset.disjoint_left]; intro y hy1 hy2; simp only [mem_filter, mem_Ico] at hy1 hy2; omega

private lemma sweepPi512_spec (p : ℕ → ℕ → Bool)
    (h : (sweepPiPow2 p 9 0 0).1 = true) {x : ℕ} (hx : x < 512) :
    p x (Nat.primeCounting x) = true := by
  have h1 := (sweepPiPow2_spec p 9 0 0 (by norm_num)).2 h x (Nat.zero_le x) (by omega)
  simp only [zero_add] at h1
  convert h1 using 2
  simp only [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  congr 1; ext y; simp

/-! #### Case D: `25 ≤ n ≤ 408` and `409 ≤ M` -/

private def logHi408 (n : ℕ) : ℕ :=
  if n ≤ 32 then 347
  else if n ≤ 48 then 388
  else if n ≤ 64 then 416
  else if n ≤ 128 then 486
  else if n ≤ 256 then 555
  else 624

private lemma log_le_logHi408 {n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ 408) :
    Real.log n ≤ (logHi408 n : ℝ) / 100 := by
  have h2h := log_two_hi
  have ⟨_, h3h⟩ := log_three_bounds
  have hn0 : (0 : ℝ) < n := by positivity
  unfold logHi408
  split_ifs with h1 h2 h3 h4 h5
  · have h : Real.log (n : ℝ) ≤ Real.log (2 ^ 5 : ℝ) := Real.log_le_log hn0 (by exact_mod_cast h1)
    rw [Real.log_pow] at h; push_cast at h ⊢; linarith
  · have h : Real.log (n : ℝ) ≤ Real.log (3 * 2 ^ 4 : ℝ) := Real.log_le_log hn0 (by exact_mod_cast h2)
    rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow] at h; push_cast at h ⊢; linarith
  · have h : Real.log (n : ℝ) ≤ Real.log (2 ^ 6 : ℝ) := Real.log_le_log hn0 (by exact_mod_cast h3)
    rw [Real.log_pow] at h; push_cast at h ⊢; linarith
  · have h : Real.log (n : ℝ) ≤ Real.log (2 ^ 7 : ℝ) := Real.log_le_log hn0 (by exact_mod_cast h4)
    rw [Real.log_pow] at h; push_cast at h ⊢; linarith
  · have h : Real.log (n : ℝ) ≤ Real.log (2 ^ 8 : ℝ) := Real.log_le_log hn0 (by exact_mod_cast h5)
    rw [Real.log_pow] at h; push_cast at h ⊢; linarith
  · have h : Real.log (n : ℝ) ≤ Real.log (2 ^ 9 : ℝ) :=
      Real.log_le_log hn0 (by exact_mod_cast (show n ≤ 512 by omega))
    rw [Real.log_pow] at h; push_cast at h ⊢; linarith

private def logHiG (x : ℕ) : ℕ :=
  if x ≤ 45 then 3807
  else if x ≤ 48 then 3872
  else if x ≤ 54 then 3990
  else if x ≤ 64 then 4159
  else if x ≤ 75 then 4318
  else if x ≤ 80 then 4383
  else if x ≤ 96 then 4565
  else if x ≤ 128 then 4853
  else if x ≤ 150 then 5011
  else if x ≤ 160 then 5076
  else if x ≤ 192 then 5258
  else if x ≤ 256 then 5546
  else if x ≤ 300 then 5704
  else if x ≤ 320 then 5769
  else if x ≤ 384 then 5951
  else 6020

private def logLoG (x : ℕ) : ℕ :=
  if 384 ≤ x then 5950
  else if 320 ≤ x then 5768
  else if 300 ≤ x then 5703
  else if 256 ≤ x then 5545
  else if 192 ≤ x then 5257
  else if 160 ≤ x then 5075
  else if 150 ≤ x then 5010
  else if 128 ≤ x then 4852
  else if 96 ≤ x then 4564
  else if 80 ≤ x then 4381
  else if 75 ≤ x then 4317
  else if 64 ≤ x then 4158
  else if 54 ≤ x then 3988
  else if 48 ≤ x then 3871
  else 3806

private def logHi44 (n : ℕ) : ℕ :=
  if n ≤ 8 then 2080
  else if n ≤ 10 then 2303
  else if n ≤ 12 then 2485
  else if n ≤ 15 then 2709
  else if n ≤ 16 then 2773
  else if n ≤ 20 then 2996
  else if n ≤ 24 then 3179
  else if n ≤ 32 then 3466
  else 3872

private def check1DAll (n pn : ℕ) : Bool :=
  (if n < 25 || 408 < n then true else decide (pn * (600 + logHi408 n) ≤ 347 * n)) &&
  (if n < 45 || 408 < n then true else decide ((pn + 1) * logHiG n ≤ 1340 * n)) &&
  (if n < 8 || 44 < n then true else
    let Mlo := (2000 + n - 1) / n
    let lh := logHi44 n
    let ll := logLoG Mlo
    decide (1340 * pn * (lh + ll) ≤ 956 * n * ll))

private lemma check1DAll_ok : (sweepPiPow2 check1DAll 9 0 0).1 = true := by decide

private lemma case_25_408_ge409 {n M : ℕ} (hn25 : 25 ≤ n) (hn408 : n ≤ 408) (hM : 409 ≤ M) :
    OMA.S_oeis_a294508.rowMin n ≤ (OMA.S_oeis_a294508.f n M : WithTop ℤ) := by
  apply goal_of_m1_real (by omega)
  have hpiM := pi_hi_single hM
  have hpinM := pi_lo_single (show 2000 ≤ n * M by nlinarith)
  have hdec := sweepPi512_spec check1DAll check1DAll_ok (show n < 512 by omega)
  unfold check1DAll at hdec
  simp only [Bool.and_eq_true] at hdec
  have hdec1 := hdec.1.1
  have hcond : (n < 25 || 408 < n) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  simp only [hcond, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hdec1
  have hdec_r : (Nat.primeCounting n : ℝ) * (600 + (logHi408 n : ℝ)) ≤ 347 * n := by
    exact_mod_cast hdec1
  have hln := log_le_logHi408 (by omega) hn408
  have hlM6 : (6 : ℝ) ≤ Real.log M := calc
    (6 : ℝ) ≤ Real.log 409 := by linarith [log_409_bounds.1]
    _ ≤ Real.log M := Real.log_le_log (by norm_num) (by exact_mod_cast hM)
  have hlM_pos : 0 < Real.log (M : ℝ) := by linarith
  have hln_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have hlog_mul : Real.log ((n * M : ℕ) : ℝ) = Real.log n + Real.log M := by
    rw [Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega))]
  rw [hlog_mul, Nat.cast_mul] at hpinM
  have hrat : (Nat.primeCounting n : ℝ) * 1.59 * (Real.log n + Real.log M) ≤
      0.9212 * n * Real.log M := by
    have h1 : (Nat.primeCounting n : ℝ) * (6 + Real.log n) ≤ 3.47 * n := by
      have : (Nat.primeCounting n : ℝ) * (6 + Real.log n) ≤
          (Nat.primeCounting n : ℝ) * (6 + (logHi408 n : ℝ) / 100) := by
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    have h2 : (Real.log n + Real.log M) ≤ (1 + Real.log n / 6) * Real.log M := by nlinarith
    have h3 : (Nat.primeCounting n : ℝ) * (Real.log n + Real.log M) ≤
        (Nat.primeCounting n : ℝ) * ((1 + Real.log n / 6) * Real.log M) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have h4 : (Nat.primeCounting n : ℝ) * ((1 + Real.log n / 6) * Real.log M) =
        ((Nat.primeCounting n : ℝ) * (6 + Real.log n)) * (Real.log M / 6) := by ring
    have h5 : ((Nat.primeCounting n : ℝ) * (6 + Real.log n)) * (Real.log M / 6) ≤
        (3.47 * n) * (Real.log M / 6) := mul_le_mul_of_nonneg_right h1 (by positivity)
    nlinarith
  have hstep1 : (Nat.primeCounting n : ℝ) * ((Nat.primeCounting M : ℝ) + 1) ≤
      (Nat.primeCounting n : ℝ) * (1.59 * M / Real.log M) :=
    mul_le_mul_of_nonneg_left hpiM (by positivity)
  have hstep2 : (Nat.primeCounting n : ℝ) * (1.59 * M / Real.log M) ≤
      0.9212 * ((n : ℝ) * M) / (Real.log n + Real.log M) := by
    rw [mul_div_assoc', div_le_div_iff₀ hlM_pos (by linarith)]
    have hM0 : (0 : ℝ) ≤ M := by positivity
    nlinarith
  exact le_trans hstep1 (le_trans hstep2 hpinM)

/-! #### Case E: Universal cubic lemma for `3 ≤ n ≤ 24` (`n ≠ 5`) and `M ≥ M_0(n)` -/

private lemma cubic_two_term {n M p : ℕ} {r_add b_hi b_lo u0 a_hi : ℝ}
    (hn : 3 ≤ n) (hM : 409 ≤ M)
    (hp : Nat.primeCounting n = p)
    (ha : Real.log n ≤ a_hi) (hu0 : u0 ≤ Real.log M) (hu0_pos : 0 < u0) (ha_nn : 0 ≤ a_hi)
    (hb_lo_nn : 0 ≤ b_lo)
    (hhi : (Nat.primeCounting M : ℝ) + r_add ≤ 1.106 * M / Real.log M + b_hi * M / Real.log M ^ 2)
    (hlo : 0.9212 * ((n * M : ℕ) : ℝ) / Real.log (n * M : ℕ) +
      b_lo * ((n * M : ℕ) : ℝ) / Real.log (n * M : ℕ) ^ 2 ≤ (Nat.primeCounting (n * M) : ℝ))
    (hc3 : 0 ≤ 0.9212 * (n : ℝ) - 1.106 * (p : ℝ))
    (hc2 : 0 ≤ 3 * (0.9212 * (n : ℝ) - 1.106 * (p : ℝ)) * u0 +
      ((n : ℝ) * (0.9212 * a_hi + b_lo) - (p : ℝ) * (2 * 1.106 * a_hi + b_hi)))
    (hc1 : 0 ≤ 3 * (0.9212 * (n : ℝ) - 1.106 * (p : ℝ)) * u0 ^ 2 +
      2 * ((n : ℝ) * (0.9212 * a_hi + b_lo) - (p : ℝ) * (2 * 1.106 * a_hi + b_hi)) * u0 -
      (p : ℝ) * (1.106 * a_hi ^ 2 + 2 * b_hi * a_hi))
    (hc0 : 0 ≤ ((0.9212 * (n : ℝ) - 1.106 * (p : ℝ)) * u0 ^ 3 +
      ((n : ℝ) * (0.9212 * a_hi + b_lo) - (p : ℝ) * (2 * 1.106 * a_hi + b_hi)) * u0 ^ 2 -
      (p : ℝ) * (1.106 * a_hi ^ 2 + 2 * b_hi * a_hi) * u0 -
      (p : ℝ) * b_hi * a_hi ^ 2)) :
    (Nat.primeCounting n : ℝ) * ((Nat.primeCounting M : ℝ) + r_add) ≤ (Nat.primeCounting (n * M) : ℝ) := by
  rw [hp]
  set u := Real.log (M : ℝ)
  set t := u - u0
  have ht : 0 ≤ t := by linarith
  have hu_pos : 0 < u := lt_of_lt_of_le hu0_pos hu0
  have hln_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have hlog_mul : Real.log ((n * M : ℕ) : ℝ) = Real.log n + u := by
    rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
  rw [hlog_mul, Nat.cast_mul] at hlo
  have hle_ua : Real.log n + u ≤ u + a_hi := by linarith
  have hua_pos : 0 < u + a_hi := by linarith
  have hlnu_pos : 0 < Real.log n + u := by linarith
  have hlo2 : 0.9212 * ((n : ℝ) * M) / (u + a_hi) + b_lo * ((n : ℝ) * M) / (u + a_hi) ^ 2 ≤
      (Nat.primeCounting (n * M) : ℝ) := by
    have h1 : 0.9212 * ((n : ℝ) * M) / (u + a_hi) ≤ 0.9212 * ((n : ℝ) * M) / (Real.log n + u) :=
      div_le_div_of_nonneg_left (by positivity) hlnu_pos hle_ua
    have h2 : b_lo * ((n : ℝ) * M) / (u + a_hi) ^ 2 ≤ b_lo * ((n : ℝ) * M) / (Real.log n + u) ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hlnu_pos) (pow_le_pow_left₀ hlnu_pos.le hle_ua 2)
    linarith
  have hpoly : (p : ℝ) * (1.106 * u + b_hi) * (u + a_hi) ^ 2 ≤
      (n : ℝ) * (0.9212 * (u + a_hi) + b_lo) * u ^ 2 := by
    have hexpand : (n : ℝ) * (0.9212 * (u + a_hi) + b_lo) * u ^ 2 -
        (p : ℝ) * (1.106 * u + b_hi) * (u + a_hi) ^ 2 =
        (0.9212 * (n : ℝ) - 1.106 * (p : ℝ)) * t ^ 3 +
        (3 * (0.9212 * (n : ℝ) - 1.106 * (p : ℝ)) * u0 +
          ((n : ℝ) * (0.9212 * a_hi + b_lo) - (p : ℝ) * (2 * 1.106 * a_hi + b_hi))) * t ^ 2 +
        (3 * (0.9212 * (n : ℝ) - 1.106 * (p : ℝ)) * u0 ^ 2 +
          2 * ((n : ℝ) * (0.9212 * a_hi + b_lo) - (p : ℝ) * (2 * 1.106 * a_hi + b_hi)) * u0 -
          (p : ℝ) * (1.106 * a_hi ^ 2 + 2 * b_hi * a_hi)) * t +
        ((0.9212 * (n : ℝ) - 1.106 * (p : ℝ)) * u0 ^ 3 +
          ((n : ℝ) * (0.9212 * a_hi + b_lo) - (p : ℝ) * (2 * 1.106 * a_hi + b_hi)) * u0 ^ 2 -
          (p : ℝ) * (1.106 * a_hi ^ 2 + 2 * b_hi * a_hi) * u0 -
          (p : ℝ) * b_hi * a_hi ^ 2) := by
      simp only [t]; ring
    have hnonneg : 0 ≤ (n : ℝ) * (0.9212 * (u + a_hi) + b_lo) * u ^ 2 -
        (p : ℝ) * (1.106 * u + b_hi) * (u + a_hi) ^ 2 := by
      rw [hexpand]; positivity
    linarith
  have hstep1 : (p : ℝ) * ((Nat.primeCounting M : ℝ) + r_add) ≤
      (p : ℝ) * (1.106 * M / u + b_hi * M / u ^ 2) :=
    mul_le_mul_of_nonneg_left hhi (by positivity)
  have hstep2 : (p : ℝ) * (1.106 * M / u + b_hi * M / u ^ 2) ≤
      0.9212 * ((n : ℝ) * M) / (u + a_hi) + b_lo * ((n : ℝ) * M) / (u + a_hi) ^ 2 := by
    have hL : (p : ℝ) * (1.106 * M / u + b_hi * M / u ^ 2) =
        (M : ℝ) * ((p : ℝ) * (1.106 * u + b_hi)) / u ^ 2 := by
      field_simp [hu_pos.ne']
    have hR : 0.9212 * ((n : ℝ) * M) / (u + a_hi) + b_lo * ((n : ℝ) * M) / (u + a_hi) ^ 2 =
        (M : ℝ) * ((n : ℝ) * (0.9212 * (u + a_hi) + b_lo)) / (u + a_hi) ^ 2 := by
      field_simp [hua_pos.ne']
    rw [hL, hR, div_le_div_iff₀ (sq_pos_of_pos hu_pos) (sq_pos_of_pos hua_pos)]
    have hM0 : (0 : ℝ) ≤ M := by positivity
    nlinarith
  exact le_trans hstep1 (le_trans hstep2 hlo2)

-- Smooth log helpers for Case E
private lemma log_le_of_pow_le_smooth {n k a b c : ℕ} {B : ℝ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hpow : n ^ k ≤ 2 ^ a * 3 ^ b * 5 ^ c)
    (hnum : (a : ℝ) * 0.693148 + (b : ℝ) * 1.09864 + (c : ℝ) * 1.60945 ≤ (k : ℝ) * B) :
    Real.log n ≤ B := by
  have h2h := log_two_hi; have ⟨_, h3h⟩ := log_three_bounds; have ⟨_, h5h⟩ := log_five_bounds
  have hle : Real.log ((n : ℝ) ^ k) ≤ Real.log ((2 : ℝ) ^ a * 3 ^ b * 5 ^ c) :=
    Real.log_le_log (by positivity) (by exact_mod_cast hpow)
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow] at hle
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  nlinarith

private lemma log_ge_of_smooth_le {M a b c : ℕ} {B : ℝ}
    (hpow : 2 ^ a * 3 ^ b * 5 ^ c ≤ M)
    (hnum : B ≤ (a : ℝ) * 0.693147 + (b : ℝ) * 1.09858 + (c : ℝ) * 1.60934) :
    B ≤ Real.log M := by
  have h2l := log_two_lo; have ⟨h3l, _⟩ := log_three_bounds; have ⟨h5l, _⟩ := log_five_bounds
  have hle : Real.log ((2 : ℝ) ^ a * 3 ^ b * 5 ^ c) ≤ Real.log (M : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast hpow)
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow] at hle
  nlinarith

private lemma case_E_m1 {n M p aM bM cM an bn cn kn : ℕ} {u0 a_hi : ℝ}
    (hn : 3 ≤ n) (hM : 409 ≤ M) (hnM : 2000 ≤ n * M)
    (hp : Nat.primeCounting n = p)
    (hM_smooth : 2 ^ aM * 3 ^ bM * 5 ^ cM ≤ M)
    (hM_num : u0 ≤ (aM : ℝ) * 0.693147 + (bM : ℝ) * 1.09858 + (cM : ℝ) * 1.60934)
    (hn_smooth : n ^ kn ≤ 2 ^ an * 3 ^ bn * 5 ^ cn) (hkn : 1 ≤ kn)
    (hn_num : (an : ℝ) * 0.693148 + (bn : ℝ) * 1.09864 + (cn : ℝ) * 1.60945 ≤ (kn : ℝ) * a_hi)
    (hu0_pos : 0 < u0) (ha_nn : 0 ≤ a_hi)
    (hc3 : 0 ≤ 0.9212 * (n : ℝ) - 1.106 * (p : ℝ))
    (hc2 : 0 ≤ 3 * (0.9212 * (n : ℝ) - 1.106 * (p : ℝ)) * u0 +
      ((n : ℝ) * (0.9212 * a_hi + 0.37) - (p : ℝ) * (2 * 1.106 * a_hi + 2.89)))
    (hc1 : 0 ≤ 3 * (0.9212 * (n : ℝ) - 1.106 * (p : ℝ)) * u0 ^ 2 +
      2 * ((n : ℝ) * (0.9212 * a_hi + 0.37) - (p : ℝ) * (2 * 1.106 * a_hi + 2.89)) * u0 -
      (p : ℝ) * (1.106 * a_hi ^ 2 + 2 * 2.89 * a_hi))
    (hc0 : 0 ≤ ((0.9212 * (n : ℝ) - 1.106 * (p : ℝ)) * u0 ^ 3 +
      ((n : ℝ) * (0.9212 * a_hi + 0.37) - (p : ℝ) * (2 * 1.106 * a_hi + 2.89)) * u0 ^ 2 -
      (p : ℝ) * (1.106 * a_hi ^ 2 + 2 * 2.89 * a_hi) * u0 -
      (p : ℝ) * 2.89 * a_hi ^ 2)) :
    OMA.S_oeis_a294508.rowMin n ≤ (OMA.S_oeis_a294508.f n M : WithTop ℤ) :=
  goal_of_m1_real (by omega) <|
    cubic_two_term (r_add := 1) (b_hi := 2.89) (b_lo := 0.37) hn hM hp
      (log_le_of_pow_le_smooth (by omega) hkn hn_smooth hn_num)
      (log_ge_of_smooth_le hM_smooth hM_num) hu0_pos ha_nn (by norm_num)
      (pi_hi_add_one_two hM) (pi_lo_two hnM) hc3 hc2 hc1 hc0

private lemma case_n3_ge8200 {M : ℕ} (hM : 8200 ≤ M) :
    OMA.S_oeis_a294508.rowMin 3 ≤ (OMA.S_oeis_a294508.f 3 M : WithTop ℤ) := by
  have hr : OMA.S_oeis_a294508.f 3 3 ≤ 0 := by decide
  refine goal_of_rmin_real (m := 3) (r := 0) (by norm_num) le_rfl hr ?_
  have h := cubic_two_term (n := 3) (M := M) (p := 2) (r_add := 0) (b_hi := 1.94) (b_lo := 0.72)
    (u0 := 9.010) (a_hi := 1.099) (by norm_num) (by omega) (by decide)
    (log_le_of_pow_le_smooth (a := 0) (b := 1) (c := 0) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (log_ge_of_smooth_le (a := 13) (b := 0) (c := 0) (by omega) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num)
    (by simpa using pi_hi_8200 hM) (pi_lo_24600 (by omega))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simpa using h

private lemma case_n7_ge2500 {M : ℕ} (hM : 2500 ≤ M) :
    OMA.S_oeis_a294508.rowMin 7 ≤ (OMA.S_oeis_a294508.f 7 M : WithTop ℤ) := by
  have hr : OMA.S_oeis_a294508.f 7 5 ≤ 0 := by decide
  refine goal_of_rmin_real (m := 5) (r := 0) (by norm_num) (by norm_num) hr ?_
  have h := cubic_two_term (n := 7) (M := M) (p := 4) (r_add := 0) (b_hi := 2.15) (b_lo := 0.70)
    (u0 := 7.823) (a_hi := 1.957) (by norm_num) (by omega) (by decide)
    (log_le_of_pow_le_smooth (a := 1) (b := 0) (c := 2) (k := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (log_ge_of_smooth_le (a := 2) (b := 0) (c := 4) (by omega) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num)
    (by simpa using pi_hi_2500 hM) (pi_lo_17500 (by omega))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simpa using h

private lemma case_n13_ge1000 {M : ℕ} (hM : 1000 ≤ M) :
    OMA.S_oeis_a294508.rowMin 13 ≤ (OMA.S_oeis_a294508.f 13 M : WithTop ℤ) := by
  have hr : OMA.S_oeis_a294508.f 13 3 ≤ 0 := by decide
  refine goal_of_rmin_real (m := 3) (r := 0) (by norm_num) (by norm_num) hr ?_
  have h := cubic_two_term (n := 13) (M := M) (p := 6) (r_add := 0) (b_hi := 2.77) (b_lo := 0.37)
    (u0 := 6.907) (a_hi := 2.597) (by norm_num) (by omega) (by decide)
    (log_le_of_pow_le_smooth (a := 2) (b := 2) (c := 1) (k := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (log_ge_of_smooth_le (a := 3) (b := 0) (c := 3) (by omega) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num)
    (by simpa using pi_hi_two (show 409 ≤ M by omega)) (pi_lo_two (by omega))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simpa using h

private lemma case_n19_ge540 {M : ℕ} (hM : 540 ≤ M) :
    OMA.S_oeis_a294508.rowMin 19 ≤ (OMA.S_oeis_a294508.f 19 M : WithTop ℤ) := by
  have hr : OMA.S_oeis_a294508.f 19 3 ≤ 0 := by decide
  refine goal_of_rmin_real (m := 3) (r := 0) (by norm_num) (by norm_num) hr ?_
  have h := cubic_two_term (n := 19) (M := M) (p := 8) (r_add := 0) (b_hi := 2.77) (b_lo := 0.37)
    (u0 := 6.291) (a_hi := 2.964) (by norm_num) (by omega) (by decide)
    (log_le_of_pow_le_smooth (a := 0) (b := 1) (c := 3) (k := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (log_ge_of_smooth_le (a := 2) (b := 3) (c := 1) (by omega) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num)
    (by simpa using pi_hi_two (show 409 ≤ M by omega)) (pi_lo_two (by omega))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simpa using h

/-! #### Case F: One-pass checkpoint certification for the 29 finite blocks -/

private def evalCheckpoints (prev acc : ℕ) : List ℕ → List (ℕ × ℕ)
  | [] => []
  | x :: xs =>
    let acc' := acc + countFast prev (x + 1 - prev)
    (x, acc') :: evalCheckpoints (x + 1) acc' xs

private lemma evalCheckpoints_spec : ∀ (xs : List ℕ) (prev acc : ℕ),
    acc = ((Ico 0 prev).filter Nat.Prime).card →
    (∀ x ∈ xs, x < 22201) →
    (xs.Pairwise (· < ·)) →
    (∀ x ∈ xs, prev ≤ x) →
    ∀ p ∈ evalCheckpoints prev acc xs, Nat.primeCounting p.1 = p.2
  | [], _, _, _, _, _, _, p, hp => by simp [evalCheckpoints] at hp
  | x :: xs, prev, acc, hacc, hlt, hpw, hge, p, hp => by
    simp only [evalCheckpoints, List.mem_cons] at hp
    have hxlt : x < 22201 := hlt x List.mem_cons_self
    have hxge : prev ≤ x := hge x List.mem_cons_self
    have hacc' : acc + countFast prev (x + 1 - prev) = ((Ico 0 (x + 1)).filter Nat.Prime).card := by
      rw [hacc, countFast_eq (x + 1 - prev) prev (by omega), ← card_union_of_disjoint]
      · congr 1; ext y; simp only [mem_union, mem_filter, mem_Ico]
        constructor
        · rintro (⟨⟨h1, h2⟩, hpr⟩ | ⟨⟨h1, h2⟩, hpr⟩) <;> exact ⟨⟨by omega, by omega⟩, hpr⟩
        · rintro ⟨⟨h1, h2⟩, hpr⟩
          by_cases hy : y < prev
          · exact Or.inl ⟨⟨h1, hy⟩, hpr⟩
          · exact Or.inr ⟨⟨by omega, by omega⟩, hpr⟩
      · rw [Finset.disjoint_left]; intro y h1 h2; simp only [mem_filter, mem_Ico] at h1 h2; omega
    rcases hp with rfl | htail
    · simp only [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
      rw [hacc']; congr 1; ext y; simp
    · rw [List.pairwise_cons] at hpw
      exact evalCheckpoints_spec xs (x + 1) (acc + countFast prev (x + 1 - prev)) hacc'
        (fun y hy => hlt y (List.mem_cons_of_mem _ hy)) hpw.2
        (fun y hy => by have := hpw.1 y hy; omega) p htail

private def isStrictlySorted : List ℕ → Bool
  | [] => true
  | [_] => true
  | x :: y :: rest => decide (x < y) && isStrictlySorted (y :: rest)

private lemma evalCheckpoints_spec_sorted : ∀ (xs : List ℕ) (prev acc : ℕ),
    acc = ((Ico 0 prev).filter Nat.Prime).card →
    (xs.all fun x => decide (x < 22201)) = true →
    isStrictlySorted xs = true →
    (match xs with | [] => true | x :: _ => decide (prev ≤ x)) = true →
    ∀ p ∈ evalCheckpoints prev acc xs, Nat.primeCounting p.1 = p.2
  | [], _, _, _, _, _, _, p, hp => by simp [evalCheckpoints] at hp
  | x :: xs, prev, acc, hacc, hlt, hsort, hge, p, hp => by
    simp only [evalCheckpoints, List.mem_cons] at hp
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hlt hge
    have hxlt : x < 22201 := hlt.1
    have hxge : prev ≤ x := hge
    have hacc' : acc + countFast prev (x + 1 - prev) = ((Ico 0 (x + 1)).filter Nat.Prime).card := by
      rw [hacc, countFast_eq (x + 1 - prev) prev (by omega), ← card_union_of_disjoint]
      · congr 1; ext y; simp only [mem_union, mem_filter, mem_Ico]
        constructor
        · rintro (⟨⟨h1, h2⟩, hpr⟩ | ⟨⟨h1, h2⟩, hpr⟩) <;> exact ⟨⟨by omega, by omega⟩, hpr⟩
        · rintro ⟨⟨h1, h2⟩, hpr⟩
          by_cases hy : y < prev
          · exact Or.inl ⟨⟨h1, hy⟩, hpr⟩
          · exact Or.inr ⟨⟨by omega, by omega⟩, hpr⟩
      · rw [Finset.disjoint_left]; intro y h1 h2; simp only [mem_filter, mem_Ico] at h1 h2; omega
    rcases hp with rfl | htail
    · simp only [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
      rw [hacc']; congr 1; ext y; simp
    · cases xs with
      | nil => simp [evalCheckpoints] at htail
      | cons y ys =>
        simp only [isStrictlySorted, Bool.and_eq_true, decide_eq_true_eq] at hsort
        exact evalCheckpoints_spec_sorted (y :: ys) (x + 1) (acc + countFast prev (x + 1 - prev)) hacc'
          hlt.2 hsort.2 (by simp only [decide_eq_true_eq]; omega) p htail

private def blockPts : List ℕ :=
  [3, 6, 7, 8, 11, 13, 14, 19, 388, 499, 539, 540, 556, 640, 646, 672, 719, 742, 880, 918,
   999, 1020, 1032, 1162, 1458, 1548, 1620, 1649, 2001, 2002, 2004, 2082, 2499, 2643, 2723,
   2796, 3272, 3342, 3489, 3778, 3787, 4499, 4647, 5128, 5146, 5201, 5317, 5514, 5726, 6249,
   7012, 7231, 7403, 7771, 8168, 8199, 8391, 8411, 10213, 11337, 12968, 14581, 15441, 21039]

private def blockTable : List (ℕ × ℕ) := evalCheckpoints 0 0 blockPts

private lemma blockTable_spec : ∀ p ∈ blockTable, Nat.primeCounting p.1 = p.2 :=
  evalCheckpoints_spec_sorted blockPts 0 0 (by simp) (by decide) (by decide) (by decide)

private def lookupPi (tbl : List (ℕ × ℕ)) (x : ℕ) : Option ℕ :=
  (tbl.find? (fun p => p.1 == x)).map Prod.snd

private lemma lookupPi_spec {tbl : List (ℕ × ℕ)} (htbl : ∀ p ∈ tbl, Nat.primeCounting p.1 = p.2)
    {x v : ℕ} (h : lookupPi tbl x = some v) : Nat.primeCounting x = v := by
  unfold lookupPi at h
  cases hf : tbl.find? (fun p => p.1 == x) with
  | none => simp [hf] at h
  | some p =>
    simp only [hf, Option.map_some, Option.some.injEq] at h
    have hmem := List.mem_of_find?_eq_some hf
    have hpred := List.find?_some hf
    simp only [beq_iff_eq] at hpred
    have := htbl p hmem
    rw [hpred, h] at this
    exact this

private def blockList : List (ℕ × ℕ × ℕ × ℤ) :=
  [(3, 667, 880, 0), (3, 881, 1162, 0), (3, 1163, 1548, 0), (3, 1549, 2082, 0),
   (3, 2083, 2796, 0), (3, 2797, 3778, 0), (3, 3779, 5146, 0), (3, 5147, 7012, 0),
   (3, 7013, 8199, 0),
   (6, 334, 556, 1), (6, 557, 918, 1), (6, 919, 999, 1),
   (7, 286, 388, -1), (7, 389, 540, -1), (7, 541, 742, -1), (7, 743, 1032, -1),
   (7, 1033, 1458, -1), (7, 1459, 2082, -1), (7, 2083, 2499, -1),
   (8, 409, 640, 1), (8, 641, 1020, 1), (8, 1021, 1620, 1), (8, 1621, 1649, 1),
   (11, 409, 672, 1), (11, 673, 719, 1),
   (13, 409, 646, 0), (13, 647, 999, 0),
   (14, 409, 499, 1),
   (19, 409, 539, 0)]

private def checkOneBlock (tbl : List (ℕ × ℕ)) (blk : ℕ × ℕ × ℕ × ℤ) : Bool :=
  let (n, a, b, r) := blk
  match lookupPi tbl n, lookupPi tbl b, lookupPi tbl (n * a) with
  | some pn, some pb, some pna => decide ((pn : ℤ) * (pb : ℤ) + r ≤ (pna : ℤ))
  | _, _, _ => false

private lemma all_blocks_ok : blockList.all (checkOneBlock blockTable) = true := by decide

private lemma block_cert {n a b M : ℕ} {r : ℤ} {m0 : ℕ}
    (hm1 : 1 ≤ m0) (hmn : m0 ≤ n) (hr : OMA.S_oeis_a294508.f n m0 ≤ r)
    (hmem : (n, a, b, r) ∈ blockList) (ha : a ≤ M) (hb : M ≤ b) :
    OMA.S_oeis_a294508.rowMin n ≤ (OMA.S_oeis_a294508.f n M : WithTop ℤ) := by
  have hchk : checkOneBlock blockTable (n, a, b, r) = true :=
    List.all_eq_true.mp all_blocks_ok (n, a, b, r) hmem
  unfold checkOneBlock at hchk
  cases h1 : lookupPi blockTable n with
  | none => simp [h1] at hchk
  | some pn =>
    cases h2 : lookupPi blockTable b with
    | none => simp [h1, h2] at hchk
    | some pb =>
      cases h3 : lookupPi blockTable (n * a) with
      | none => simp [h1, h2, h3] at hchk
      | some pna =>
        simp only [h1, h2, h3, decide_eq_true_eq] at hchk
        have hpn := lookupPi_spec blockTable_spec h1
        have hpb := lookupPi_spec blockTable_spec h2
        have hpna := lookupPi_spec blockTable_spec h3
        have hM_le : Nat.primeCounting M ≤ Nat.primeCounting b := Nat.monotone_primeCounting hb
        have hna_le : Nat.primeCounting (n * a) ≤ Nat.primeCounting (n * M) :=
          Nat.monotone_primeCounting (Nat.mul_le_mul_left n ha)
        refine goal_of_witness hm1 hmn ?_
        unfold OMA.S_oeis_a294508.f at hr ⊢
        have hM_le_z : (Nat.primeCounting M : ℤ) ≤ pb := by exact_mod_cast hpb ▸ hM_le
        have hna_le_z : (pna : ℤ) ≤ Nat.primeCounting (n * M) := by exact_mod_cast hpna ▸ hna_le
        have hpn_z : (Nat.primeCounting n : ℤ) = pn := by exact_mod_cast hpn
        nlinarith

private lemma blocks_cover_aux {n M : ℕ} {r : ℤ} {m0 : ℕ}
    (hm1 : 1 ≤ m0) (hmn : m0 ≤ n) (hr : OMA.S_oeis_a294508.f n m0 ≤ r)
    (h : ∃ a b, (n, a, b, r) ∈ blockList ∧ a ≤ M ∧ M ≤ b) :
    OMA.S_oeis_a294508.rowMin n ≤ (OMA.S_oeis_a294508.f n M : WithTop ℤ) := by
  obtain ⟨a, b, hmem, ha, hb⟩ := h
  exact block_cert hm1 hmn hr hmem ha hb

private def isContigCover (n : ℕ) (r : ℤ) (lo hi : ℕ) : List (ℕ × ℕ × ℕ × ℤ) → Bool
  | [] => decide (hi < lo)
  | (n', a, b, r') :: rest =>
    n' == n && r' == r && decide (a ≤ lo) && decide (lo ≤ b) && isContigCover n r (b + 1) hi rest

private lemma isContigCover_spec (n : ℕ) (r : ℤ) :
    ∀ (blks : List (ℕ × ℕ × ℕ × ℤ)) (lo hi M : ℕ),
      isContigCover n r lo hi blks = true →
      lo ≤ M → M ≤ hi →
      ∃ a b, (n, a, b, r) ∈ blks ∧ a ≤ M ∧ M ≤ b
  | [], lo, hi, M, h, hlo, hhi => by
    simp only [isContigCover, decide_eq_true_eq] at h; omega
  | (n', a, b, r') :: rest, lo, hi, M, h, hlo, hhi => by
    simp only [isContigCover, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨⟨hn_eq, hr_eq⟩, ha⟩, hb⟩, hrest⟩
    subst hn_eq hr_eq
    by_cases hM : M ≤ b
    · exact ⟨a, b, List.mem_cons_self, by omega, hM⟩
    · obtain ⟨a', b', hmem, ha', hb'⟩ := isContigCover_spec n' r' rest (b + 1) hi M hrest (by omega) hhi
      exact ⟨a', b', List.mem_cons_of_mem _ hmem, ha', hb'⟩

private def coversRange (n : ℕ) (r : ℤ) (lo hi : ℕ) : Bool :=
  isContigCover n r lo hi (blockList.filter fun blk => blk.1 == n)

private lemma coversRange_spec {n lo hi M : ℕ} {r : ℤ}
    (hcov : coversRange n r lo hi = true) (hlo : lo ≤ M) (hhi : M ≤ hi) :
    ∃ a b, (n, a, b, r) ∈ blockList ∧ a ≤ M ∧ M ≤ b := by
  obtain ⟨a, b, hmem, ha, hb⟩ := isContigCover_spec n r _ lo hi M hcov hlo hhi
  exact ⟨a, b, (List.mem_filter.mp hmem).1, ha, hb⟩

private lemma cov_n3 : coversRange 3 0 667 8199 = true := by decide
private lemma cov_n6 : coversRange 6 1 334 999 = true := by decide
private lemma cov_n7 : coversRange 7 (-1) 286 2499 = true := by decide
private lemma cov_n8 : coversRange 8 1 409 1649 = true := by decide
private lemma cov_n11 : coversRange 11 1 409 719 = true := by decide
private lemma cov_n13 : coversRange 13 0 409 999 = true := by decide
private lemma cov_n14 : coversRange 14 1 409 499 = true := by decide
private lemma cov_n19 : coversRange 19 0 409 539 = true := by decide

/-! #### Case G: 100% analytic proof for `8 ≤ n < M ≤ 408`, `2000 ≤ n * M` -/

private lemma log_le_logHiG {x : ℕ} (hx1 : 1 ≤ x) (hx : x ≤ 408) :
    Real.log x ≤ (logHiG x : ℝ) / 1000 := by
  have step : ∀ {a b c : ℕ} {B : ℝ}, x ≤ 2 ^ a * 3 ^ b * 5 ^ c →
      (a : ℝ) * 0.693148 + (b : ℝ) * 1.09864 + (c : ℝ) * 1.60945 ≤ B → Real.log x ≤ B :=
    fun h1 h2 => log_le_of_pow_le_smooth (k := 1) hx1 le_rfl (by simpa using h1) (by simpa using h2)
  unfold logHiG
  by_cases h1 : x ≤ 45
  · simp only [h1, ↓reduceIte]; exact step (a := 0) (b := 2) (c := 1) (by omega) (by norm_num)
  simp only [h1, ↓reduceIte]
  by_cases h2 : x ≤ 48
  · simp only [h2, ↓reduceIte]; exact step (a := 4) (b := 1) (c := 0) (by omega) (by norm_num)
  simp only [h2, ↓reduceIte]
  by_cases h3 : x ≤ 54
  · simp only [h3, ↓reduceIte]; exact step (a := 1) (b := 3) (c := 0) (by omega) (by norm_num)
  simp only [h3, ↓reduceIte]
  by_cases h4 : x ≤ 64
  · simp only [h4, ↓reduceIte]; exact step (a := 6) (b := 0) (c := 0) (by omega) (by norm_num)
  simp only [h4, ↓reduceIte]
  by_cases h5 : x ≤ 75
  · simp only [h5, ↓reduceIte]; exact step (a := 0) (b := 1) (c := 2) (by omega) (by norm_num)
  simp only [h5, ↓reduceIte]
  by_cases h6 : x ≤ 80
  · simp only [h6, ↓reduceIte]; exact step (a := 4) (b := 0) (c := 1) (by omega) (by norm_num)
  simp only [h6, ↓reduceIte]
  by_cases h7 : x ≤ 96
  · simp only [h7, ↓reduceIte]; exact step (a := 5) (b := 1) (c := 0) (by omega) (by norm_num)
  simp only [h7, ↓reduceIte]
  by_cases h8 : x ≤ 128
  · simp only [h8, ↓reduceIte]; exact step (a := 7) (b := 0) (c := 0) (by omega) (by norm_num)
  simp only [h8, ↓reduceIte]
  by_cases h9 : x ≤ 150
  · simp only [h9, ↓reduceIte]; exact step (a := 1) (b := 1) (c := 2) (by omega) (by norm_num)
  simp only [h9, ↓reduceIte]
  by_cases h10 : x ≤ 160
  · simp only [h10, ↓reduceIte]; exact step (a := 5) (b := 0) (c := 1) (by omega) (by norm_num)
  simp only [h10, ↓reduceIte]
  by_cases h11 : x ≤ 192
  · simp only [h11, ↓reduceIte]; exact step (a := 6) (b := 1) (c := 0) (by omega) (by norm_num)
  simp only [h11, ↓reduceIte]
  by_cases h12 : x ≤ 256
  · simp only [h12, ↓reduceIte]; exact step (a := 8) (b := 0) (c := 0) (by omega) (by norm_num)
  simp only [h12, ↓reduceIte]
  by_cases h13 : x ≤ 300
  · simp only [h13, ↓reduceIte]; exact step (a := 2) (b := 1) (c := 2) (by omega) (by norm_num)
  simp only [h13, ↓reduceIte]
  by_cases h14 : x ≤ 320
  · simp only [h14, ↓reduceIte]; exact step (a := 6) (b := 0) (c := 1) (by omega) (by norm_num)
  simp only [h14, ↓reduceIte]
  by_cases h15 : x ≤ 384
  · simp only [h15, ↓reduceIte]; exact step (a := 7) (b := 1) (c := 0) (by omega) (by norm_num)
  simp only [h15, ↓reduceIte]
  have h : Real.log (x : ℝ) ≤ Real.log 409 :=
    Real.log_le_log (by positivity) (by exact_mod_cast (show x ≤ 409 by omega))
  norm_num; linarith [log_409_bounds.2]

private lemma logLoG_ge (x : ℕ) : 3806 ≤ logLoG x := by
  unfold logLoG
  by_cases h1 : 384 ≤ x; · simp [h1]
  simp only [h1, ↓reduceIte]
  by_cases h2 : 320 ≤ x; · simp [h2]
  simp only [h2, ↓reduceIte]
  by_cases h3 : 300 ≤ x; · simp [h3]
  simp only [h3, ↓reduceIte]
  by_cases h4 : 256 ≤ x; · simp [h4]
  simp only [h4, ↓reduceIte]
  by_cases h5 : 192 ≤ x; · simp [h5]
  simp only [h5, ↓reduceIte]
  by_cases h6 : 160 ≤ x; · simp [h6]
  simp only [h6, ↓reduceIte]
  by_cases h7 : 150 ≤ x; · simp [h7]
  simp only [h7, ↓reduceIte]
  by_cases h8 : 128 ≤ x; · simp [h8]
  simp only [h8, ↓reduceIte]
  by_cases h9 : 96 ≤ x; · simp [h9]
  simp only [h9, ↓reduceIte]
  by_cases h10 : 80 ≤ x; · simp [h10]
  simp only [h10, ↓reduceIte]
  by_cases h11 : 75 ≤ x; · simp [h11]
  simp only [h11, ↓reduceIte]
  by_cases h12 : 64 ≤ x; · simp [h12]
  simp only [h12, ↓reduceIte]
  by_cases h13 : 54 ≤ x; · simp [h13]
  simp only [h13, ↓reduceIte]
  by_cases h14 : 48 ≤ x; · simp [h14]
  simp only [h14, ↓reduceIte]; exact le_rfl

private lemma logLoG_le_log {x : ℕ} (hx : 45 ≤ x) :
    (logLoG x : ℝ) / 1000 ≤ Real.log x := by
  have step : ∀ {a b c : ℕ} {B : ℝ}, 2 ^ a * 3 ^ b * 5 ^ c ≤ x →
      B ≤ (a : ℝ) * 0.693147 + (b : ℝ) * 1.09858 + (c : ℝ) * 1.60934 → B ≤ Real.log x :=
    fun h1 h2 => log_ge_of_smooth_le h1 h2
  unfold logLoG
  by_cases h1 : 384 ≤ x
  · simp only [h1, ↓reduceIte]; exact step (a := 7) (b := 1) (c := 0) (by omega) (by norm_num)
  simp only [h1, ↓reduceIte]
  by_cases h2 : 320 ≤ x
  · simp only [h2, ↓reduceIte]; exact step (a := 6) (b := 0) (c := 1) (by omega) (by norm_num)
  simp only [h2, ↓reduceIte]
  by_cases h3 : 300 ≤ x
  · simp only [h3, ↓reduceIte]; exact step (a := 2) (b := 1) (c := 2) (by omega) (by norm_num)
  simp only [h3, ↓reduceIte]
  by_cases h4 : 256 ≤ x
  · simp only [h4, ↓reduceIte]; exact step (a := 8) (b := 0) (c := 0) (by omega) (by norm_num)
  simp only [h4, ↓reduceIte]
  by_cases h5 : 192 ≤ x
  · simp only [h5, ↓reduceIte]; exact step (a := 6) (b := 1) (c := 0) (by omega) (by norm_num)
  simp only [h5, ↓reduceIte]
  by_cases h6 : 160 ≤ x
  · simp only [h6, ↓reduceIte]; exact step (a := 5) (b := 0) (c := 1) (by omega) (by norm_num)
  simp only [h6, ↓reduceIte]
  by_cases h7 : 150 ≤ x
  · simp only [h7, ↓reduceIte]; exact step (a := 1) (b := 1) (c := 2) (by omega) (by norm_num)
  simp only [h7, ↓reduceIte]
  by_cases h8 : 128 ≤ x
  · simp only [h8, ↓reduceIte]; exact step (a := 7) (b := 0) (c := 0) (by omega) (by norm_num)
  simp only [h8, ↓reduceIte]
  by_cases h9 : 96 ≤ x
  · simp only [h9, ↓reduceIte]; exact step (a := 5) (b := 1) (c := 0) (by omega) (by norm_num)
  simp only [h9, ↓reduceIte]
  by_cases h10 : 80 ≤ x
  · simp only [h10, ↓reduceIte]; exact step (a := 4) (b := 0) (c := 1) (by omega) (by norm_num)
  simp only [h10, ↓reduceIte]
  by_cases h11 : 75 ≤ x
  · simp only [h11, ↓reduceIte]; exact step (a := 0) (b := 1) (c := 2) (by omega) (by norm_num)
  simp only [h11, ↓reduceIte]
  by_cases h12 : 64 ≤ x
  · simp only [h12, ↓reduceIte]; exact step (a := 6) (b := 0) (c := 0) (by omega) (by norm_num)
  simp only [h12, ↓reduceIte]
  by_cases h13 : 54 ≤ x
  · simp only [h13, ↓reduceIte]; exact step (a := 1) (b := 3) (c := 0) (by omega) (by norm_num)
  simp only [h13, ↓reduceIte]
  by_cases h14 : 48 ≤ x
  · simp only [h14, ↓reduceIte]; exact step (a := 4) (b := 1) (c := 0) (by omega) (by norm_num)
  simp only [h14, ↓reduceIte]
  exact step (a := 0) (b := 2) (c := 1) (by omega) (by norm_num)

private lemma log_le_logHi44 {n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ 44) :
    Real.log n ≤ (logHi44 n : ℝ) / 1000 := by
  have step : ∀ {a b c : ℕ} {B : ℝ}, n ≤ 2 ^ a * 3 ^ b * 5 ^ c →
      (a : ℝ) * 0.693148 + (b : ℝ) * 1.09864 + (c : ℝ) * 1.60945 ≤ B → Real.log n ≤ B :=
    fun h1 h2 => log_le_of_pow_le_smooth (k := 1) hn1 le_rfl (by simpa using h1) (by simpa using h2)
  unfold logHi44
  by_cases h1 : n ≤ 8
  · simp only [h1, ↓reduceIte]; exact step (a := 3) (b := 0) (c := 0) (by omega) (by norm_num)
  simp only [h1, ↓reduceIte]
  by_cases h2 : n ≤ 10
  · simp only [h2, ↓reduceIte]; exact step (a := 1) (b := 0) (c := 1) (by omega) (by norm_num)
  simp only [h2, ↓reduceIte]
  by_cases h3 : n ≤ 12
  · simp only [h3, ↓reduceIte]; exact step (a := 2) (b := 1) (c := 0) (by omega) (by norm_num)
  simp only [h3, ↓reduceIte]
  by_cases h4 : n ≤ 15
  · simp only [h4, ↓reduceIte]; exact step (a := 0) (b := 1) (c := 1) (by omega) (by norm_num)
  simp only [h4, ↓reduceIte]
  by_cases h5 : n ≤ 16
  · simp only [h5, ↓reduceIte]; exact step (a := 4) (b := 0) (c := 0) (by omega) (by norm_num)
  simp only [h5, ↓reduceIte]
  by_cases h6 : n ≤ 20
  · simp only [h6, ↓reduceIte]; exact step (a := 2) (b := 0) (c := 1) (by omega) (by norm_num)
  simp only [h6, ↓reduceIte]
  by_cases h7 : n ≤ 24
  · simp only [h7, ↓reduceIte]; exact step (a := 3) (b := 1) (c := 0) (by omega) (by norm_num)
  simp only [h7, ↓reduceIte]
  by_cases h8 : n ≤ 32
  · simp only [h8, ↓reduceIte]; exact step (a := 5) (b := 0) (c := 0) (by omega) (by norm_num)
  simp only [h8, ↓reduceIte]
  exact step (a := 4) (b := 1) (c := 0) (by omega) (by norm_num)

private lemma pi_add_one_le_134 {x : ℕ} (hx45 : 45 ≤ x) (hx408 : x ≤ 408) :
    (Nat.primeCounting x : ℝ) + 1 ≤ 1.34 * x / Real.log x := by
  have hdec := sweepPi512_spec check1DAll check1DAll_ok (show x < 512 by omega)
  unfold check1DAll at hdec
  simp only [Bool.and_eq_true] at hdec
  have hdec2 := hdec.1.2
  have hcond : (x < 45 || 408 < x) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  simp only [hcond, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hdec2
  have hdec_r : ((Nat.primeCounting x : ℝ) + 1) * ((logHiG x : ℝ) / 1000) ≤ 1.34 * x := by
    have : ((Nat.primeCounting x : ℝ) + 1) * (logHiG x : ℝ) ≤ 1340 * x := by exact_mod_cast hdec2
    linarith
  have hlog_le := log_le_logHiG (by omega) hx408
  have hlog_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < x by omega))
  rw [le_div_iff₀ hlog_pos]
  calc ((Nat.primeCounting x : ℝ) + 1) * Real.log x
      ≤ ((Nat.primeCounting x : ℝ) + 1) * ((logHiG x : ℝ) / 1000) :=
        mul_le_mul_of_nonneg_left hlog_le (by positivity)
    _ ≤ 1.34 * x := hdec_r

private lemma pi_lo_of_le_pow2 {N k : ℕ} {c : ℝ} (hN : 2000 ≤ N) (hNk : N ≤ 2 ^ k)
    (hc : c ≤ 0.9212 + 0.37 / ((k : ℝ) * 0.693148)) :
    c * N / Real.log N ≤ (Nat.primeCounting N : ℝ) := by
  have hlo := pi_lo_two hN
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hlog_le : Real.log (N : ℝ) ≤ (k : ℝ) * 0.693148 :=
    log_le_of_pow_le_smooth (a := k) (b := 0) (c := 0) (k := 1) (by omega) le_rfl (by simpa using hNk) (by simp)
  have hinv : 0.37 / ((k : ℝ) * 0.693148) ≤ 0.37 / Real.log N :=
    div_le_div_of_nonneg_left (by norm_num) hlog_pos hlog_le
  have hNpos : (0 : ℝ) < N := by positivity
  have hmul : c * (N / Real.log N) ≤ (0.9212 + 0.37 / Real.log N) * (N / Real.log N) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hL : c * (N / Real.log N) = c * N / Real.log N := by ring
  have hR : (0.9212 + 0.37 / Real.log N) * (N / Real.log N) =
      0.9212 * N / Real.log N + 0.37 * N / Real.log N ^ 2 := by
    field_simp [hlog_pos.ne']
  linarith

private lemma case_G {n M : ℕ} (hn8 : 8 ≤ n) (hM : n < M) (hM408 : M ≤ 408) (hnM : 2000 ≤ n * M) :
    OMA.S_oeis_a294508.rowMin n ≤ (OMA.S_oeis_a294508.f n M : WithTop ℤ) := by
  apply goal_of_m1_real (by omega)
  by_cases hn45 : 45 ≤ n
  · -- Both n and M are in [45..408]
    have hpin := pi_add_one_le_134 hn45 (by omega)
    have hpiM := pi_add_one_le_134 (by omega) hM408
    have hpinM := pi_lo_of_le_pow2 (N := n * M) (k := 18) (c := 0.950) hnM (by nlinarith) (by norm_num)
    have hln : (3.806 : ℝ) ≤ Real.log n := by
      have h1 := logLoG_le_log hn45
      have h2r : (3806 : ℝ) ≤ logLoG n := by exact_mod_cast logLoG_ge n
      linarith
    have hlM : (3.806 : ℝ) ≤ Real.log M := le_trans hln (Real.log_le_log (by positivity) (by exact_mod_cast hM.le))
    have hln_pos : 0 < Real.log (n : ℝ) := by linarith
    have hlM_pos : 0 < Real.log (M : ℝ) := by linarith
    have hlog_mul : Real.log ((n * M : ℕ) : ℝ) = Real.log n + Real.log M := by
      rw [Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega))]
    rw [hlog_mul, Nat.cast_mul] at hpinM
    have hprod : (Nat.primeCounting n : ℝ) * ((Nat.primeCounting M : ℝ) + 1) ≤
        (1.34 * n / Real.log n) * (1.34 * M / Real.log M) := by
      have h1 : (Nat.primeCounting n : ℝ) ≤ 1.34 * n / Real.log n := by linarith
      exact mul_le_mul h1 hpiM (by positivity) (by positivity)
    have hkey : (1.34 : ℝ) ^ 2 * (Real.log n + Real.log M) ≤ 0.950 * Real.log n * Real.log M := by nlinarith
    have hcmp : (1.34 * (n : ℝ) / Real.log n) * (1.34 * M / Real.log M) ≤
        0.950 * ((n : ℝ) * M) / (Real.log n + Real.log M) := by
      rw [_root_.div_mul_div_comm, div_le_div_iff₀ (mul_pos hln_pos hlM_pos) (by linarith)]
      have hnM0 : (0 : ℝ) ≤ (n : ℝ) * M := by positivity
      nlinarith
    exact le_trans hprod (le_trans hcmp hpinM)
  · -- 8 <= n <= 44, M in [ceil(2000/n) .. 408]
    have hn44 : n ≤ 44 := by omega
    set Mlo := (2000 + n - 1) / n
    have hM_ge_Mlo : Mlo ≤ M := by
      have h1 : 2000 + n - 1 ≤ n * M + n - 1 := by omega
      exact (Nat.div_le_iff_le_mul_add_pred (by omega)).mpr (by omega)
    have hMlo45 : 45 ≤ Mlo := by
      have : 45 * n ≤ 2000 + n - 1 := by omega
      exact (Nat.le_div_iff_mul_le (by omega)).mpr this
    have hpiM := pi_add_one_le_134 (by omega) hM408
    have hpinM := pi_lo_of_le_pow2 (N := n * M) (k := 15) (c := 0.956) hnM (by nlinarith) (by norm_num)
    have hdec := sweepPi512_spec check1DAll check1DAll_ok (show n < 512 by omega)
    unfold check1DAll at hdec
    simp only [Bool.and_eq_true] at hdec
    have hdec3 := hdec.2
    have hcond : (n < 8 || 44 < n) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
    simp only [hcond, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hdec3
    have hdec_r : (1.34 : ℝ) * (Nat.primeCounting n : ℝ) *
        ((logHi44 n : ℝ) / 1000 + (logLoG Mlo : ℝ) / 1000) ≤
        0.956 * n * ((logLoG Mlo : ℝ) / 1000) := by
      have : (1340 : ℝ) * (Nat.primeCounting n : ℝ) * ((logHi44 n : ℝ) + (logLoG Mlo : ℝ)) ≤
          956 * n * (logLoG Mlo : ℝ) := by exact_mod_cast hdec3
      linarith
    have hln_le : Real.log (n : ℝ) ≤ (logHi44 n : ℝ) / 1000 := log_le_logHi44 (by omega) hn44
    have hlM_ge : (logLoG Mlo : ℝ) / 1000 ≤ Real.log M :=
      le_trans (logLoG_le_log hMlo45) (Real.log_le_log (by positivity) (by exact_mod_cast hM_ge_Mlo))
    have hll_pos : (0 : ℝ) < (logLoG Mlo : ℝ) / 1000 := by
      have : (3806 : ℝ) ≤ logLoG Mlo := by exact_mod_cast logLoG_ge Mlo
      linarith
    have hlM_pos : 0 < Real.log (M : ℝ) := lt_of_lt_of_le hll_pos hlM_ge
    have hln_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
    have hlog_mul : Real.log ((n * M : ℕ) : ℝ) = Real.log n + Real.log M := by
      rw [Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega))]
    rw [hlog_mul, Nat.cast_mul] at hpinM
    -- Since log n / log M <= lh / ll:
    have hfrac : (Real.log n + Real.log M) / Real.log M ≤
        ((logHi44 n : ℝ) / 1000 + (logLoG Mlo : ℝ) / 1000) / ((logLoG Mlo : ℝ) / 1000) := by
      rw [div_le_div_iff₀ hlM_pos hll_pos]
      nlinarith
    have hrat : 1.34 * (Nat.primeCounting n : ℝ) * (Real.log n + Real.log M) ≤
        0.956 * n * Real.log M := by
      have h1 : 1.34 * (Nat.primeCounting n : ℝ) * ((Real.log n + Real.log M) / Real.log M) ≤
          1.34 * (Nat.primeCounting n : ℝ) * (((logHi44 n : ℝ) / 1000 + (logLoG Mlo : ℝ) / 1000) / ((logLoG Mlo : ℝ) / 1000)) :=
        mul_le_mul_of_nonneg_left hfrac (by positivity)
      have h2 : 1.34 * (Nat.primeCounting n : ℝ) * (((logHi44 n : ℝ) / 1000 + (logLoG Mlo : ℝ) / 1000) / ((logLoG Mlo : ℝ) / 1000)) ≤
          0.956 * n := by
        rw [mul_div_assoc', div_le_iff₀ hll_pos]; exact hdec_r
      have h3 : 1.34 * (Nat.primeCounting n : ℝ) * ((Real.log n + Real.log M) / Real.log M) ≤ 0.956 * n :=
        le_trans h1 h2
      rw [mul_div_assoc', div_le_iff₀ hlM_pos] at h3
      exact h3
    have hstep1 : (Nat.primeCounting n : ℝ) * ((Nat.primeCounting M : ℝ) + 1) ≤
        (Nat.primeCounting n : ℝ) * (1.34 * M / Real.log M) :=
      mul_le_mul_of_nonneg_left hpiM (by positivity)
    have hstep2 : (Nat.primeCounting n : ℝ) * (1.34 * M / Real.log M) ≤
        0.956 * ((n : ℝ) * M) / (Real.log n + Real.log M) := by
      rw [mul_div_assoc', div_le_div_iff₀ hlM_pos (by linarith)]
      have hM0 : (0 : ℝ) ≤ M := by positivity
      nlinarith
    exact le_trans hstep1 (le_trans hstep2 hpinM)

/-! #### Case H: `3 ≤ n < M`, `n ≠ 5`, `n * M < 2000` (183 blocks split in 3 chunks, zero depth issue) -/

private def ptsH1 : List ℕ :=
  [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17,
   18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32,
   33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47,
   48, 49, 51, 52, 54, 55, 56, 57, 58, 60, 62, 63, 64, 66, 68,
   69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 86,
   87, 88, 90, 91, 93, 95, 96, 99, 100, 102, 104, 105, 106, 108, 110,
   111, 112, 114, 116, 117, 119, 120, 123, 124, 126]

private def ptsH2 : List ℕ :=
  [129, 130, 132, 133, 136,
   138, 141, 142, 150, 152, 153, 156, 161, 162, 166, 170, 171, 172, 178, 181,
   182, 183, 184, 186, 187, 188, 190, 199, 203, 210, 222, 228, 237, 240, 247,
   248, 249, 253, 256, 258, 259, 261, 266, 272, 282, 285, 290, 292, 299, 303,
   306, 329, 333, 341, 342, 344, 345, 348, 372, 380, 387, 388, 391, 393, 402,
   403, 406, 413, 420, 462, 464, 470, 472, 473, 490, 499, 501, 506, 508, 511,
   516, 522, 527, 551, 552, 555, 559, 600, 602, 603]

private def ptsH3 : List ℕ :=
  [618, 620, 642, 650, 651,
   664, 666, 669, 679, 702, 737, 752, 756, 774, 779, 793, 799, 812, 814, 830,
   849, 851, 852, 870, 885, 888, 892, 917, 930, 938, 940, 963, 978, 987, 992,
   1016, 1025, 1056, 1111, 1118, 1119, 1122, 1157, 1159, 1190, 1207, 1211, 1260, 1264, 1269,
   1278, 1332, 1342, 1356, 1357, 1363, 1406, 1416, 1420, 1442, 1473, 1482, 1484, 1510, 1515,
   1528, 1533, 1542, 1556, 1560, 1590, 1603, 1611, 1640, 1643, 1675, 1691, 1696, 1703, 1722,
   1793, 1806, 1853, 1892, 1898, 1929, 1947, 1980]

private lemma pi_128_ico : ((Ico 0 129).filter Nat.Prime).card = 31 := by
  have h := countFast_eq 129 0 (by norm_num)
  rw [zero_add] at h
  rw [← h]; decide

private lemma pi_605_ico : ((Ico 0 606).filter Nat.Prime).card = countFast 0 606 := by
  exact (countFast_eq 606 0 (by norm_num)).symm

private lemma pi_605_val : countFast 0 606 = 110 := by decide

private def tableH1 : List (ℕ × ℕ) := evalCheckpoints 0 0 ptsH1
private def tableH2 : List (ℕ × ℕ) := evalCheckpoints 129 31 ptsH2
private def tableH3 : List (ℕ × ℕ) := evalCheckpoints 606 110 ptsH3

private lemma tableH1_spec : ∀ p ∈ tableH1, Nat.primeCounting p.1 = p.2 :=
  evalCheckpoints_spec_sorted ptsH1 0 0 (by simp) (by decide) (by decide) (by decide)

private lemma tableH2_spec : ∀ p ∈ tableH2, Nat.primeCounting p.1 = p.2 :=
  evalCheckpoints_spec_sorted ptsH2 129 31 pi_128_ico.symm (by decide) (by decide) (by decide)

private lemma tableH3_spec : ∀ p ∈ tableH3, Nat.primeCounting p.1 = p.2 :=
  evalCheckpoints_spec_sorted ptsH3 606 110 (by rw [pi_605_ico, pi_605_val])
    (by decide) (by decide) (by decide)

private def lookupPiH (t1 t2 t3 : List (ℕ × ℕ)) (x : ℕ) : Option ℕ :=
  if x ≤ 126 then lookupPi t1 x
  else if x ≤ 603 then lookupPi t2 x
  else lookupPi t3 x

private lemma lookupPiH_spec {x v : ℕ} (h : lookupPiH tableH1 tableH2 tableH3 x = some v) :
    Nat.primeCounting x = v := by
  unfold lookupPiH at h
  by_cases h1 : x ≤ 126
  · simp only [h1, ↓reduceIte] at h; exact lookupPi_spec tableH1_spec h
  simp only [h1, ↓reduceIte] at h
  by_cases h2 : x ≤ 603
  · simp only [h2, ↓reduceIte] at h; exact lookupPi_spec tableH2_spec h
  simp only [h2, ↓reduceIte] at h
  exact lookupPi_spec tableH3_spec h

private def blocksH1 : List (ℕ × ℕ × ℕ) :=
  [(3, 4, 4), (3, 5, 6), (3, 7, 10), (3, 11, 12), (3, 13, 16), (3, 17, 18), (3, 19, 22), (3, 23, 28),
   (3, 29, 36), (3, 37, 46), (3, 47, 60), (3, 61, 78), (3, 79, 100), (3, 101, 130), (3, 131, 166), (3, 167, 222),
   (3, 223, 282), (3, 283, 372), (3, 373, 490), (3, 491, 642), (3, 643, 666), (4, 5, 6), (4, 7, 10), (4, 11, 16),
   (4, 17, 28), (4, 29, 46), (4, 47, 72), (4, 73, 126), (4, 127, 222), (4, 223, 388), (4, 389, 499), (6, 7, 10),
   (6, 11, 12), (6, 13, 16), (6, 17, 22), (6, 23, 30), (6, 31, 42), (6, 43, 66), (6, 67, 102), (6, 103, 162),
   (6, 163, 256), (6, 257, 333), (7, 8, 10), (7, 11, 12), (7, 13, 16), (7, 17, 18), (7, 19, 22), (7, 23, 28),
   (7, 29, 36), (7, 37, 46), (7, 47, 58), (7, 59, 72), (7, 73, 96), (7, 97, 130), (7, 131, 172), (7, 173, 228),
   (7, 229, 285)]

private def blocksH2 : List (ℕ × ℕ × ℕ) :=
  [(8, 9, 10), (8, 11, 12), (8, 13, 16), (8, 17, 18), (8, 19, 22), (8, 23, 30), (8, 31, 42),
   (8, 43, 58), (8, 59, 82), (8, 83, 126), (8, 127, 190), (8, 191, 249), (9, 10, 12), (9, 13, 18), (9, 19, 28),
   (9, 29, 42), (9, 43, 66), (9, 67, 106), (9, 107, 178), (9, 179, 222), (10, 11, 16), (10, 17, 28), (10, 29, 46),
   (10, 47, 82), (10, 83, 150), (10, 151, 199), (11, 12, 16), (11, 17, 22), (11, 23, 30), (11, 31, 42), (11, 43, 66),
   (11, 67, 100), (11, 101, 162), (11, 163, 181), (12, 13, 18), (12, 19, 28), (12, 29, 42), (12, 43, 70), (12, 71, 112),
   (12, 113, 166), (13, 14, 18), (13, 19, 22), (13, 23, 30), (13, 31, 42), (13, 43, 60), (13, 61, 88), (13, 89, 130),
   (13, 131, 153), (14, 15, 18), (14, 19, 28), (14, 29, 42), (14, 43, 66), (14, 67, 102), (14, 103, 142), (15, 16, 22),
   (15, 23, 36), (15, 37, 58), (15, 59, 100), (15, 101, 133), (16, 17, 28), (16, 29, 46), (16, 47, 78), (16, 79, 124)]

private def blocksH3 : List (ℕ × ℕ × ℕ) :=
  [(17, 18, 22), (17, 23, 30), (17, 31, 46), (17, 47, 70), (17, 71, 108), (17, 109, 117), (18, 19, 28), (18, 29, 42),
   (18, 43, 70), (18, 71, 111), (19, 20, 28), (19, 29, 40), (19, 41, 60), (19, 61, 88), (19, 89, 105), (20, 21, 30),
   (20, 31, 46), (20, 47, 70), (20, 71, 99), (21, 22, 30), (21, 31, 46), (21, 47, 72), (21, 73, 95), (22, 23, 36),
   (22, 37, 60), (22, 61, 90), (23, 24, 36), (23, 37, 58), (23, 59, 86), (24, 25, 36), (24, 37, 58), (24, 59, 83),
   (25, 26, 40), (25, 41, 66), (25, 67, 79), (26, 27, 42), (26, 43, 72), (26, 73, 76), (27, 28, 46), (27, 47, 74),
   (28, 29, 52), (28, 53, 71), (29, 30, 46), (29, 47, 68), (30, 31, 52), (30, 53, 66), (31, 32, 52), (31, 53, 64),
   (32, 33, 52), (32, 53, 62), (33, 34, 58), (33, 59, 60), (34, 35, 58), (35, 36, 57), (36, 37, 55), (37, 38, 54),
   (38, 39, 52), (39, 40, 51), (40, 41, 49), (41, 42, 48), (42, 43, 47), (43, 44, 46), (44, 45, 45)]

private def checkOneBlockH (t1 t2 t3 : List (ℕ × ℕ)) (blk : ℕ × ℕ × ℕ) : Bool :=
  let (n, a, b) := blk
  let m0 := if n == 7 then 5 else 3
  match lookupPiH t1 t2 t3 n, lookupPiH t1 t2 t3 m0, lookupPiH t1 t2 t3 (n * m0),
        lookupPiH t1 t2 t3 b, lookupPiH t1 t2 t3 (n * a) with
  | some pn, some pm0, some pnm0, some pb, some pna =>
    decide (pnm0 + pn * pb ≤ pna + pn * pm0)
  | _, _, _, _, _ => false

private lemma all_blocksH1_ok : blocksH1.all (checkOneBlockH tableH1 tableH2 tableH3) = true := by decide
private lemma all_blocksH2_ok : blocksH2.all (checkOneBlockH tableH1 tableH2 tableH3) = true := by decide
private lemma all_blocksH3_ok : blocksH3.all (checkOneBlockH tableH1 tableH2 tableH3) = true := by decide

private def isContigCover3 (n lo hi : ℕ) : List (ℕ × ℕ × ℕ) → Bool
  | [] => decide (hi < lo)
  | (n', a, b) :: rest =>
    n' == n && decide (a ≤ lo) && decide (lo ≤ b) && isContigCover3 n (b + 1) hi rest

private lemma isContigCover3_spec (n : ℕ) :
    ∀ (blks : List (ℕ × ℕ × ℕ)) (lo hi M : ℕ),
      isContigCover3 n lo hi blks = true →
      lo ≤ M → M ≤ hi →
      ∃ a b, (n, a, b) ∈ blks ∧ a ≤ M ∧ M ≤ b
  | [], lo, hi, M, h, hlo, hhi => by
    simp only [isContigCover3, decide_eq_true_eq] at h; omega
  | (n', a, b) :: rest, lo, hi, M, h, hlo, hhi => by
    simp only [isContigCover3, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨hn_eq, ha⟩, hb⟩, hrest⟩
    subst hn_eq
    by_cases hM : M ≤ b
    · exact ⟨a, b, List.mem_cons_self, by omega, hM⟩
    · obtain ⟨a', b', hmem, ha', hb'⟩ := isContigCover3_spec n' rest (b + 1) hi M hrest (by omega) hhi
      exact ⟨a', b', List.mem_cons_of_mem _ hmem, ha', hb'⟩

private def checkCoverH1 : Bool :=
  (List.range 8).all fun n =>
    if n < 3 || n == 5 then true
    else isContigCover3 n (n + 1) (1999 / n) (blocksH1.filter fun blk => blk.1 == n)

private def checkCoverH2 : Bool :=
  (List.range 17).all fun n =>
    if n < 8 then true
    else isContigCover3 n (n + 1) (1999 / n) (blocksH2.filter fun blk => blk.1 == n)

private def checkCoverH3 : Bool :=
  (List.range 45).all fun n =>
    if n < 17 then true
    else isContigCover3 n (n + 1) (1999 / n) (blocksH3.filter fun blk => blk.1 == n)

private lemma checkCoverH1_ok : checkCoverH1 = true := by decide
private lemma checkCoverH2_ok : checkCoverH2 = true := by decide
private lemma checkCoverH3_ok : checkCoverH3 = true := by decide

private lemma blockH_cert {n a b M : ℕ} (hn3 : 3 ≤ n)
    (hchk : checkOneBlockH tableH1 tableH2 tableH3 (n, a, b) = true) (ha : a ≤ M) (hb : M ≤ b) :
    OMA.S_oeis_a294508.rowMin n ≤ (OMA.S_oeis_a294508.f n M : WithTop ℤ) := by
  unfold checkOneBlockH at hchk
  dsimp only at hchk
  generalize hm0_eq : (if (n == 7) = true then 5 else 3) = m0 at hchk
  have hm0_1 : 1 ≤ m0 := by subst hm0_eq; split_ifs <;> omega
  have hm0_n : m0 ≤ n := by subst hm0_eq; split_ifs with h <;> simp_all
  cases h1 : lookupPiH tableH1 tableH2 tableH3 n with
  | none => simp [h1] at hchk
  | some pn =>
    cases h2 : lookupPiH tableH1 tableH2 tableH3 m0 with
    | none => simp [h1, h2] at hchk
    | some pm0 =>
      cases h3 : lookupPiH tableH1 tableH2 tableH3 (n * m0) with
      | none => simp [h1, h2, h3] at hchk
      | some pnm0 =>
        cases h4 : lookupPiH tableH1 tableH2 tableH3 b with
        | none => simp [h1, h2, h3, h4] at hchk
        | some pb =>
          cases h5 : lookupPiH tableH1 tableH2 tableH3 (n * a) with
          | none => simp [h1, h2, h3, h4, h5] at hchk
          | some pna =>
            simp only [h1, h2, h3, h4, h5, decide_eq_true_eq] at hchk
            have hpn := lookupPiH_spec h1
            have hpm0 := lookupPiH_spec h2
            have hpnm0 := lookupPiH_spec h3
            have hpb := lookupPiH_spec h4
            have hpna := lookupPiH_spec h5
            have hM_le : Nat.primeCounting M ≤ pb := hpb ▸ Nat.monotone_primeCounting hb
            have hna_le : pna ≤ Nat.primeCounting (n * M) :=
              hpna ▸ Nat.monotone_primeCounting (Nat.mul_le_mul_left n ha)
            refine goal_of_witness hm0_1 hm0_n ?_
            unfold OMA.S_oeis_a294508.f
            rw [hpn, hpm0, hpnm0]
            have h1z : (pnm0 : ℤ) + (pn : ℤ) * (pb : ℤ) ≤ (pna : ℤ) + (pn : ℤ) * (pm0 : ℤ) := by
              exact_mod_cast hchk
            have h2z : (Nat.primeCounting M : ℤ) ≤ pb := by exact_mod_cast hM_le
            have h3z : (pna : ℤ) ≤ Nat.primeCounting (n * M) := by exact_mod_cast hna_le
            nlinarith

private lemma case_H {n M : ℕ} (hn3 : 3 ≤ n) (hn5 : n ≠ 5) (hM : n < M) (hnM : n * M < 2000) :
    OMA.S_oeis_a294508.rowMin n ≤ (OMA.S_oeis_a294508.f n M : WithTop ℤ) := by
  have hn45 : n < 45 := by nlinarith
  have hM_le_hi : M ≤ 1999 / n := (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)
  by_cases h8 : n < 8
  · have hcov := List.all_eq_true.mp checkCoverH1_ok n (List.mem_range.mpr h8)
    have hcond : (n < 3 || n == 5) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne]; exact ⟨by omega, hn5⟩
    simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hcov
    obtain ⟨a, b, hmem_f, ha, hb⟩ := isContigCover3_spec n _ (n + 1) (1999 / n) M hcov (by omega) hM_le_hi
    exact blockH_cert hn3 (List.all_eq_true.mp all_blocksH1_ok (n, a, b) (List.mem_filter.mp hmem_f).1) ha hb
  by_cases h17 : n < 17
  · have hcov := List.all_eq_true.mp checkCoverH2_ok n (List.mem_range.mpr h17)
    simp only [h8, ↓reduceIte] at hcov
    obtain ⟨a, b, hmem_f, ha, hb⟩ := isContigCover3_spec n _ (n + 1) (1999 / n) M hcov (by omega) hM_le_hi
    exact blockH_cert hn3 (List.all_eq_true.mp all_blocksH2_ok (n, a, b) (List.mem_filter.mp hmem_f).1) ha hb
  · have hcov := List.all_eq_true.mp checkCoverH3_ok n (List.mem_range.mpr hn45)
    simp only [h17, ↓reduceIte] at hcov
    obtain ⟨a, b, hmem_f, ha, hb⟩ := isContigCover3_spec n _ (n + 1) (1999 / n) M hcov (by omega) hM_le_hi
    exact blockH_cert hn3 (List.all_eq_true.mp all_blocksH3_ok (n, a, b) (List.mem_filter.mp hmem_f).1) ha hb

/-! #### Final Assembly -/

private lemma main_proof : ∀ n : ℕ, 1 ≤ n → n ≠ 5 → ∀ M : ℕ, n < M →
    OMA.S_oeis_a294508.rowMin n ≤ (OMA.S_oeis_a294508.f n M : WithTop ℤ) := by
  intro n hn1 hn5 M hM
  -- Small n = 1, 2
  by_cases h1 : n = 1
  · subst h1; exact case_n1
  by_cases h2 : n = 2
  · subst h2; exact case_n2 hM
  have hn3 : 3 ≤ n := by omega
  -- Large n >= 409
  by_cases hge409 : 409 ≤ n
  · exact case_ge409 hge409 hM
  have hn408 : n ≤ 408 := by omega
  -- Tiny product n * M < 2000
  by_cases hsmall : n * M < 2000
  · exact case_H hn3 hn5 hM hsmall
  have hnM2000 : 2000 ≤ n * M := by omega
  -- Special cases n = 6, 7 (covered completely by blocks + analytic tail)
  by_cases h6 : n = 6
  · subst h6
    by_cases hM1000 : 1000 ≤ M
    · exact case_E_m1 (p := 3) (aM := 3) (bM := 0) (cM := 3) (an := 1) (bn := 1) (cn := 0) (kn := 1)
        (u0 := 6.907) (a_hi := 1.792) (by norm_num) (by omega) hnM2000 (by decide)
        (by omega) (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact blocks_cover_aux (m0 := 3) (r := 1) (by norm_num) (by norm_num) (by decide)
        (coversRange_spec cov_n6 (by omega) (by omega))
  by_cases h7 : n = 7
  · subst h7
    by_cases hM2500 : 2500 ≤ M
    · exact case_n7_ge2500 hM2500
    · exact blocks_cover_aux (m0 := 5) (r := -1) (by norm_num) (by norm_num) (by decide)
        (coversRange_spec cov_n7 (by omega) (by omega))
  -- Remaining M <= 408 (note n * M >= 2000 and M <= 408 and n != 5, 6, 7 implies n >= 8!)
  by_cases hM408 : M ≤ 408
  · have hn5' : 5 ≤ n := by nlinarith
    exact case_G (by omega) hM hM408 hnM2000
  have hM409 : 409 ≤ M := by omega
  -- Medium 25 <= n <= 408 with M >= 409
  by_cases hn25 : 25 ≤ n
  · exact case_25_408_ge409 hn25 hn408 hM409
  -- Remaining n in {3, 4, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24}
  have hn24 : n ≤ 24 := by omega
  interval_cases n
  · -- n = 3
    by_cases hM8200 : 8200 ≤ M
    · exact case_n3_ge8200 hM8200
    · exact blocks_cover_aux (m0 := 3) (r := 0) (by norm_num) (by norm_num) (by decide)
        (coversRange_spec cov_n3 (by omega) (by omega))
  · -- n = 4 (note 4 * M >= 2000 => M >= 500!)
    exact case_E_m1 (p := 2) (aM := 2) (bM := 0) (cM := 3) (an := 2) (bn := 0) (cn := 0) (kn := 1)
      (u0 := 6.214) (a_hi := 1.387) (by norm_num) hM409 hnM2000 (by decide)
      (by omega) (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact absurd rfl hn5
  · exact absurd rfl h6
  · exact absurd rfl h7
  · -- n = 8
    by_cases hM1650 : 1650 ≤ M
    · exact case_E_m1 (p := 4) (aM := 2) (bM := 4) (cM := 1) (an := 3) (bn := 0) (cn := 0) (kn := 1)
        (u0 := 7.389) (a_hi := 2.080) (by norm_num) hM409 hnM2000 (by decide)
        (by omega) (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact blocks_cover_aux (m0 := 3) (r := 1) (by norm_num) (by norm_num) (by decide)
        (coversRange_spec cov_n8 (by omega) (by omega))
  · -- n = 9
    exact case_E_m1 (p := 4) (aM := 0) (bM := 4) (cM := 1) (an := 0) (bn := 2) (cn := 0) (kn := 1)
      (u0 := 6.003) (a_hi := 2.198) (by norm_num) hM409 hnM2000 (by decide)
      (by omega) (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · -- n = 10
    exact case_E_m1 (p := 4) (aM := 0) (bM := 4) (cM := 1) (an := 1) (bn := 0) (cn := 1) (kn := 1)
      (u0 := 6.003) (a_hi := 2.303) (by norm_num) hM409 hnM2000 (by decide)
      (by omega) (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · -- n = 11
    by_cases hM720 : 720 ≤ M
    · exact case_E_m1 (p := 5) (aM := 4) (bM := 2) (cM := 1) (an := 0) (bn := 0) (cn := 3) (kn := 2)
        (u0 := 6.578) (a_hi := 2.415) (by norm_num) hM409 hnM2000 (by decide)
        (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact blocks_cover_aux (m0 := 3) (r := 1) (by norm_num) (by norm_num) (by decide)
        (coversRange_spec cov_n11 (by omega) (by omega))
  · -- n = 12
    exact case_E_m1 (p := 5) (aM := 0) (bM := 4) (cM := 1) (an := 2) (bn := 1) (cn := 0) (kn := 1)
      (u0 := 6.003) (a_hi := 2.485) (by norm_num) hM409 hnM2000 (by decide)
      (by omega) (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · -- n = 13
    by_cases hM1000 : 1000 ≤ M
    · exact case_n13_ge1000 hM1000
    · exact blocks_cover_aux (m0 := 3) (r := 0) (by norm_num) (by norm_num) (by decide)
        (coversRange_spec cov_n13 (by omega) (by omega))
  · -- n = 14
    by_cases hM500 : 500 ≤ M
    · exact case_E_m1 (p := 6) (aM := 2) (bM := 0) (cM := 3) (an := 3) (bn := 0) (cn := 2) (kn := 2)
        (u0 := 6.214) (a_hi := 2.650) (by norm_num) hM409 hnM2000 (by decide)
        (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact blocks_cover_aux (m0 := 3) (r := 1) (by norm_num) (by norm_num) (by decide)
        (coversRange_spec cov_n14 (by omega) (by omega))
  · -- n = 15
    exact case_E_m1 (p := 6) (aM := 0) (bM := 4) (cM := 1) (an := 0) (bn := 1) (cn := 1) (kn := 1)
      (u0 := 6.003) (a_hi := 2.709) (by norm_num) hM409 hnM2000 (by decide)
      (by omega) (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · -- n = 16
    exact case_E_m1 (p := 6) (aM := 0) (bM := 4) (cM := 1) (an := 4) (bn := 0) (cn := 0) (kn := 1)
      (u0 := 6.003) (a_hi := 2.773) (by norm_num) hM409 hnM2000 (by decide)
      (by omega) (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · -- n = 17
    exact case_E_m1 (p := 7) (aM := 0) (bM := 4) (cM := 1) (an := 3) (bn := 0) (cn := 4) (kn := 3)
      (u0 := 6.003) (a_hi := 2.840) (by norm_num) hM409 hnM2000 (by decide)
      (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · -- n = 18
    exact case_E_m1 (p := 7) (aM := 0) (bM := 4) (cM := 1) (an := 1) (bn := 2) (cn := 0) (kn := 1)
      (u0 := 6.003) (a_hi := 2.891) (by norm_num) hM409 hnM2000 (by decide)
      (by omega) (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · -- n = 19
    by_cases hM540 : 540 ≤ M
    · exact case_n19_ge540 hM540
    · exact blocks_cover_aux (m0 := 3) (r := 0) (by norm_num) (by norm_num) (by decide)
        (coversRange_spec cov_n19 (by omega) (by omega))
  · -- n = 20
    exact case_E_m1 (p := 8) (aM := 0) (bM := 4) (cM := 1) (an := 2) (bn := 0) (cn := 1) (kn := 1)
      (u0 := 6.003) (a_hi := 2.996) (by norm_num) hM409 hnM2000 (by decide)
      (by omega) (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · -- n = 21
    exact case_E_m1 (p := 8) (aM := 0) (bM := 4) (cM := 1) (an := 3) (bn := 1) (cn := 0) (kn := 1)
      (u0 := 6.003) (a_hi := 3.179) (by norm_num) hM409 hnM2000 (by decide)
      (by omega) (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · -- n = 22
    exact case_E_m1 (p := 8) (aM := 0) (bM := 4) (cM := 1) (an := 3) (bn := 1) (cn := 0) (kn := 1)
      (u0 := 6.003) (a_hi := 3.179) (by norm_num) hM409 hnM2000 (by decide)
      (by omega) (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · -- n = 23
    exact case_E_m1 (p := 9) (aM := 0) (bM := 4) (cM := 1) (an := 3) (bn := 1) (cn := 0) (kn := 1)
      (u0 := 6.003) (a_hi := 3.179) (by norm_num) hM409 hnM2000 (by decide)
      (by omega) (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · -- n = 24
    exact case_E_m1 (p := 9) (aM := 0) (bM := 4) (cM := 1) (an := 3) (bn := 1) (cn := 0) (kn := 1)
      (u0 := 6.003) (a_hi := 3.179) (by norm_num) hM409 hnM2000 (by decide)
      (by omega) (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end OEIS_A294508_Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a294508.main :=
  OEIS_A294508_Proof.main_proof

