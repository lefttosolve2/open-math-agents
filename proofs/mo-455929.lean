import OMAStatements.S_mo_455929
import Mathlib

namespace OdeAux

theorem sqrt_lip (c : ℝ) (hc : 0 < c) :
    LipschitzWith (Real.toNNReal (1 / (2 * Real.sqrt c))) (fun y : ℝ => Real.sqrt (|y| + c)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [Real.dist_eq]
  rw [Real.coe_toNNReal _ (by positivity)]
  have hsc := Real.sqrt_pos.mpr hc
  have ha : Real.sqrt c ≤ Real.sqrt (|x| + c) := Real.sqrt_le_sqrt (by linarith [abs_nonneg x])
  have hb : Real.sqrt c ≤ Real.sqrt (|y| + c) := Real.sqrt_le_sqrt (by linarith [abs_nonneg y])
  have hx2 := Real.sq_sqrt (show 0 ≤ |x| + c by positivity)
  have hy2 := Real.sq_sqrt (show 0 ≤ |y| + c by positivity)
  set a := Real.sqrt (|x| + c)
  set b := Real.sqrt (|y| + c)
  have key : |a - b| * (a + b) ≤ |x - y| := by
    have e : |a - b| * (a + b) = |(a - b) * (a + b)| := by
      rw [abs_mul, abs_of_pos (show 0 < a + b by linarith)]
    rw [e, show (a - b) * (a + b) = a ^ 2 - b ^ 2 by ring, hx2, hy2,
      show |x| + c - (|y| + c) = |x| - |y| by ring]
    exact abs_abs_sub_abs_le_abs_sub x y
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
  calc |a - b| * (2 * Real.sqrt c) ≤ |a - b| * (a + b) :=
        mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    _ ≤ |x - y| := key

theorem sqrt_add_le (a c : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c) :
    Real.sqrt (a + c) ≤ Real.sqrt a + Real.sqrt c := by
  have h1 := Real.sq_sqrt ha
  have h2 := Real.sq_sqrt hc
  have h3 := Real.sqrt_nonneg a
  have h4 := Real.sqrt_nonneg c
  calc Real.sqrt (a + c) ≤ Real.sqrt ((Real.sqrt a + Real.sqrt c) ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [mul_nonneg h3 h4])
    _ = Real.sqrt a + Real.sqrt c := Real.sqrt_sq (by positivity)

end OdeAux

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_455929.main := by
  set c : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hc_def
  have hc : ∀ n, 0 < c n := fun n => by rw [hc_def]; positivity
  refine ⟨fun y => Real.sqrt |y|,
    fun n y => Real.sqrt (|y| + c n) - (if n % 2 = 0 then Real.sqrt (c n) else 0),
    fun n t => if n % 2 = 0 then 0 else Real.sqrt (c n) * t + t ^ 2 / 4, ?_, ?_, ?_, ?_⟩
  · intro n
    refine ⟨Real.toNNReal (1 / (2 * Real.sqrt (c n))), ?_⟩
    have h := OdeAux.sqrt_lip (c n) (hc n)
    exact LipschitzWith.of_dist_le_mul fun x y => by
      rw [dist_sub_right]; exact h.dist_le_mul x y
  · intro K _
    apply TendstoUniformly.tendstoUniformlyOn
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have ht : Tendsto (fun n : ℕ => Real.sqrt (c n)) atTop (𝓝 0) := by
      have := (Real.continuous_sqrt.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
      rw [Real.sqrt_zero] at this
      exact this
    filter_upwards [ht.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 2 by linarith))] with n hn
    intro y
    rw [Real.dist_eq]
    have h1 : Real.sqrt |y| ≤ Real.sqrt (|y| + c n) := Real.sqrt_le_sqrt (by linarith [hc n])
    have h2 := OdeAux.sqrt_add_le |y| (c n) (abs_nonneg y) (hc n).le
    have h3 := Real.sqrt_nonneg (c n)
    rw [abs_lt]
    split_ifs <;> constructor <;> linarith
  · intro n
    rcases Nat.mod_two_eq_zero_or_one n with hn | hn
    · have hY : (fun t : ℝ => if n % 2 = 0 then (0 : ℝ) else Real.sqrt (c n) * t + t ^ 2 / 4) =
          fun _ => 0 := funext fun t => if_pos hn
      refine ⟨if_pos hn, fun t _ => ?_⟩
      simp only []
      rw [hY]
      simp only [if_pos hn, abs_zero, zero_add, sub_self]
      exact hasDerivWithinAt_const _ _ _
    · have hn' : ¬ n % 2 = 0 := by omega
      have hY : (fun t : ℝ => if n % 2 = 0 then (0 : ℝ) else Real.sqrt (c n) * t + t ^ 2 / 4) =
          fun t => Real.sqrt (c n) * t + t ^ 2 / 4 := funext fun t => if_neg hn'
      refine ⟨by simp [hn'], fun t ht => ?_⟩
      simp only []
      rw [hY]
      simp only [if_neg hn', sub_zero]
      have hd : HasDerivAt (fun t => Real.sqrt (c n) * t + t ^ 2 / 4)
          (Real.sqrt (c n) + t / 2) t := by
        have := ((hasDerivAt_id t).const_mul (Real.sqrt (c n))).add
          ((hasDerivAt_pow 2 t).div_const 4)
        refine this.congr_deriv ?_
        ring
      refine hd.hasDerivWithinAt.congr_deriv ?_
      symm
      have h0 : 0 ≤ Real.sqrt (c n) * t + t ^ 2 / 4 := by
        have := Real.sqrt_nonneg (c n)
        have := ht.1
        positivity
      rw [abs_of_nonneg h0]
      have hs := Real.sq_sqrt (hc n).le
      rw [show Real.sqrt (c n) * t + t ^ 2 / 4 + c n = (Real.sqrt (c n) + t / 2) ^ 2 by
        nlinarith [hs]]
      exact Real.sqrt_sq (by have := Real.sqrt_nonneg (c n); have := ht.1; positivity)
  · rintro ⟨y, hy⟩
    rw [Metric.tendsto_atTop] at hy
    obtain ⟨N, hN⟩ := hy (1 / 8) (by norm_num)
    have h1 := hN (2 * N) (by omega)
    have h2 := hN (2 * N + 1) (by omega)
    have e1 : (2 * N) % 2 = 0 := by omega
    have e2 : ¬ (2 * N + 1) % 2 = 0 := by omega
    simp only [e1, e2, if_true, if_false] at h1 h2
    rw [Real.dist_eq, abs_lt] at h1 h2
    have := Real.sqrt_nonneg (c (2 * N + 1))
    nlinarith
