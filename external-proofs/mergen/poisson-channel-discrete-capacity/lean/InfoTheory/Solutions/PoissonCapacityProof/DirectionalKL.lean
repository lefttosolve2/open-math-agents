import InfoTheory.Solutions.PoissonCapacityProof.ConditionalEntropy

namespace InfoTheory.Solutions.PoissonChannelDiscreteCapacity

open InfoTheory.Problems.PoissonChannelDiscreteCapacity

/-- The Poisson relative-entropy series has its usual closed form, including
when its source is concentrated at zero. -/
theorem poisson_relative_hasSum {x z : ℝ} (hx : 0 ≤ x) (hxz : x ≤ z) :
    HasSum (fun y : ℕ => poissonTrans 0 x y *
      (Real.log (poissonTrans 0 x y) - Real.log (poissonTrans 0 z y)))
      (z - x + x * Real.log (x / z)) := by
  rcases hx.eq_or_lt with rfl | hxpos
  · simp only [sub_zero, zero_mul, add_zero]
    have h := (poisson_hasSum_one (x := 0) le_rfl).mul_right z
    rw [one_mul] at h
    apply h.congr_fun
    rintro (y | y) <;> simp [poisson_formula]
  · have hzpos := hxpos.trans_le hxz
    have h := ((poisson_hasSum_one hx).mul_right (z - x)).add
      ((poisson_hasSum_mean hx).mul_right (Real.log (x / z)))
    rw [one_mul] at h
    apply h.congr_fun
    intro y
    rw [poisson_log hxpos, poisson_log hzpos, Real.log_div hxpos.ne' hzpos.ne']
    ring

/-- Relative entropy in the direction from the smaller mean to the larger one
is bounded by three times the squared distance in square-root coordinates. -/
theorem poisson_relative_tsum_le {x z : ℝ} (hx : 0 ≤ x) (hxz : x ≤ z) :
    (∑' y : ℕ, poissonTrans 0 x y *
      (Real.log (poissonTrans 0 x y) - Real.log (poissonTrans 0 z y))) ≤
      3 * (Real.sqrt z - Real.sqrt x) ^ 2 := by
  rw [(poisson_relative_hasSum hx hxz).tsum_eq]
  rcases hx.eq_or_lt with rfl | hxpos
  · simp only [sub_zero, zero_mul, add_zero, Real.sqrt_zero, Real.sq_sqrt hxz]
    linarith
  · have hzpos := hxpos.trans_le hxz
    let s := Real.sqrt x
    let t := Real.sqrt z
    change z - x + x * Real.log (x / z) ≤ 3 * (t - s) ^ 2
    have hs : 0 < s := Real.sqrt_pos.2 hxpos
    have ht : 0 < t := Real.sqrt_pos.2 hzpos
    have hss : s ^ 2 = x := Real.sq_sqrt hx
    have htt : t ^ 2 = z := Real.sq_sqrt hzpos.le
    have hst : s ≤ t := Real.sqrt_le_sqrt hxz
    have hratio : x / z = (s / t) ^ 2 := by rw [div_pow, hss, htt]
    have hlog := Real.log_le_sub_one_of_pos (div_pos hs ht)
    have hdiv : s / t ≤ 1 := (div_le_one ht).2 hst
    calc
      _ = z - x + x * (2 * Real.log (s / t)) := by rw [hratio, Real.log_pow]; norm_num
      _ ≤ z - x + x * (2 * (s / t - 1)) := by gcongr
      _ = (t - s) ^ 2 * (1 + 2 * (s / t)) := by
        rw [← hss, ← htt]
        field_simp [ht.ne']
        ring
      _ ≤ (t - s) ^ 2 * 3 := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        linarith
      _ = _ := mul_comm _ _

end InfoTheory.Solutions.PoissonChannelDiscreteCapacity
