import OMAStatements.S_mo_292095
import Mathlib

namespace OMA.S_mo_292095

lemma exp_sub_ne (x : ℝ) (hx : x ≠ 0) : Real.exp x - 1 ≠ 0 := by
  intro h
  have : Real.exp x = 1 := by linarith
  rw [Real.exp_eq_one_iff] at this
  exact hx this

lemma step (x : ℝ) (hx : x ≠ 0) :
    1 / (Real.exp x + 1) = 1 / (Real.exp x - 1) - 2 / (Real.exp (2 * x) - 1) := by
  have h1 := exp_sub_ne x hx
  have h2 : Real.exp x + 1 ≠ 0 := by positivity
  have h3 : Real.exp (2 * x) = Real.exp x ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  have h4 : Real.exp (2 * x) - 1 = (Real.exp x - 1) * (Real.exp x + 1) := by rw [h3]; ring
  rw [h4]
  field_simp
  ring

lemma fin_id (t : ℝ) (ht : t ≠ 0) (n : ℕ) :
    ∑ k ∈ Finset.range n, (1 / (2 : ℝ) ^ (k + 1)) * (1 / (Real.exp (t / 2 ^ (k + 1)) + 1)) =
        (1 / (2 : ℝ) ^ n) * (1 / (Real.exp (t / 2 ^ n) - 1)) - 1 / (Real.exp t - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have hx : t / 2 ^ (n + 1) ≠ 0 := by positivity
    have e : (2 : ℝ) * (t / 2 ^ (n + 1)) = t / 2 ^ n := by rw [pow_succ]; field_simp
    rw [step _ hx, e]
    have : (1 / (2 : ℝ) ^ (n + 1)) = (1 / 2 ^ n) * (1 / 2) := by rw [pow_succ]; field_simp
    rw [this]
    ring

lemma slope_lim : Filter.Tendsto (fun x : ℝ => x / (Real.exp x - 1)) (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
  have h := (Real.hasDerivAt_exp 0).tendsto_slope_zero
  have h2 : Filter.Tendsto (fun x : ℝ => (Real.exp x - 1) / x) (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
    simpa [div_eq_inv_mul] using h
  have := h2.inv₀ (by norm_num)
  rw [inv_one] at this
  refine this.congr (fun x => ?_)
  simp [inv_div]

lemma inf_sum (t : ℝ) (ht : 0 < t) :
    HasSum (fun k : ℕ => (1 / (2 : ℝ) ^ (k + 1)) * (1 / (Real.exp (t / 2 ^ (k + 1)) + 1)))
        (1 / t - 1 / (Real.exp t - 1)) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => by positivity)]
  have hfin : ∀ n, ∑ k ∈ Finset.range n, (1 / (2 : ℝ) ^ (k + 1)) *
      (1 / (Real.exp (t / 2 ^ (k + 1)) + 1)) =
      (1 / t) * ((t / 2 ^ n) / (Real.exp (t / 2 ^ n) - 1)) - 1 / (Real.exp t - 1) := by
    intro n
    rw [fin_id t ht.ne' n]
    have : (t / 2 ^ n) ≠ 0 := by positivity
    field_simp
  simp_rw [hfin]
  have hx : Filter.Tendsto (fun n : ℕ => t / (2 : ℝ) ^ n) Filter.atTop (nhdsWithin 0 {0}ᶜ) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Filter.Eventually.of_forall (fun n => by simp; positivity)⟩
    have : Filter.Tendsto (fun n : ℕ => ((1 : ℝ) / 2) ^ n) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have := this.const_mul t
    simpa [div_eq_mul_inv, inv_pow] using this
  have := ((slope_lim.comp hx).const_mul (1 / t)).sub_const (1 / (Real.exp t - 1))
  simpa using this

end OMA.S_mo_292095

open OMA.S_mo_292095 in
theorem OMA.solution : type_of% @OMA.S_mo_292095.main :=
  ⟨fun t ht n => fin_id t ht n, fun t ht => inf_sum t ht⟩
