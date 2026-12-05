import OMAStatements.S_mo_166285
open OMA.S_mo_166285
open Filter
open scoped Topology
namespace OMAAux_S_mo_166285

theorem main_aux : ∀ (a : ℕ → ℝ) (L : ℝ), (∀ x : ℝ, Summable fun k => a k * x ^ k) →
    Tendsto (fun x : ℝ => ∑' k, a k * x ^ k) atTop (𝓝 L) →
    Tendsto (approximation a) atTop (𝓝 L)  := by
  intro a L hs hL
  classical
  have hr : ∀ n, (∀ k > n, |a k| * (2 * (radius a n : ℝ)) ^ k ≤ 1) ∧
      ∀ r ≤ n, (∀ k > n, |a k| * (2 * (r:ℝ)) ^ k ≤ 1) → r ≤ radius a n := by
    intro n
    unfold radius
    constructor
    · refine Finset.sup_induction (p := fun m : ℕ => ∀ k > n, |a k| * (2 * (m:ℝ)) ^ k ≤ 1) ?_ ?_ ?_
      · intro k hk
        simp [zero_pow (show k ≠ 0 by omega)]
      · intro x hx y hy
        rcases le_total x y with h | h
        · rw [sup_of_le_right h]; exact hy
        · rw [sup_of_le_left h]; exact hx
      · intro b hb
        exact (Finset.mem_filter.mp hb).2
    · intro r hr h
      exact Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h⟩)
  have htop : Tendsto (radius a) atTop atTop := by
    rw [tendsto_atTop]
    intro R
    have h1 := (hs (2 * R)).tendsto_atTop_zero
    have h2 : ∀ᶠ k in atTop, |a k * (2 * (R:ℝ)) ^ k| ≤ 1 := by
      have := h1.abs
      rw [abs_zero] at this
      exact this.eventually_le_const zero_lt_one
    obtain ⟨N, hN⟩ := eventually_atTop.mp h2
    filter_upwards [eventually_ge_atTop N, eventually_ge_atTop R] with n hn hn'
    refine (hr n).2 R hn' (fun k hk => ?_)
    have := hN k (by omega)
    rwa [abs_mul, abs_pow, abs_of_nonneg (by positivity : (0:ℝ) ≤ 2 * R)] at this
  have herr : ∀ n, ‖approximation a n - ∑' k, a k * (radius a n : ℝ) ^ k‖ ≤ (1/2 : ℝ) ^ n := by
    intro n
    have h1 := (hs (radius a n)).sum_add_tsum_nat_add (n+1)
    unfold approximation
    rw [← h1, sub_add_cancel_left, norm_neg]
    have h2 : HasSum (fun k => (1/2 : ℝ) ^ (k+(n+1))) ((1/2) ^ n) := by
      have h3 := hasSum_geometric_two.mul_left ((1/2:ℝ) ^ (n+1))
      have e1 : (1/2:ℝ) ^ (n+1) * 2 = (1/2) ^ n := by rw [pow_succ]; ring
      have e2 : (fun k => (1/2:ℝ) ^ (n+1) * (1/2) ^ k) = fun k => (1/2 : ℝ) ^ (k+(n+1)) := by
        funext k; ring
      rwa [e1, e2] at h3
    refine tsum_of_norm_bounded h2 (fun k => ?_)
    have h4 := (hr n).1 (k+(n+1)) (by omega)
    rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_of_nonneg (Nat.cast_nonneg _)]
    rw [div_pow, one_pow, le_div_iff₀ (by positivity)]
    rw [mul_pow] at h4
    linear_combination h4
  have h5 : Tendsto (fun n => approximation a n - ∑' k, a k * (radius a n : ℝ) ^ k) atTop (𝓝 0) :=
    squeeze_zero_norm herr (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  have h6 := h5.add (hL.comp (tendsto_natCast_atTop_atTop.comp htop))
  simpa [Function.comp_def] using h6
end OMAAux_S_mo_166285

theorem OMA.solution : type_of% @OMA.S_mo_166285.main := by exact @OMAAux_S_mo_166285.main_aux
