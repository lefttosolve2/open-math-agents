import OMAStatements.S_mse_4507749
import Mathlib

/-!
# Proof of MSE 4507749

We prove `OMA.S_mse_4507749.main`: by rewriting each term `zeta (n + 2) / (n + 2)!` as an
infinite sum over `k : ℕ`, converting `ENNReal.ofReal` of the nonnegative series into an
`ENNReal` `tsum` via `ENNReal.ofReal_tsum_of_nonneg`, applying `ENNReal.tsum_comm` (Tonelli's
theorem on `ℕ × ℕ`), and evaluating the inner `n`-sum to `exp (1 / (k + 1)) - 1 - 1 / (k + 1)`
by peeling off the `0`-th and `1`-st terms of the exponential power series.
-/

namespace OMA.P_mse_4507749

open OMA.S_mse_4507749
open scoped ENNReal

private lemma summable_zeta_term (n : ℕ) :
    Summable (fun k : ℕ => 1 / ((k : ℝ) + 1) ^ (n + 2)) := by
  have h1 : Summable (fun m : ℕ => 1 / (m : ℝ) ^ (n + 2)) :=
    Real.summable_one_div_nat_pow.mpr (by omega)
  simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr h1

private lemma exp_eq_tsum_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x = ∑' m : ℕ, x ^ m / (Nat.factorial m : ℝ) := by
  have hs : Summable (fun m : ℕ => x ^ m / (Nat.factorial m : ℝ)) :=
    Real.summable_pow_div_factorial x
  let S : ℕ → ℝ → ℝ := fun n t => ∑ m ∈ Finset.range n, t ^ m / (Nat.factorial m : ℝ)
  have hS_deriv : ∀ n : ℕ, ∀ t : ℝ, HasDerivAt (S (n + 1)) (S n t) t := by
    intro n t
    induction n with
    | zero =>
      simpa [S] using hasDerivAt_const t (1 : ℝ)
    | succ n ih =>
      have heq : S (n + 2) = fun u => S (n + 1) u + u ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) := by
        ext u
        exact Finset.sum_range_succ (fun m => u ^ m / (Nat.factorial m : ℝ)) (n + 1)
      rw [heq]
      have hterm : HasDerivAt (fun u : ℝ => u ^ (n + 1) / (Nat.factorial (n + 1) : ℝ))
          (t ^ n / (Nat.factorial n : ℝ)) t := by
        have hp := (hasDerivAt_pow (n + 1) t).div_const (Nat.factorial (n + 1) : ℝ)
        have hfac : ((n + 1 : ℕ) : ℝ) * t ^ n / (Nat.factorial (n + 1) : ℝ) =
            t ^ n / (Nat.factorial n : ℝ) := by
          rw [Nat.factorial_succ, Nat.cast_mul]
          have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp [hn1]
        rwa [Nat.add_sub_cancel, hfac] at hp
      have hadd := ih.add hterm
      have heqS : S n t + t ^ n / (Nat.factorial n : ℝ) = S (n + 1) t :=
        (Finset.sum_range_succ (fun m => t ^ m / (Nat.factorial m : ℝ)) n).symm
      rwa [heqS] at hadd
  have hS_ge : ∀ n : ℕ, Real.exp x * (1 - x ^ (n + 1) / (Nat.factorial n : ℝ)) ≤ S (n + 1) x := by
    intro n
    rcases eq_or_lt_of_le hx0 with rfl | hx_pos
    · simp [S, Finset.sum_range_succ']
    · let f : ℝ → ℝ := fun t => Real.exp (-t) * S (n + 1) t
      have hf_deriv : ∀ t : ℝ,
          HasDerivAt f (-Real.exp (-t) * (t ^ n / (Nat.factorial n : ℝ))) t := by
        intro t
        have hexp : HasDerivAt (fun u : ℝ => Real.exp (-u)) (-Real.exp (-t)) t := by
          simpa using ((hasDerivAt_id' t).neg).exp
        have hmul := hexp.mul (hS_deriv n t)
        have hder : -Real.exp (-t) * S (n + 1) t + Real.exp (-t) * S n t =
            -Real.exp (-t) * (t ^ n / (Nat.factorial n : ℝ)) := by
          have hsuc : S (n + 1) t = S n t + t ^ n / (Nat.factorial n : ℝ) :=
            Finset.sum_range_succ (fun m => t ^ m / (Nat.factorial m : ℝ)) n
          rw [hsuc]; ring
        rwa [hder] at hmul
      have hcont : ContinuousOn f (Set.Icc 0 x) :=
        fun t _ => (hf_deriv t).continuousAt.continuousWithinAt
      have hdiff : ∀ t ∈ Set.Ioo 0 x,
          HasDerivAt f (-Real.exp (-t) * (t ^ n / (Nat.factorial n : ℝ))) t :=
        fun t _ => hf_deriv t
      rcases exists_hasDerivAt_eq_slope f _ hx_pos hcont hdiff with ⟨c, ⟨hc0, hcx⟩, hslope⟩
      have hf0 : f 0 = 1 := by
        simp [f, S, Finset.sum_range_succ']
      have hfc_ge : -(x ^ n / (Nat.factorial n : ℝ)) ≤
          -Real.exp (-c) * (c ^ n / (Nat.factorial n : ℝ)) := by
        have hexp_c : Real.exp (-c) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        have hpow_c : c ^ n ≤ x ^ n := pow_le_pow_left₀ hc0.le hcx.le n
        have hdiv_c : c ^ n / (Nat.factorial n : ℝ) ≤ x ^ n / (Nat.factorial n : ℝ) :=
          div_le_div_of_nonneg_right hpow_c (by positivity)
        have hmul_c : Real.exp (-c) * (c ^ n / (Nat.factorial n : ℝ)) ≤
            1 * (x ^ n / (Nat.factorial n : ℝ)) :=
          mul_le_mul hexp_c hdiv_c (by positivity) (by norm_num)
        linarith
      have hfx : 1 - x ^ (n + 1) / (Nat.factorial n : ℝ) ≤ f x := by
        rw [sub_zero, eq_div_iff hx_pos.ne'] at hslope
        have h1 : x * (-(x ^ n / (Nat.factorial n : ℝ))) ≤ f x - f 0 := by
          rw [← hslope, mul_comm x _]
          exact mul_le_mul_of_nonneg_right hfc_ge hx_pos.le
        rw [hf0] at h1
        have hpow_x : x * (x ^ n / (Nat.factorial n : ℝ)) = x ^ (n + 1) / (Nat.factorial n : ℝ) := by
          rw [pow_succ']; ring
        linarith
      have hmul := mul_le_mul_of_nonneg_left hfx (Real.exp_pos x).le
      have hfx_eq : Real.exp x * f x = S (n + 1) x := by
        dsimp [f]
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      linarith [hmul, hfx_eq]
  have htend_S : Filter.Tendsto (fun n : ℕ => S (n + 1) x) Filter.atTop
      (nhds (∑' m : ℕ, x ^ m / (Nat.factorial m : ℝ))) :=
    (hs.hasSum.tendsto_sum_nat).comp (Filter.tendsto_add_atTop_nat 1)
  have htend_ub : Filter.Tendsto (fun n : ℕ => S (n + 1) x) Filter.atTop (nhds (Real.exp x)) := by
    have hinv : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / (Nat.factorial n : ℝ)) Filter.atTop (nhds 0) := by
      have hg : Filter.Tendsto (fun n : ℕ => if n = 0 then (1 : ℝ) else 1 / (n : ℝ))
          Filter.atTop (nhds 0) := by
        refine ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop).congr' ?_
        exact Filter.eventually_atTop.mpr ⟨1, fun n hn => by simp [Nat.ne_of_gt hn]⟩
      refine squeeze_zero (fun _ => by positivity) (fun n => ?_) hg
      rcases eq_or_ne n 0 with rfl | hn
      · norm_num
      · simp only [hn, ↓reduceIte]
        exact one_div_le_one_div_of_le (by exact_mod_cast Nat.pos_of_ne_zero hn)
          (by exact_mod_cast Nat.self_le_factorial n)
    have hpow_tend : Filter.Tendsto (fun n : ℕ => x ^ (n + 1) / (Nat.factorial n : ℝ))
        Filter.atTop (nhds 0) := by
      refine squeeze_zero (fun _ => by positivity) (fun n => ?_) hinv
      have hp1 : x ^ (n + 1) ≤ 1 := pow_le_one₀ hx0 hx1
      exact div_le_div_of_nonneg_right hp1 (by positivity)
    have hlb : Filter.Tendsto (fun n : ℕ => Real.exp x * (1 - x ^ (n + 1) / (Nat.factorial n : ℝ)))
        Filter.atTop (nhds (Real.exp x)) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hpow_tend).const_mul (Real.exp x)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlb tendsto_const_nhds hS_ge
      (fun n => Real.sum_le_exp_of_nonneg hx0 (n + 1))
  exact tendsto_nhds_unique htend_ub htend_S

private lemma inner_exp_rem (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (∑' n : ℕ, x ^ (n + 2) / (Nat.factorial (n + 2) : ℝ)) = Real.exp x - 1 - x := by
  have hs0 : Summable (fun m : ℕ => x ^ m / (Nat.factorial m : ℝ)) :=
    Real.summable_pow_div_factorial x
  have hs1 : Summable (fun m : ℕ => x ^ (m + 1) / (Nat.factorial (m + 1) : ℝ)) :=
    (summable_nat_add_iff 1).mpr hs0
  have hexp : Real.exp x = ∑' m : ℕ, x ^ m / (Nat.factorial m : ℝ) :=
    exp_eq_tsum_nonneg hx0 hx1
  rw [hexp, hs0.tsum_eq_zero_add, hs1.tsum_eq_zero_add]
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, zero_add, pow_one,
    Nat.factorial_one]
  ring_nf

private lemma main_aux :
    (∑' n : ℕ, ENNReal.ofReal (zeta (n + 2) / (Nat.factorial (n + 2) : ℝ))) =
      ∑' k : ℕ, ENNReal.ofReal (Real.exp (1 / ((k : ℝ) + 1)) - 1 - 1 / ((k : ℝ) + 1)) := by
  have hterm_eq : ∀ n : ℕ,
      ENNReal.ofReal (zeta (n + 2) / (Nat.factorial (n + 2) : ℝ)) =
        ∑' k : ℕ, ENNReal.ofReal ((1 / ((k : ℝ) + 1) ^ (n + 2)) / (Nat.factorial (n + 2) : ℝ)) := by
    intro n
    unfold zeta
    rw [← tsum_div_const]
    refine ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) ?_
    exact (summable_zeta_term n).div_const _
  simp_rw [hterm_eq]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun k => ?_
  let x : ℝ := 1 / ((k : ℝ) + 1)
  have hinner : ∀ n : ℕ,
      (1 / ((k : ℝ) + 1) ^ (n + 2)) / (Nat.factorial (n + 2) : ℝ) =
        x ^ (n + 2) / (Nat.factorial (n + 2) : ℝ) := by
    intro n
    dsimp [x]
    rw [one_div_pow]
  simp_rw [hinner]
  have hs2 : Summable (fun n : ℕ => x ^ (n + 2) / (Nat.factorial (n + 2) : ℝ)) :=
    (summable_nat_add_iff 2).mpr (Real.summable_pow_div_factorial x)
  have hx0 : 0 ≤ x := by dsimp [x]; positivity
  have hx1 : x ≤ 1 := by
    dsimp [x]
    exact div_le_one_of_le₀ (by linarith [show (0 : ℝ) ≤ k by positivity]) (by positivity)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by dsimp [x]; positivity) hs2,
    inner_exp_rem x hx0 hx1]

end OMA.P_mse_4507749

theorem OMA.solution : type_of% @OMA.S_mse_4507749.main := OMA.P_mse_4507749.main_aux
