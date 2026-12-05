import OMAStatements.S_mo_436641
import Mathlib

/-!
# Proof for MathOverflow 436641

Source: https://mathoverflow.net/questions/436641

For any `σ > 1`, `ε > 0`, and `n` large enough that `(n + 2 : ℝ) ^ (-σ) ≤ 1 / 2`, every factor
`f n t k = ‖1 - p_{k+n} ^ (-(σ + I * t))‖` satisfies `1 - (k+n+2)^(-σ) ≤ f n t k ≤ 1 + (k+n+2)^(-σ)`
and hence `1 / 2 ≤ f n t k` and `|Real.log (f n t k)| ≤ 2 * (k + n + 2 : ℝ) ^ (-σ)`.
Summing the logarithms gives `∏' k, f n t k = Real.exp (∑' k, Real.log (f n t k))`, and since the
p-series tail `2 * ∑' k, (k + n + 2 : ℝ) ^ (-σ)` tends to `0` as `n → ∞` independently of `t`,
continuity of `Real.exp` at `0` yields `|(∏' k, f n t k) - 1| < ε` for all sufficiently large `n`
and all `t : ℝ`.
-/

namespace OMA.P_mo_436641

open Filter Topology

private lemma add_two_le_nth_prime (m : ℕ) : m + 2 ≤ Nat.nth Nat.Prime m := by
  induction m with
  | zero =>
      have h0 : 2 ≤ Nat.nth Nat.Prime 0 :=
        (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime 0).two_le
      omega
  | succ m ih =>
      exact Nat.succ_le_of_lt
        (lt_of_le_of_lt ih (Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self m)))

private lemma abs_log_le_two_mul {y r : ℝ} (hy_ge : (1 : ℝ) / 2 ≤ y) (hlo : 1 - r ≤ y)
    (hhi : y ≤ 1 + r) (hr : 0 ≤ r) : |Real.log y| ≤ 2 * r := by
  have hy_pos : 0 < y := by linarith
  rw [abs_le]
  constructor
  · rcases le_or_gt 1 y with hy1 | hy1
    · exact le_trans (by linarith) (Real.log_nonneg hy1)
    · have hlog_inv : Real.log y⁻¹ ≤ y⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hy_pos)
      rw [Real.log_inv] at hlog_inv
      have hinv_eq : y⁻¹ - 1 = (1 - y) * y⁻¹ := by field_simp
      have hinv_le : y⁻¹ ≤ 2 := by
        rw [inv_le_iff_one_le_mul₀ hy_pos]
        linarith
      have hprod_le : (1 - y) * y⁻¹ ≤ r * 2 :=
        mul_le_mul (by linarith) hinv_le (inv_nonneg.mpr hy_pos.le) hr
      linarith
  · have hlog_y : Real.log y ≤ y - 1 := Real.log_le_sub_one_of_pos hy_pos
    linarith

theorem mo_436641_proof : type_of% @OMA.S_mo_436641.main := by
  intro σ hσ ε hε
  let u : ℕ → ℝ := fun m => ((m : ℝ) ^ σ)⁻¹
  have hu_nonneg : ∀ m, 0 ≤ u m := fun m =>
    inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg m) σ)
  have hu_sum : Summable u := Real.summable_nat_rpow_inv.mpr hσ
  have h_exp : Tendsto Real.exp (𝓝 0) (𝓝 1) := by
    simpa using Real.continuous_exp.tendsto 0
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhds_nhds.mp h_exp ε hε
  have h_half : ∀ᶠ m in atTop, u m ≤ (1 : ℝ) / 2 :=
    hu_sum.tendsto_atTop_zero.eventually (Iic_mem_nhds (by norm_num))
  have h_tail : Tendsto (fun n : ℕ => 2 * ∑' k : ℕ, u (k + (n + 2))) atTop (𝓝 0) := by
    simpa using
      (tendsto_const_nhds (x := (2 : ℝ))).mul
        ((tendsto_sum_nat_add u).comp (tendsto_add_atTop_nat 2))
  have h_small : ∀ᶠ n in atTop, 2 * ∑' k : ℕ, u (k + (n + 2)) < δ :=
    h_tail.eventually (Iio_mem_nhds hδ_pos)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp h_half
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp h_small
  refine ⟨max N₁ N₂, fun n hn t => ?_⟩
  have hn₁ : N₁ ≤ n := le_trans (le_max_left N₁ N₂) hn
  have hn₂ : N₂ ≤ n := le_trans (le_max_right N₁ N₂) hn
  let f : ℕ → ℝ := fun k =>
    ‖1 - (Nat.nth Nat.Prime (k + n) : ℂ) ^ (-((σ : ℂ) + t * Complex.I))‖
  let r : ℕ → ℝ := fun k => u (k + (n + 2))
  have hr_sum : Summable r := (summable_nat_add_iff (n + 2)).mpr hu_sum
  have hlog_bound : ∀ k, (1 : ℝ) / 2 ≤ f k ∧ |Real.log (f k)| ≤ 2 * r k := by
    intro k
    have hp_ge : k + n + 2 ≤ Nat.nth Nat.Prime (k + n) := add_two_le_nth_prime (k + n)
    have hp_pos : 0 < Nat.nth Nat.Prime (k + n) := by omega
    let w : ℂ := (Nat.nth Nat.Prime (k + n) : ℂ) ^ (-((σ : ℂ) + t * Complex.I))
    have hw_norm : ‖w‖ = ((Nat.nth Nat.Prime (k + n) : ℝ) ^ σ)⁻¹ := by
      dsimp [w]
      rw [Complex.norm_natCast_cpow_of_pos hp_pos]
      simp [Real.rpow_neg (Nat.cast_nonneg _)]
    have hw_le : ‖w‖ ≤ r k := by
      rw [hw_norm]
      have h_rpow : ((k + n + 2 : ℕ) : ℝ) ^ σ ≤ (Nat.nth Nat.Prime (k + n) : ℝ) ^ σ :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hp_ge) (by linarith)
      have h_pos_lhs : 0 < ((k + n + 2 : ℕ) : ℝ) ^ σ := Real.rpow_pos_of_pos (by positivity) σ
      have h_inv : ((Nat.nth Nat.Prime (k + n) : ℝ) ^ σ)⁻¹ ≤ (((k + n + 2 : ℕ) : ℝ) ^ σ)⁻¹ :=
        inv_anti₀ h_pos_lhs h_rpow
      simpa [r, u, Nat.add_assoc] using h_inv
    have hr_half : r k ≤ (1 : ℝ) / 2 := hN₁ (k + (n + 2)) (by omega)
    have hf_hi : f k ≤ 1 + r k := by
      have h1 : f k ≤ ‖(1 : ℂ)‖ + ‖w‖ := norm_sub_le (1 : ℂ) w
      rw [norm_one] at h1
      linarith
    have hf_lo : 1 - r k ≤ f k := by
      have h1 : ‖(1 : ℂ)‖ - ‖w‖ ≤ f k := norm_sub_norm_le (1 : ℂ) w
      rw [norm_one] at h1
      linarith
    have hf_half : (1 : ℝ) / 2 ≤ f k := by linarith
    refine ⟨hf_half, abs_log_le_two_mul hf_half hf_lo hf_hi (hu_nonneg (k + (n + 2)))⟩
  have hf_pos : ∀ k, 0 < f k := fun k => by linarith [(hlog_bound k).1]
  have hlog_sum : Summable (fun k => Real.log (f k)) := by
    refine Summable.of_norm_bounded (hr_sum.mul_left 2) (fun k => ?_)
    simpa [Real.norm_eq_abs] using (hlog_bound k).2
  have htprod_eq : (∏' k, f k) = Real.exp (∑' k, Real.log (f k)) :=
    (Real.rexp_tsum_eq_tprod hf_pos hlog_sum).symm
  have hsum_abs : |∑' k, Real.log (f k)| ≤ 2 * ∑' k, r k := by
    calc
      |∑' k, Real.log (f k)| = ‖∑' k, Real.log (f k)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' k, ‖Real.log (f k)‖ := norm_tsum_le_tsum_norm hlog_sum.norm
      _ = ∑' k, |Real.log (f k)| := by simp_rw [Real.norm_eq_abs]
      _ ≤ ∑' k, 2 * r k :=
          Summable.tsum_le_tsum (fun k => (hlog_bound k).2) hlog_sum.abs (hr_sum.mul_left 2)
      _ = 2 * ∑' k, r k := tsum_mul_left
  have hsum_lt : |∑' k, Real.log (f k)| < δ := lt_of_le_of_lt hsum_abs (hN₂ n hn₂)
  have hdist : dist (Real.exp (∑' k, Real.log (f k))) 1 < ε :=
    hδ (by simpa [Real.dist_eq] using hsum_lt)
  rw [Real.dist_eq, ← htprod_eq] at hdist
  exact hdist

end OMA.P_mo_436641

open OMA.P_mo_436641

theorem OMA.solution : type_of% @OMA.S_mo_436641.main := mo_436641_proof
