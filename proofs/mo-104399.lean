import OMAStatements.S_mo_104399
import Mathlib.Tactic

/-!
# Proof for MO 104399 (Euler's divergent series in ℚ_p)

For every `k : ℕ`, `p ^ k ∣ (p * k)!`, and hence `p ^ (n / p) ∣ n!`, giving the norm bound
`‖(-1 : ℚ_[p]) ^ n * n!‖ ≤ (p : ℝ)⁻¹ ^ (n / p)`. Partitioning `ℕ` by `(n / p, n % p) : ℕ × Fin p`
shows `∑' n, (p : ℝ)⁻¹ ^ (n / p)` is `p` copies of the convergent geometric series
`∑' k, (p : ℝ)⁻¹ ^ k`. Since `ℚ_[p]` is complete, `Summable.of_norm_bounded` yields a sum `s`.
-/

private lemma pow_dvd_mul_factorial (p k : ℕ) (hp : 0 < p) : p ^ k ∣ (p * k).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hmul : p * (k + 1) = (p * k + (p - 1)) + 1 := by rw [mul_add, mul_one]; omega
    rw [pow_succ, hmul, Nat.factorial_succ, ← hmul]
    have hfac : (p * k).factorial ∣ (p * k + (p - 1)).factorial :=
      Nat.factorial_dvd_factorial (by omega)
    have hfac' : p ^ k ∣ (p * k + (p - 1)).factorial := ih.trans hfac
    have hp_dvd : p ∣ p * (k + 1) := dvd_mul_right p (k + 1)
    rw [mul_comm (p * (k + 1))]
    exact mul_dvd_mul hfac' hp_dvd

/-- Proves `OMA.S_mo_104399.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_104399.main := by
  intro p hp
  have hp_pos : 0 < p := hp.out.pos
  let r : ℝ := (p : ℝ)⁻¹
  have hr_pos : 0 < r := inv_pos.mpr (by exact_mod_cast hp_pos)
  have hr_nonneg : 0 ≤ r := hr_pos.le
  have hr_lt : r < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
  let s : ℝ := r ^ ((p : ℝ)⁻¹)
  have hs_nonneg : 0 ≤ s := Real.rpow_nonneg hr_nonneg _
  have hs_lt : s < 1 := Real.rpow_lt_one hr_nonneg hr_lt (by positivity)
  have hs_pow : s ^ p = r := by
    calc
      s ^ p = (r ^ ((p : ℝ)⁻¹)) ^ (p : ℝ) := (Real.rpow_natCast s p).symm
      _ = r ^ (((p : ℝ)⁻¹) * (p : ℝ)) := (Real.rpow_mul hr_nonneg _ _).symm
      _ = r ^ (1 : ℝ) := by rw [inv_mul_cancel₀ (by exact_mod_cast hp_pos.ne')]
      _ = r := Real.rpow_one r
  have hs_le_one : ∀ k : ℕ, s ^ k ≤ 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ]
      nlinarith
  have hs_sum : Summable (fun n : ℕ => r⁻¹ * s ^ n) :=
    (summable_geometric_of_lt_one hs_nonneg hs_lt).mul_left r⁻¹
  have hsum_r : Summable (fun n : ℕ => r ^ (n / p)) := by
    refine hs_sum.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
    have hdiv : n ≤ p * (n / p + 1) := by
      have hdm := Nat.div_add_mod n p
      have hmlt := Nat.mod_lt n hp_pos
      nlinarith
    have hpow_le : s ^ (p * (n / p + 1)) ≤ s ^ n := by
      have hadd : p * (n / p + 1) = n + (p * (n / p + 1) - n) := by omega
      rw [hadd, pow_add]
      nlinarith [hs_le_one (p * (n / p + 1) - n), pow_nonneg hs_nonneg n]
    have hmul_le : r * r ^ (n / p) ≤ s ^ n := by
      calc
        r * r ^ (n / p) = r ^ (n / p + 1) := by rw [pow_succ']
        _ = (s ^ p) ^ (n / p + 1) := by rw [hs_pow]
        _ = s ^ (p * (n / p + 1)) := by rw [pow_mul]
        _ ≤ s ^ n := hpow_le
    calc
      r ^ (n / p) = r⁻¹ * (r * r ^ (n / p)) := by
        rw [← mul_assoc, inv_mul_cancel₀ hr_pos.ne', one_mul]
      _ ≤ r⁻¹ * s ^ n := mul_le_mul_of_nonneg_left hmul_le (by positivity)
  have hbound : ∀ n : ℕ, ‖(-1 : ℚ_[p]) ^ n * (n.factorial : ℚ_[p])‖ ≤ r ^ (n / p) := by
    intro n
    have hdvd : p ^ (n / p) ∣ n.factorial :=
      (pow_dvd_mul_factorial p (n / p) hp_pos).trans
        (Nat.factorial_dvd_factorial (Nat.mul_div_le n p))
    rcases hdvd with ⟨m, hm⟩
    have hcast : (n.factorial : ℚ_[p]) = (p : ℚ_[p]) ^ (n / p) * (m : ℚ_[p]) := by
      exact_mod_cast hm
    have hm1 : ‖(m : ℚ_[p])‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one ℚ_[p] m
    have hp1 : ‖(p : ℚ_[p])‖ = r := by
      rw [Padic.norm_p]
    calc
      ‖(-1 : ℚ_[p]) ^ n * (n.factorial : ℚ_[p])‖
          = ‖(-1 : ℚ_[p]) ^ n‖ * ‖(n.factorial : ℚ_[p])‖ := norm_mul _ _
      _ = 1 * (‖(p : ℚ_[p])‖ ^ (n / p) * ‖(m : ℚ_[p])‖) := by
          rw [norm_pow, norm_neg, norm_one, one_pow, hcast, norm_mul, norm_pow]
      _ ≤ 1 * (r ^ (n / p) * 1) := by
          rw [hp1]
          gcongr
      _ = r ^ (n / p) := by ring
  have hs : Summable (fun n : ℕ => (-1 : ℚ_[p]) ^ n * (n.factorial : ℚ_[p])) :=
    Summable.of_norm_bounded hsum_r hbound
  exact ⟨_, hs.hasSum⟩
