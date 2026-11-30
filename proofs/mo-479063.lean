import OMAStatements.S_mo_479063
import Mathlib

namespace OMA.P479063

/-- The terms of the double series. -/
noncomputable def F (k n : ℕ) : ℝ :=
  (1 / ((k : ℝ) + 1)) ^ (2 * (n + 1)) / ((2 * (n + 1)).factorial : ℝ)

theorem F_nonneg (k n : ℕ) : 0 ≤ F k n := by
  unfold F
  positivity

theorem hasSum_inner (r : ℝ) :
    HasSum (fun n : ℕ => r ^ (2 * (n + 1)) / ((2 * (n + 1)).factorial : ℝ)) (Real.cosh r - 1) := by
  have h := Real.hasSum_cosh r
  have h2 := (hasSum_nat_add_iff' 1).mpr h
  simpa using h2

theorem inner (k : ℕ) : HasSum (fun n => F k n) (Real.cosh (1 / ((k : ℝ) + 1)) - 1) :=
  hasSum_inner _

theorem outer_summable : Summable (fun k : ℕ => Real.cosh (1 / ((k : ℝ) + 1)) - 1) := by
  have hs2 : Summable (fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 2) := by
    have := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
    simpa using this
  have hbound : ∀ k : ℕ, Real.cosh (1 / ((k : ℝ) + 1)) - 1 ≤
      (Real.cosh 1 - 1) * (1 / ((k : ℝ) + 1) ^ 2) := by
    intro k
    have hr0 : 0 ≤ 1 / ((k : ℝ) + 1) := by positivity
    have hr1 : 1 / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith
    have hR := (hasSum_inner 1).mul_left (1 / ((k : ℝ) + 1) ^ 2)
    rw [mul_comm]
    refine hasSum_le (fun n => ?_) (inner k) hR
    unfold F
    have hp : (1 / ((k : ℝ) + 1)) ^ (2 * (n + 1)) ≤ (1 / ((k : ℝ) + 1)) ^ 2 :=
      pow_le_pow_of_le_one hr0 hr1 (by omega)
    have hsq : 1 / ((k : ℝ) + 1) ^ 2 = (1 / ((k : ℝ) + 1)) ^ 2 := by
      rw [div_pow, one_pow]
    calc (1 / ((k : ℝ) + 1)) ^ (2 * (n + 1)) / ((2 * (n + 1)).factorial : ℝ)
        ≤ (1 / ((k : ℝ) + 1)) ^ 2 / ((2 * (n + 1)).factorial : ℝ) :=
          div_le_div_of_nonneg_right hp (by positivity)
      _ = 1 / ((k : ℝ) + 1) ^ 2 * (1 ^ (2 * (n + 1)) / ((2 * (n + 1)).factorial : ℝ)) := by
          rw [hsq, one_pow]
          ring
  refine Summable.of_nonneg_of_le (fun k => ?_) hbound (hs2.mul_left _)
  have := (inner k).nonneg (fun n => F_nonneg k n)
  exact this

theorem prod_summable : Summable (fun p : ℕ × ℕ => F p.1 p.2) := by
  rw [summable_prod_of_nonneg (fun p => F_nonneg p.1 p.2)]
  refine ⟨fun k => (inner k).summable, ?_⟩
  have e : (fun k => ∑' n, F k n) = fun k : ℕ => Real.cosh (1 / ((k : ℝ) + 1)) - 1 := by
    funext k
    exact (inner k).tsum_eq
  rw [e]
  exact outer_summable

theorem zeta_term (n : ℕ) :
    riemannZeta ((2 * (n + 1) : ℕ) : ℂ) / ((2 * (n + 1)).factorial : ℂ) =
      ((∑' k : ℕ, F k n : ℝ) : ℂ) := by
  have hre : 1 < (((2 * (n + 1) : ℕ) : ℂ)).re := by
    simp only [Complex.natCast_re]
    have : (1 : ℝ) < ((2 * (n + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < 2 * (n + 1))
    exact this
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hre, Complex.ofReal_tsum, ← tsum_div_const]
  apply tsum_congr
  intro k
  rw [Complex.cpow_natCast]
  unfold F
  push_cast
  rw [one_div_pow]

end OMA.P479063

theorem OMA.solution : type_of% @OMA.S_mo_479063.main := by
  rw [tsum_congr OMA.P479063.zeta_term, ← Complex.ofReal_tsum]
  congr 1
  rw [Summable.tsum_comm' (f := OMA.P479063.F) OMA.P479063.prod_summable
    (fun k => (OMA.P479063.inner k).summable)
    (fun n => OMA.P479063.prod_summable.prod_symm.prod_factor n)]
  apply tsum_congr
  intro k
  exact (OMA.P479063.inner k).tsum_eq
