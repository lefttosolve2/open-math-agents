import OMAStatements.S_mo_301711
import Mathlib

-- Problem: recovering partial sums from a Laplace-type series (MathOverflow 301711)
-- Counterexample with A = -1 and the 4-periodic signs a = 1, -1, -1, 1, ... (n = 1, 2, 3, 4, ...):
-- with q = e^{-y}, the series is q (1 - q) / (1 + q²) (split into even and odd indices, two
-- geometric series in -q²), which is at most 1 - q ≤ y; but the partial sum up to 4m + 1 is 1,
-- which is not O(x⁻¹).

namespace OMA.P301711

noncomputable def a (n : ℕ) : ℂ := if n % 4 = 0 ∨ n % 4 = 1 then 1 else -1

theorem a_odd (k : ℕ) : a (2 * k + 1) = (-1) ^ k := by
  unfold a
  rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [if_pos (by omega), show j + j = 2 * j by ring, pow_mul]; norm_num
  · rw [if_neg (by omega), pow_succ, pow_mul]; norm_num

theorem a_even (k : ℕ) : a (2 * k + 2) = -(-1) ^ k := by
  unfold a
  rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [if_neg (by omega), show j + j = 2 * j by ring, pow_mul]; norm_num
  · rw [if_pos (by omega), pow_succ, pow_mul]; norm_num

theorem norm_a (n : ℕ) : ‖a n‖ = 1 := by
  unfold a; split_ifs <;> simp

theorem S_val (m : ℕ) : ∑ n ∈ Finset.Icc 1 (4 * m + 1), a n = 1 := by
  induction m with
  | zero => simp [a]
  | succ m ih =>
    rw [show 4 * (m + 1) + 1 = 4 * m + 1 + 1 + 1 + 1 + 1 by ring,
      Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega),
      Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega), ih]
    unfold a
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_pos (by omega)]
    ring

end OMA.P301711

open OMA.P301711 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_301711.main) := by
  intro hmain
  have hyp : Asymptotics.IsBigO (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (fun y : ℝ => ∑' n : ℕ, a (n + 1) * Complex.exp (-(((n + 1 : ℕ) : ℂ) * (y : ℂ))))
      (fun y : ℝ => y ^ (-(-1 : ℝ))) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    simp only [Set.mem_Ioi] at hy
    set q : ℝ := Real.exp (-y) with hqdef
    have hq0 : 0 < q := Real.exp_pos _
    have hq1 : q < 1 := by
      have := Real.exp_lt_exp.2 (show -y < 0 by linarith); rwa [Real.exp_zero] at this
    have hqy : 1 - q ≤ y := by have := Real.add_one_le_exp (-y); rw [hqdef]; linarith
    set Q : ℂ := (q : ℂ) with hQ
    have hexp : ∀ n : ℕ, Complex.exp (-((n : ℂ) * (y : ℂ))) = Q ^ n := by
      intro n
      rw [show -((n : ℂ) * (y : ℂ)) = (n : ℂ) * ((-y : ℝ) : ℂ) by push_cast; ring,
        Complex.exp_nat_mul, ← Complex.ofReal_exp]
    set f : ℕ → ℂ := fun n => a (n + 1) * Complex.exp (-(((n + 1 : ℕ) : ℂ) * (y : ℂ))) with hfdef
    have hξ : ‖-Q ^ 2‖ < 1 := by
      rw [norm_neg, norm_pow, hQ, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq0]
      nlinarith
    have he : ∀ k, f (2 * k) = Q * (-Q ^ 2) ^ k := by
      intro k
      simp only [hfdef]
      rw [a_odd, hexp, neg_pow (Q ^ 2) k, pow_succ, pow_mul]
      ring
    have ho : ∀ k, f (2 * k + 1) = -Q ^ 2 * (-Q ^ 2) ^ k := by
      intro k
      simp only [hfdef]
      rw [show 2 * k + 1 + 1 = 2 * k + 2 by ring, a_even, hexp, neg_pow (Q ^ 2) k,
        show 2 * k + 2 = 2 * (k + 1) by ring, pow_mul]
      ring
    have hge := hasSum_geometric_of_norm_lt_one hξ
    have hse : HasSum (fun k => f (2 * k)) (Q * (1 - -Q ^ 2)⁻¹) := by
      simp only [he]; exact hge.mul_left Q
    have hso : HasSum (fun k => f (2 * k + 1)) (-Q ^ 2 * (1 - -Q ^ 2)⁻¹) := by
      simp only [ho]; exact hge.mul_left _
    have hsum : HasSum f (Q * (1 - -Q ^ 2)⁻¹ + -Q ^ 2 * (1 - -Q ^ 2)⁻¹) :=
      HasSum.even_add_odd hse hso
    rw [hsum.tsum_eq]
    have hval : Q * (1 - -Q ^ 2)⁻¹ + -Q ^ 2 * (1 - -Q ^ 2)⁻¹ =
        (((q - q ^ 2) / (1 + q ^ 2) : ℝ) : ℂ) := by
      push_cast
      rw [hQ]
      have : (1 : ℂ) + (q : ℂ) ^ 2 ≠ 0 := by
        rw [← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_add]
        exact Complex.ofReal_ne_zero.2 (by positivity)
      rw [show (1 : ℂ) - -(q : ℂ) ^ 2 = 1 + (q : ℂ) ^ 2 by ring]
      ring
    rw [hval, Complex.norm_real, Real.norm_eq_abs, neg_neg, Real.rpow_one, one_mul,
      Real.norm_eq_abs, abs_of_pos hy]
    rw [abs_of_nonneg (by apply div_nonneg <;> nlinarith)]
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (1 - q), mul_nonneg hy.le (sq_nonneg q)]
  have hconc := hmain a (-1) (fun n _ => norm_a n) hyp
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.1 hconc
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.1 hC
  set m : ℕ := ⌈max N0 (|C| + 1)⌉₊ with hmdef
  have hm1 : max N0 (|C| + 1) ≤ (m : ℝ) := Nat.le_ceil _
  set x : ℝ := 4 * (m : ℝ) + 1 with hxdef
  have hx1 : N0 ≤ x := by have := le_max_left N0 (|C| + 1); linarith
  have hx2 : |C| + 1 ≤ x := by have := le_max_right N0 (|C| + 1); linarith
  have hxpos : 0 < x := by have := abs_nonneg C; linarith
  have h := hN0 x hx1
  have hfl : ⌊x⌋₊ = 4 * m + 1 := by
    rw [hxdef]; exact_mod_cast Nat.floor_natCast (4 * m + 1)
  rw [hfl, S_val, norm_one, Real.rpow_neg_one, Real.norm_eq_abs, abs_inv,
    abs_of_pos hxpos] at h
  have : C * x⁻¹ ≤ |C| * x⁻¹ := mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
  have h2 : |C| * x⁻¹ < 1 := by
    rw [← div_eq_mul_inv, div_lt_one hxpos]; linarith
  linarith
