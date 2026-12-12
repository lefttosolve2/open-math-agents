import OMAReductions.R_mo_256685_R1
import Mathlib.Combinatorics.Enumerative.Pentagonal.Ring

/-!
Proof of `OMA.R_mo_256685_R1.H1`.

Writing `w = exp(2πi τ / 6)` and `ef z = ∏' n, (1 - z^(n+1))`, the target
reduces to an identity on the open unit disc `‖w‖ < 1` relating
`c = ef (ζ₃ w) * ef (-w)` and `d = ef w * ef (-ζ₃ w)`.
Using elementary product splittings, Euler's pentagonal number theorem,
Jacobi's theta product `th4 q = ef q ^ 2 / ef (q^2)`, and two lattice
bijections on `ℤ × ℤ`, we factor `c^2 - d^2` and `c^2 + c*d + d^2`
explicitly and conclude by algebra.
-/

namespace OMA.P_mo_256685_R1_H1

open Complex Filter Topology ModularForm OMA.S_mo_256685
open scoped Real BigOperators

noncomputable section

private def ef (z : ℂ) : ℂ := ∏' n : ℕ, (1 - z ^ (n + 1))

private lemma zeta3_cube : zeta3 ^ 3 = 1 := by
  rw [zeta3, ← Complex.exp_nat_mul]
  have h : ((3 : ℕ) : ℂ) * (2 * Real.pi * I / 3) = 2 * Real.pi * I := by push_cast; ring
  rw [h, Complex.exp_two_pi_mul_I]

private lemma zeta3_ne_one : zeta3 ≠ 1 := by
  intro h
  have him : zeta3.im = 0 := by rw [h]; simp
  rw [zeta3] at him
  have hexp : (2 * (Real.pi : ℂ) * I / 3) = ((2 * Real.pi / 3 : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [hexp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at him
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im, mul_one,
    Complex.I_re, mul_zero, add_zero, zero_add, Complex.ofReal_re] at him
  have hpos : 0 < Real.sin (2 * Real.pi / 3) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  linarith

private lemma zeta3_sq_add_zeta3_add_one : zeta3 ^ 2 + zeta3 + 1 = 0 := by
  have h : (zeta3 - 1) * (zeta3 ^ 2 + zeta3 + 1) = 0 := by
    have hc := zeta3_cube
    linear_combination hc
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr zeta3_ne_one)

private lemma norm_zeta3 : ‖zeta3‖ = 1 := by
  rw [zeta3]
  have hexp : (2 * (Real.pi : ℂ) * I / 3) = ((2 * Real.pi / 3 : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [hexp, Complex.norm_exp_ofReal_mul_I]

private lemma ef_ne_zero {z : ℂ} (hz : ‖z‖ < 1) : ef z ≠ 0 := by
  refine tprod_one_add_ne_zero_of_summable (f := fun n : ℕ ↦ -z ^ (n + 1)) ?_ ?_
  · intro n
    have h1 : ‖z ^ (n + 1)‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg z) hz (Nat.succ_ne_zero n)
    intro h0
    have heq : z ^ (n + 1) = 1 := by linear_combination -h0
    rw [heq, norm_one] at h1
    exact lt_irrefl 1 h1
  · rw [← summable_norm_iff]
    simpa [norm_pow] using (summable_nat_add_iff 1).mpr
      (summable_geometric_of_lt_one (norm_nonneg z) hz)

private lemma ef_tendsto {z : ℂ} (hz : ‖z‖ < 1) :
    Tendsto (fun N : ℕ ↦ ∏ n ∈ Finset.range N, (1 - z ^ (n + 1))) atTop (𝓝 (ef z)) :=
  (multipliable_one_sub_pow hz).tendsto_prod_tprod_nat

private lemma ef_mul_ef_neg_aux (z : ℂ) (N : ℕ) :
    (∏ n ∈ Finset.range (2 * N), (1 - z ^ (n + 1))) *
      (∏ n ∈ Finset.range (2 * N), (1 - (-z) ^ (n + 1))) *
      (∏ k ∈ Finset.range N, (1 - (z ^ 4) ^ (k + 1))) =
    (∏ n ∈ Finset.range (2 * N), (1 - (z ^ 2) ^ (n + 1))) *
      (∏ k ∈ Finset.range N, (1 - (z ^ 2) ^ (k + 1))) ^ 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h2 : 2 * (N + 1) = 2 * N + 2 := by omega
    rw [h2, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_succ, Finset.prod_range_succ]
    have hodd : (-z) ^ (2 * N + 1) = -(z ^ (2 * N + 1)) := by
      rw [Odd.neg_pow ⟨N, rfl⟩]
    have heven : (-z) ^ (2 * N + 2) = z ^ (2 * N + 2) := by
      rw [Even.neg_pow ⟨N + 1, by omega⟩]
    rw [hodd, heven]
    have hp1 : z ^ (2 * N + 1) * z ^ (2 * N + 1) = (z ^ 2) ^ (2 * N + 1) := by ring
    have hp2 : z ^ (2 * N + 2) = (z ^ 2) ^ (N + 1) := by ring
    have hp3 : (z ^ 4) ^ (N + 1) = (z ^ 2) ^ (2 * N + 2) := by ring
    rw [hp2, hp3]
    calc
      _ = ((∏ n ∈ Finset.range (2 * N), (1 - z ^ (n + 1))) *
            (∏ n ∈ Finset.range (2 * N), (1 - (-z) ^ (n + 1))) *
            (∏ k ∈ Finset.range N, (1 - (z ^ 4) ^ (k + 1)))) *
          ((1 - z ^ (2 * N + 1)) * (1 - -(z ^ (2 * N + 1)))) *
          (1 - (z ^ 2) ^ (N + 1)) ^ 2 * (1 - (z ^ 2) ^ (2 * N + 2)) := by ring
      _ = ((∏ n ∈ Finset.range (2 * N), (1 - (z ^ 2) ^ (n + 1))) *
            (∏ k ∈ Finset.range N, (1 - (z ^ 2) ^ (k + 1))) ^ 2) *
          (1 - (z ^ 2) ^ (2 * N + 1)) *
          (1 - (z ^ 2) ^ (N + 1)) ^ 2 * (1 - (z ^ 2) ^ (2 * N + 2)) := by
        rw [ih]
        have hf : (1 - z ^ (2 * N + 1)) * (1 - -(z ^ (2 * N + 1))) = 1 - (z ^ 2) ^ (2 * N + 1) := by
          linear_combination hp1
        rw [hf]
      _ = _ := by ring

private lemma ef_mul_ef_neg {z : ℂ} (hz : ‖z‖ < 1) :
    ef z * ef (-z) * ef (z ^ 4) = ef (z ^ 2) ^ 3 := by
  have hz2 : ‖z ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg z) hz (by norm_num)
  have hz4 : ‖z ^ 4‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg z) hz (by norm_num)
  have hneg : ‖-z‖ < 1 := by rwa [norm_neg]
  have h2top : Tendsto (fun N : ℕ ↦ 2 * N) atTop atTop :=
    Filter.tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ by omega) (fun b ↦ ⟨b, by omega⟩)
  have hlhs : Tendsto (fun N : ℕ ↦
      (∏ n ∈ Finset.range (2 * N), (1 - z ^ (n + 1))) *
        (∏ n ∈ Finset.range (2 * N), (1 - (-z) ^ (n + 1))) *
        (∏ k ∈ Finset.range N, (1 - (z ^ 4) ^ (k + 1)))) atTop
      (𝓝 (ef z * ef (-z) * ef (z ^ 4))) :=
    (((ef_tendsto hz).comp h2top).mul ((ef_tendsto hneg).comp h2top)).mul (ef_tendsto hz4)
  have hrhs : Tendsto (fun N : ℕ ↦
      (∏ n ∈ Finset.range (2 * N), (1 - (z ^ 2) ^ (n + 1))) *
        (∏ k ∈ Finset.range N, (1 - (z ^ 2) ^ (k + 1))) ^ 2) atTop
      (𝓝 (ef (z ^ 2) * ef (z ^ 2) ^ 2)) :=
    ((ef_tendsto hz2).comp h2top).mul ((ef_tendsto hz2).pow 2)
  have heq := tendsto_nhds_unique hlhs (hrhs.congr fun N ↦ (ef_mul_ef_neg_aux z N).symm)
  linear_combination heq

private lemma zeta3_pow_three_mul (k : ℕ) : zeta3 ^ (3 * k) = 1 := by
  rw [pow_mul, zeta3_cube, one_pow]

private lemma one_sub_mul_three (a : ℂ) :
    (1 - a) * (1 - zeta3 * a) * (1 - zeta3 ^ 2 * a) = 1 - a ^ 3 := by
  have h1 := zeta3_cube
  have h2 := zeta3_sq_add_zeta3_add_one
  linear_combination (a ^ 2 - a) * h2 + (a ^ 2 - a ^ 3) * h1

private lemma ef_mul_three_aux (z : ℂ) (N : ℕ) :
    (∏ n ∈ Finset.range (3 * N), (1 - z ^ (n + 1))) *
      (∏ n ∈ Finset.range (3 * N), (1 - (zeta3 * z) ^ (n + 1))) *
      (∏ n ∈ Finset.range (3 * N), (1 - (zeta3 ^ 2 * z) ^ (n + 1))) *
      (∏ k ∈ Finset.range N, (1 - (z ^ 9) ^ (k + 1))) =
    (∏ n ∈ Finset.range (3 * N), (1 - (z ^ 3) ^ (n + 1))) *
      (∏ k ∈ Finset.range N, (1 - (z ^ 3) ^ (k + 1))) ^ 3 := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h3 : 3 * (N + 1) = 3 * N + 3 := by omega
    rw [h3,
      Finset.prod_range_succ _ (3 * N + 2), Finset.prod_range_succ _ (3 * N + 1),
      Finset.prod_range_succ _ (3 * N),
      Finset.prod_range_succ _ (3 * N + 2), Finset.prod_range_succ _ (3 * N + 1),
      Finset.prod_range_succ _ (3 * N),
      Finset.prod_range_succ _ (3 * N + 2), Finset.prod_range_succ _ (3 * N + 1),
      Finset.prod_range_succ _ (3 * N),
      Finset.prod_range_succ _ N,
      Finset.prod_range_succ _ (3 * N + 2), Finset.prod_range_succ _ (3 * N + 1),
      Finset.prod_range_succ _ (3 * N),
      Finset.prod_range_succ _ N]
    have hz1 : (zeta3 * z) ^ (3 * N + 1) = zeta3 * z ^ (3 * N + 1) := by
      rw [mul_pow, pow_succ, zeta3_pow_three_mul, one_mul]
    have hz2 : (zeta3 * z) ^ (3 * N + 2) = zeta3 ^ 2 * z ^ (3 * N + 2) := by
      rw [mul_pow, pow_succ, pow_succ, zeta3_pow_three_mul, one_mul, sq]
    have hz3 : (zeta3 * z) ^ (3 * N + 3) = z ^ (3 * N + 3) := by
      rw [mul_pow, show 3 * N + 3 = 3 * (N + 1) by omega, zeta3_pow_three_mul, one_mul]
    have hz21 : (zeta3 ^ 2 * z) ^ (3 * N + 1) = zeta3 ^ 2 * z ^ (3 * N + 1) := by
      rw [mul_pow, ← pow_mul, show 2 * (3 * N + 1) = 3 * (2 * N) + 2 by omega,
        pow_add, zeta3_pow_three_mul, one_mul]
    have hz22 : (zeta3 ^ 2 * z) ^ (3 * N + 2) = zeta3 * z ^ (3 * N + 2) := by
      rw [mul_pow, ← pow_mul, show 2 * (3 * N + 2) = 3 * (2 * N + 1) + 1 by omega,
        pow_add, zeta3_pow_three_mul, one_mul, pow_one]
    have hz23 : (zeta3 ^ 2 * z) ^ (3 * N + 3) = z ^ (3 * N + 3) := by
      rw [mul_pow, ← pow_mul, show 2 * (3 * N + 3) = 3 * (2 * N + 2) by omega,
        zeta3_pow_three_mul, one_mul]
    rw [hz1, hz2, hz3, hz21, hz22, hz23]
    have hf1 : (1 - z ^ (3 * N + 1)) * (1 - zeta3 * z ^ (3 * N + 1)) *
        (1 - zeta3 ^ 2 * z ^ (3 * N + 1)) = 1 - (z ^ 3) ^ (3 * N + 1) := by
      rw [one_sub_mul_three]; ring
    have hf2 : (1 - z ^ (3 * N + 2)) * (1 - zeta3 ^ 2 * z ^ (3 * N + 2)) *
        (1 - zeta3 * z ^ (3 * N + 2)) = 1 - (z ^ 3) ^ (3 * N + 2) := by
      have := one_sub_mul_three (z ^ (3 * N + 2))
      linear_combination this
    have hp3 : z ^ (3 * N + 3) = (z ^ 3) ^ (N + 1) := by ring
    have hp9 : (z ^ 9) ^ (N + 1) = (z ^ 3) ^ (3 * N + 3) := by ring
    rw [hp3, hp9]
    calc
      _ = ((∏ n ∈ Finset.range (3 * N), (1 - z ^ (n + 1))) *
            (∏ n ∈ Finset.range (3 * N), (1 - (zeta3 * z) ^ (n + 1))) *
            (∏ n ∈ Finset.range (3 * N), (1 - (zeta3 ^ 2 * z) ^ (n + 1))) *
            (∏ k ∈ Finset.range N, (1 - (z ^ 9) ^ (k + 1)))) *
          ((1 - z ^ (3 * N + 1)) * (1 - zeta3 * z ^ (3 * N + 1)) *
            (1 - zeta3 ^ 2 * z ^ (3 * N + 1))) *
          ((1 - z ^ (3 * N + 2)) * (1 - zeta3 ^ 2 * z ^ (3 * N + 2)) *
            (1 - zeta3 * z ^ (3 * N + 2))) *
          (1 - (z ^ 3) ^ (N + 1)) ^ 3 * (1 - (z ^ 3) ^ (3 * N + 3)) := by ring
      _ = ((∏ n ∈ Finset.range (3 * N), (1 - (z ^ 3) ^ (n + 1))) *
            (∏ k ∈ Finset.range N, (1 - (z ^ 3) ^ (k + 1))) ^ 3) *
          (1 - (z ^ 3) ^ (3 * N + 1)) * (1 - (z ^ 3) ^ (3 * N + 2)) *
          (1 - (z ^ 3) ^ (N + 1)) ^ 3 * (1 - (z ^ 3) ^ (3 * N + 3)) := by
        rw [ih, hf1, hf2]
      _ = _ := by ring

private lemma ef_mul_three {z : ℂ} (hz : ‖z‖ < 1) :
    ef z * ef (zeta3 * z) * ef (zeta3 ^ 2 * z) * ef (z ^ 9) = ef (z ^ 3) ^ 4 := by
  have hz3 : ‖z ^ 3‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg z) hz (by norm_num)
  have hz9 : ‖z ^ 9‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg z) hz (by norm_num)
  have hzz : ‖zeta3 * z‖ < 1 := by rw [norm_mul, norm_zeta3, one_mul]; exact hz
  have hzz2 : ‖zeta3 ^ 2 * z‖ < 1 := by
    rw [norm_mul, norm_pow, norm_zeta3, one_pow, one_mul]; exact hz
  have h3top : Tendsto (fun N : ℕ ↦ 3 * N) atTop atTop :=
    Filter.tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ by omega) (fun b ↦ ⟨b, by omega⟩)
  have hlhs : Tendsto (fun N : ℕ ↦
      (∏ n ∈ Finset.range (3 * N), (1 - z ^ (n + 1))) *
        (∏ n ∈ Finset.range (3 * N), (1 - (zeta3 * z) ^ (n + 1))) *
        (∏ n ∈ Finset.range (3 * N), (1 - (zeta3 ^ 2 * z) ^ (n + 1))) *
        (∏ k ∈ Finset.range N, (1 - (z ^ 9) ^ (k + 1)))) atTop
      (𝓝 (ef z * ef (zeta3 * z) * ef (zeta3 ^ 2 * z) * ef (z ^ 9))) :=
    ((((ef_tendsto hz).comp h3top).mul ((ef_tendsto hzz).comp h3top)).mul
      ((ef_tendsto hzz2).comp h3top)).mul (ef_tendsto hz9)
  have hrhs : Tendsto (fun N : ℕ ↦
      (∏ n ∈ Finset.range (3 * N), (1 - (z ^ 3) ^ (n + 1))) *
        (∏ k ∈ Finset.range N, (1 - (z ^ 3) ^ (k + 1))) ^ 3) atTop
      (𝓝 (ef (z ^ 3) * ef (z ^ 3) ^ 3)) :=
    ((ef_tendsto hz3).comp h3top).mul ((ef_tendsto hz3).pow 3)
  have heq := tendsto_nhds_unique hlhs (hrhs.congr fun N ↦ (ef_mul_three_aux z N).symm)
  linear_combination heq

private lemma norm_prod_one_sub_pow_le {x : ℂ} (hx : ‖x‖ < 1) (k n : ℕ) :
    ‖∏ i ∈ Finset.range n, (1 - x ^ (k + i + 1))‖ ≤ Real.exp (1 / (1 - ‖x‖)) := by
  have h0 : 0 ≤ ‖x‖ := norm_nonneg x
  have h1 : 0 < 1 - ‖x‖ := sub_pos.mpr hx
  calc
    ‖∏ i ∈ Finset.range n, (1 - x ^ (k + i + 1))‖
        = ∏ i ∈ Finset.range n, ‖1 - x ^ (k + i + 1)‖ := norm_prod _ _
    _ ≤ ∏ i ∈ Finset.range n, Real.exp (‖x‖ ^ (k + i + 1)) := by
      refine Finset.prod_le_prod (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
      calc
        ‖1 - x ^ (k + i + 1)‖ ≤ ‖(1 : ℂ)‖ + ‖x ^ (k + i + 1)‖ := norm_sub_le _ _
        _ = ‖x‖ ^ (k + i + 1) + 1 := by rw [norm_one, norm_pow, add_comm]
        _ ≤ Real.exp (‖x‖ ^ (k + i + 1)) := Real.add_one_le_exp _
    _ = Real.exp (∑ i ∈ Finset.range n, ‖x‖ ^ (k + i + 1)) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (1 / (1 - ‖x‖)) := by
      refine Real.exp_le_exp.mpr ?_
      calc
        ∑ i ∈ Finset.range n, ‖x‖ ^ (k + i + 1)
            ≤ ∑ i ∈ Finset.range n, ‖x‖ ^ i := by
          refine Finset.sum_le_sum fun i _ ↦ pow_le_pow_of_le_one h0 hx.le (by omega)
        _ ≤ ∑' i : ℕ, ‖x‖ ^ i :=
          (summable_geometric_of_lt_one h0 hx).sum_le_tsum _ (fun _ _ ↦ pow_nonneg h0 _)
        _ = 1 / (1 - ‖x‖) := by rw [tsum_geometric_of_lt_one h0 hx, one_div]

private lemma summable_int_pentagonal {x : ℂ} (hx : ‖x‖ < 1) :
    Summable (fun m : ℤ ↦ (-1 : ℂ) ^ m * x ^ pentagonal m) := by
  refine Summable.of_norm_bounded (g := fun m : ℤ ↦ ‖x‖ ^ m.natAbs) ?_ ?_
  · rw [summable_int_iff_summable_nat_and_neg]
    exact ⟨by simpa using summable_geometric_of_lt_one (norm_nonneg x) hx,
      by simpa using summable_geometric_of_lt_one (norm_nonneg x) hx⟩
  · intro m
    rw [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, norm_pow]
    refine pow_le_pow_of_le_one (norm_nonneg x) hx.le ?_
    have h2 := two_mul_natCast_pentagonal m
    rcases m with n | n
    · simp only [Int.ofNat_eq_natCast, Int.natAbs_natCast] at h2 ⊢; nlinarith
    · simp only [Int.natAbs_negSucc]
      rw [Int.negSucc_eq] at h2 ⊢; nlinarith

private lemma ef_eq_pentagonal_nat {x : ℂ} (hx : ‖x‖ < 1) :
    ef x = ∑' k : ℕ, (-1 : ℂ) ^ k * (x ^ pentagonal (-↑k) - x ^ pentagonal (↑k + 1)) := by
  have h0 : 0 ≤ ‖x‖ := norm_nonneg x
  set M := Real.exp (1 / (1 - ‖x‖))
  have hnil : IsTopologicallyNilpotent x := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hx
  have hsum : ∀ k, Summable (fun n ↦
      x ^ ((k + 1) * n) * ∏ i ∈ Finset.range (n + 1), (1 - x ^ (k + i + 1))) := by
    intro k
    refine Summable.of_norm_bounded (g := fun n : ℕ ↦ M * ‖x‖ ^ n)
      ((summable_geometric_of_lt_one h0 hx).mul_left M) fun n ↦ ?_
    rw [norm_mul, norm_pow, mul_comm M]
    exact mul_le_mul (pow_le_pow_of_le_one h0 hx.le (Nat.le_mul_of_pos_left n (by omega)))
      (norm_prod_one_sub_pow_le hx k (n + 1)) (norm_nonneg _) (pow_nonneg h0 _)
  have hlhs : ∀ k, Multipliable (fun n : ℕ ↦ 1 - x ^ (n + k + 1)) := by
    intro k
    have h1 : (fun n : ℕ ↦ 1 - x ^ (n + k + 1)) = fun n : ℕ ↦ 1 + (-x ^ (n + k + 1)) := by
      ext n; ring
    rw [h1]
    apply multipliable_one_add_of_summable
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (summable_geometric_of_lt_one h0 hx)
    rw [norm_neg, norm_pow]
    exact pow_le_pow_of_le_one h0 hx.le (by omega)
  have hsum_neg : Summable (fun k : ℕ ↦ (-1 : ℂ) ^ k * x ^ pentagonal (-↑k)) := by
    refine Summable.of_norm_bounded (g := fun k : ℕ ↦ ‖x‖ ^ k)
      (summable_geometric_of_lt_one h0 hx) fun k ↦ ?_
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
    refine pow_le_pow_of_le_one h0 hx.le ?_
    have h2 := two_mul_natCast_pentagonal_neg k
    nlinarith
  have hsum_pos : Summable (fun k : ℕ ↦ (-1 : ℂ) ^ k * x ^ pentagonal (↑k + 1)) := by
    refine Summable.of_norm_bounded (g := fun k : ℕ ↦ ‖x‖ ^ k)
      (summable_geometric_of_lt_one h0 hx) fun k ↦ ?_
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
    refine pow_le_pow_of_le_one h0 hx.le ?_
    have h2 := two_mul_natCast_pentagonal (k + 1)
    nlinarith
  have hrhs : Summable (fun k : ℕ ↦
      (-1 : ℂ) ^ k * (x ^ pentagonal (-↑k) - x ^ pentagonal (↑k + 1))) := by
    simpa [mul_sub] using hsum_neg.sub hsum_pos
  have htail : Tendsto (fun k : ℕ ↦ (-1 : ℂ) ^ (k + 1) * x ^ ((k + 1) * (3 * k + 4) / 2) *
      ∑' n : ℕ, x ^ ((k + 1) * n) * ∏ i ∈ Finset.range (n + 1), (1 - x ^ (k + i + 1)))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun k : ℕ ↦ ‖x‖ ^ k * (M * (1 - ‖x‖)⁻¹)) (fun k ↦ ?_) ?_
    · rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
      have htsum_le : ‖∑' n : ℕ, x ^ ((k + 1) * n) *
          ∏ i ∈ Finset.range (n + 1), (1 - x ^ (k + i + 1))‖ ≤ M * (1 - ‖x‖)⁻¹ := by
        calc
          _ ≤ ∑' n : ℕ, ‖x ^ ((k + 1) * n) *
                ∏ i ∈ Finset.range (n + 1), (1 - x ^ (k + i + 1))‖ :=
            norm_tsum_le_tsum_norm (hsum k).norm
          _ ≤ ∑' n : ℕ, M * ‖x‖ ^ n := by
            refine Summable.tsum_le_tsum (fun n ↦ ?_) (hsum k).norm
              ((summable_geometric_of_lt_one h0 hx).mul_left M)
            rw [norm_mul, norm_pow, mul_comm M]
            exact mul_le_mul (pow_le_pow_of_le_one h0 hx.le (Nat.le_mul_of_pos_left n (by omega)))
              (norm_prod_one_sub_pow_le hx k (n + 1)) (norm_nonneg _) (pow_nonneg h0 _)
          _ = M * (1 - ‖x‖)⁻¹ := by
            rw [tsum_mul_left, tsum_geometric_of_lt_one h0 hx]
      refine mul_le_mul (pow_le_pow_of_le_one h0 hx.le ?_) htsum_le (norm_nonneg _) (pow_nonneg h0 _)
      exact (Nat.le_div_iff_mul_le (by norm_num)).mpr (by nlinarith)
    · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h0 hx).mul_const (M * (1 - ‖x‖)⁻¹)
  exact Pentagonal.tprod_one_sub_pow hnil hsum hlhs hrhs htail

private lemma ef_eq_pentagonal_tsum {x : ℂ} (hx : ‖x‖ < 1) :
    ef x = ∑' m : ℤ, (-1 : ℂ) ^ m * x ^ pentagonal m := by
  have h0 : 0 ≤ ‖x‖ := norm_nonneg x
  have hsum_neg : Summable (fun k : ℕ ↦ (-1 : ℂ) ^ k * x ^ pentagonal (-↑k)) := by
    refine Summable.of_norm_bounded (g := fun k : ℕ ↦ ‖x‖ ^ k)
      (summable_geometric_of_lt_one h0 hx) fun k ↦ ?_
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
    exact pow_le_pow_of_le_one h0 hx.le (by have := two_mul_natCast_pentagonal_neg k; nlinarith)
  have hsum_pos : Summable (fun k : ℕ ↦ (-1 : ℂ) ^ k * x ^ pentagonal (↑k + 1)) := by
    refine Summable.of_norm_bounded (g := fun k : ℕ ↦ ‖x‖ ^ k)
      (summable_geometric_of_lt_one h0 hx) fun k ↦ ?_
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
    exact pow_le_pow_of_le_one h0 hx.le (by have := two_mul_natCast_pentagonal (k + 1); nlinarith)
  rw [ef_eq_pentagonal_nat hx]
  have hsub : (∑' k : ℕ, (-1 : ℂ) ^ k * (x ^ pentagonal (-↑k) - x ^ pentagonal (↑k + 1))) =
      (∑' k : ℕ, (-1 : ℂ) ^ k * x ^ pentagonal (-↑k)) -
      (∑' k : ℕ, (-1 : ℂ) ^ k * x ^ pentagonal (↑k + 1)) := by
    simp_rw [mul_sub]; exact hsum_neg.tsum_sub hsum_pos
  have hs_nat : Summable (fun k : ℕ ↦ (-1 : ℂ) ^ (k : ℤ) * x ^ pentagonal (k : ℤ)) :=
    (summable_int_pentagonal hx).comp_injective Int.ofNat_injective
  have hs_neg : Summable (fun k : ℕ ↦ (-1 : ℂ) ^ (-(k + 1 : ℕ) : ℤ) * x ^ pentagonal (-(k + 1 : ℕ) : ℤ)) :=
    (summable_int_pentagonal hx).comp_injective (fun a b h ↦ by omega)
  have hint : (∑' m : ℤ, (-1 : ℂ) ^ m * x ^ pentagonal m) =
      (∑' k : ℕ, (-1 : ℂ) ^ (k : ℤ) * x ^ pentagonal (k : ℤ)) +
      (∑' k : ℕ, (-1 : ℂ) ^ (-(k + 1 : ℕ) : ℤ) * x ^ pentagonal (-(k + 1 : ℕ) : ℤ)) :=
    tsum_of_nat_of_neg_add_one hs_nat hs_neg
  have h1 : (∑' k : ℕ, (-1 : ℂ) ^ (k : ℤ) * x ^ pentagonal (k : ℤ)) =
      1 + ∑' k : ℕ, (-1 : ℂ) ^ ((k + 1 : ℕ) : ℤ) * x ^ pentagonal (↑k + 1) := by
    rw [hs_nat.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zpow_zero, one_mul, pentagonal_def, zero_mul, Int.zero_ediv,
      Int.toNat_zero, pow_zero, Nat.cast_add, Nat.cast_one]
  have h2 : (∑' k : ℕ, (-1 : ℂ) ^ k * x ^ pentagonal (-↑k)) =
      1 + ∑' k : ℕ, (-1 : ℂ) ^ (-(k + 1 : ℕ) : ℤ) * x ^ pentagonal (-(k + 1 : ℕ) : ℤ) := by
    rw [hsum_neg.tsum_eq_zero_add]
    simp only [pow_zero, Nat.cast_zero, neg_zero, one_mul, pentagonal_def, zero_mul, Int.zero_ediv,
      Int.toNat_zero]
    congr 1; congr 1; ext k
    rw [zpow_neg, zpow_natCast, ← inv_pow, inv_neg, inv_one]
  have h3 : (∑' k : ℕ, (-1 : ℂ) ^ ((k + 1 : ℕ) : ℤ) * x ^ pentagonal (↑k + 1)) =
      -(∑' k : ℕ, (-1 : ℂ) ^ k * x ^ pentagonal (↑k + 1)) := by
    rw [← tsum_neg]
    congr 1; ext k
    rw [zpow_natCast, pow_succ]
    ring
  linear_combination hsub + h2 - hint - h1 - h3

private def qFac (r : ℂ) (m : ℕ) : ℂ := ∏ i ∈ Finset.range m, (1 - r ^ (i + 1))

private def qBinom (r : ℂ) : ℕ → ℕ → ℂ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | n + 1, k + 1 => qBinom r n (k + 1) + r ^ (n - k) * qBinom r n k

private lemma qBinom_eq_zero_of_lt (r : ℂ) : ∀ {n k : ℕ}, n < k → qBinom r n k = 0
  | 0, _ + 1, _ => rfl
  | n + 1, k + 1, h => by
    simp only [qBinom]
    rw [qBinom_eq_zero_of_lt r (by omega), qBinom_eq_zero_of_lt r (by omega)]
    ring

private lemma qBinom_self (r : ℂ) : ∀ n : ℕ, qBinom r n n = 1
  | 0 => rfl
  | n + 1 => by
    simp only [qBinom, Nat.sub_self, pow_zero, one_mul]
    rw [qBinom_eq_zero_of_lt r (Nat.lt_succ_self n), qBinom_self r n, zero_add]

private lemma qBinom_mul_qFac (r : ℂ) :
    ∀ (n k : ℕ), k ≤ n → qBinom r n k * qFac r k * qFac r (n - k) = qFac r n
  | 0, 0, _ => by simp [qBinom, qFac]
  | n + 1, 0, _ => by simp [qBinom, qFac]
  | n + 1, k + 1, h => by
    rcases eq_or_lt_of_le (Nat.le_of_succ_le_succ h) with rfl | hlt
    · simp [qBinom_self, qFac]
    · have hle1 : k + 1 ≤ n := by omega
      have hle2 : k ≤ n := by omega
      have hsub : n - k = (n - (k + 1)) + 1 := by omega
      have ih1 := qBinom_mul_qFac r n (k + 1) hle1
      have ih2 := qBinom_mul_qFac r n k hle2
      simp only [qBinom, Nat.succ_sub_succ_eq_sub]
      have hfk : qFac r (k + 1) = qFac r k * (1 - r ^ (k + 1)) := by
        simp [qFac, Finset.prod_range_succ]
      have hfnk : qFac r (n - k) = qFac r (n - (k + 1)) * (1 - r ^ (n - k)) := by
        unfold qFac
        conv_lhs => rw [hsub]
        rw [Finset.prod_range_succ, ← hsub]
      have hfn : qFac r (n + 1) = qFac r n * (1 - r ^ (n + 1)) := by
        simp [qFac, Finset.prod_range_succ]
      have hpow : r ^ (n - k) * r ^ (k + 1) = r ^ (n + 1) := by
        rw [← pow_add]; congr 1; omega
      rw [hfn]
      have hterm1 : qBinom r n (k + 1) * qFac r (k + 1) * qFac r (n - k) =
          qFac r n * (1 - r ^ (n - k)) := by
        rw [hfnk]; linear_combination (1 - r ^ (n - k)) * ih1
      have hterm2 : r ^ (n - k) * qBinom r n k * qFac r (k + 1) * qFac r (n - k) =
          r ^ (n - k) * qFac r n * (1 - r ^ (k + 1)) := by
        rw [hfk]; linear_combination r ^ (n - k) * (1 - r ^ (k + 1)) * ih2
      calc
        (qBinom r n (k + 1) + r ^ (n - k) * qBinom r n k) * qFac r (k + 1) * qFac r (n - k)
            = qBinom r n (k + 1) * qFac r (k + 1) * qFac r (n - k) +
              r ^ (n - k) * qBinom r n k * qFac r (k + 1) * qFac r (n - k) := by ring
        _ = qFac r n * (1 - r ^ (n - k)) + r ^ (n - k) * qFac r n * (1 - r ^ (k + 1)) := by
          rw [hterm1, hterm2]
        _ = qFac r n * (1 - r ^ (n + 1)) := by linear_combination -qFac r n * hpow

private lemma cauchy_qBinom (r x : ℂ) : ∀ n : ℕ,
    ∏ i ∈ Finset.range n, (1 + x * r ^ i) =
      ∑ k ∈ Finset.range (n + 1), qBinom r n k * r ^ (k * (k - 1) / 2) * x ^ k
  | 0 => by simp [qBinom]
  | n + 1 => by
    rw [Finset.prod_range_succ, cauchy_qBinom r x n, mul_add, mul_one, Finset.sum_mul]
    rw [Finset.sum_range_succ' (fun k ↦ qBinom r (n + 1) k * r ^ (k * (k - 1) / 2) * x ^ k)]
    have hsplit : ∑ k ∈ Finset.range (n + 1),
        qBinom r (n + 1) (k + 1) * r ^ ((k + 1) * k / 2) * x ^ (k + 1) =
      (∑ k ∈ Finset.range n, qBinom r n (k + 1) * r ^ ((k + 1) * k / 2) * x ^ (k + 1)) +
      (∑ k ∈ Finset.range (n + 1),
        r ^ (n - k) * qBinom r n k * r ^ ((k + 1) * k / 2) * x ^ (k + 1)) := by
      have hterm : ∀ k ∈ Finset.range (n + 1),
          qBinom r (n + 1) (k + 1) * r ^ ((k + 1) * k / 2) * x ^ (k + 1) =
          qBinom r n (k + 1) * r ^ ((k + 1) * k / 2) * x ^ (k + 1) +
          r ^ (n - k) * qBinom r n k * r ^ ((k + 1) * k / 2) * x ^ (k + 1) := by
        intro k _; simp only [qBinom]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_range_succ,
        qBinom_eq_zero_of_lt r (Nat.lt_succ_self n)]
      ring
    simp only [Nat.add_sub_cancel] at hsplit ⊢
    rw [hsplit]
    have hfirst : ∑ k ∈ Finset.range (n + 1), qBinom r n k * r ^ (k * (k - 1) / 2) * x ^ k =
        (∑ k ∈ Finset.range n, qBinom r n (k + 1) * r ^ ((k + 1) * k / 2) * x ^ (k + 1)) + 1 := by
      rw [Finset.sum_range_succ']
      have h0 : qBinom r n 0 = 1 := by cases n <;> rfl
      simp [h0]
    have hsecond : ∑ k ∈ Finset.range (n + 1),
        qBinom r n k * r ^ (k * (k - 1) / 2) * x ^ k * (x * r ^ n) =
      ∑ k ∈ Finset.range (n + 1),
        r ^ (n - k) * qBinom r n k * r ^ ((k + 1) * k / 2) * x ^ (k + 1) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hexp : k * (k - 1) / 2 + n = (n - k) + (k + 1) * k / 2 := by
        rcases k with _ | k
        · simp
        · have h1 : (k + 1 + 1) * (k + 1) / 2 = (k + 1) * k / 2 + (k + 1) := by
            have : (k + 1 + 1) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by ring
            rw [this, Nat.add_mul_div_left _ _ (by norm_num)]
          simp only [Nat.add_sub_cancel]
          omega
      calc
        qBinom r n k * r ^ (k * (k - 1) / 2) * x ^ k * (x * r ^ n)
            = qBinom r n k * (r ^ (k * (k - 1) / 2) * r ^ n) * (x ^ k * x) := by ring
        _ = qBinom r n k * (r ^ (n - k) * r ^ ((k + 1) * k / 2)) * x ^ (k + 1) := by
          rw [← pow_add, ← pow_add, hexp, pow_succ]
        _ = _ := by ring
    rw [hfirst, hsecond]
    have hq0 : qBinom r (n + 1) 0 = 1 := rfl
    simp only [hq0, pow_zero, one_mul, mul_one]
    ring

private def th4 (z : ℂ) : ℂ := ∑' n : ℤ, (-1 : ℂ) ^ n * z ^ n.natAbs ^ 2

private def th3 (z : ℂ) : ℂ := ∑' n : ℤ, z ^ n.natAbs ^ 2

private lemma summable_th4_term {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun n : ℤ ↦ (-1 : ℂ) ^ n * z ^ n.natAbs ^ 2) := by
  refine Summable.of_norm_bounded (g := fun n : ℤ ↦ ‖z‖ ^ n.natAbs) ?_ ?_
  · rw [summable_int_iff_summable_nat_and_neg]
    exact ⟨by simpa using summable_geometric_of_lt_one (norm_nonneg z) hz,
      by simpa using summable_geometric_of_lt_one (norm_nonneg z) hz⟩
  · intro n
    rw [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, norm_pow]
    exact pow_le_pow_of_le_one (norm_nonneg z) hz.le (Nat.le_self_pow (by norm_num) _)

private lemma summable_th3_term {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun n : ℤ ↦ z ^ n.natAbs ^ 2) := by
  refine Summable.of_norm_bounded (g := fun n : ℤ ↦ ‖z‖ ^ n.natAbs) ?_ ?_
  · rw [summable_int_iff_summable_nat_and_neg]
    exact ⟨by simpa using summable_geometric_of_lt_one (norm_nonneg z) hz,
      by simpa using summable_geometric_of_lt_one (norm_nonneg z) hz⟩
  · intro n
    rw [norm_pow]
    exact pow_le_pow_of_le_one (norm_nonneg z) hz.le (Nat.le_self_pow (by norm_num) _)

private lemma th3_eq_th4_neg (z : ℂ) : th3 z = th4 (-z) := by
  unfold th3 th4
  congr 1; ext n
  have hpar : (-1 : ℂ) ^ n * (-1 : ℂ) ^ (n.natAbs ^ 2) = 1 := by
    have h1 : (-1 : ℂ) ^ n = (-1 : ℂ) ^ n.natAbs := by
      rcases Int.natAbs_eq n with h | h
      · nth_rw 1 [h]; rw [zpow_natCast]
      · nth_rw 1 [h]; rw [zpow_neg, zpow_natCast, ← inv_pow, inv_neg, inv_one]
    rw [h1, ← pow_add]
    exact Even.neg_one_pow (by
      have : Even (n.natAbs * (n.natAbs + 1)) := Nat.even_mul_succ_self n.natAbs
      simpa [sq, mul_add, add_comm] using this)
  calc
    z ^ n.natAbs ^ 2 = 1 * z ^ n.natAbs ^ 2 := (one_mul _).symm
    _ = (-1 : ℂ) ^ n * (-1 : ℂ) ^ (n.natAbs ^ 2) * z ^ n.natAbs ^ 2 := by rw [hpar]
    _ = (-1 : ℂ) ^ n * (-z) ^ n.natAbs ^ 2 := by rw [mul_assoc, ← mul_pow]; ring

private lemma prod_odd_mul_even (q : ℂ) (N : ℕ) :
    (∏ m ∈ Finset.range N, (1 - q ^ (2 * m + 1))) *
      (∏ m ∈ Finset.range N, (1 - (q ^ 2) ^ (m + 1))) =
    ∏ k ∈ Finset.range (2 * N), (1 - q ^ (k + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 2 by omega,
      Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_succ, Finset.prod_range_succ]
    have hp : (q ^ 2) ^ (N + 1) = q ^ (2 * N + 2) := by ring
    rw [hp]
    linear_combination (1 - q ^ (2 * N + 1)) * (1 - q ^ (2 * N + 2)) * ih

private lemma finite_jacobi_th4 {q : ℂ} (hq : q ≠ 0) (N : ℕ) :
    ∏ m ∈ Finset.range N, (1 - q ^ (2 * m + 1)) ^ 2 =
      ∑ n ∈ Finset.Icc (-(N : ℤ)) N,
        (-1 : ℂ) ^ n * q ^ n.natAbs ^ 2 * qBinom (q ^ 2) (2 * N) (n + N).toNat := by
  rcases N with _ | N
  · simp [qBinom]
  · set M := N + 1
    set x : ℂ := -((q ^ (2 * M - 1))⁻¹)
    have hqpow : ∀ k : ℕ, q ^ k ≠ 0 := fun k ↦ pow_ne_zero k hq
    have h1 := cauchy_qBinom (q ^ 2) x (2 * M)
    have hlhs : ∏ i ∈ Finset.range (2 * M), (1 + x * (q ^ 2) ^ i) =
        (-1 : ℂ) ^ M * (q ^ (M ^ 2))⁻¹ * ∏ m ∈ Finset.range M, (1 - q ^ (2 * m + 1)) ^ 2 := by
      have hsplit : ∏ i ∈ Finset.range (2 * M), (1 + x * (q ^ 2) ^ i) =
          (∏ m ∈ Finset.range M, (1 + x * (q ^ 2) ^ (M - 1 - m))) *
          (∏ m ∈ Finset.range M, (1 + x * (q ^ 2) ^ (M + m))) := by
        rw [show 2 * M = M + M by omega, Finset.prod_range_add]
        congr 1
        refine Finset.prod_bij (fun m _ ↦ M - 1 - m) (fun m hm ↦ ?_) (fun a ha b hb h ↦ ?_)
          (fun b hb ↦ ⟨M - 1 - b, Finset.mem_range.mpr (by omega), by
            have := Finset.mem_range.mp hb; omega⟩) (fun m hm ↦ by
            have := Finset.mem_range.mp hm; congr 3; omega)
        · exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hm; omega)
        · have := Finset.mem_range.mp ha; have := Finset.mem_range.mp hb; omega
      rw [hsplit]
      have hA : ∏ m ∈ Finset.range M, (1 + x * (q ^ 2) ^ (M + m)) =
          ∏ m ∈ Finset.range M, (1 - q ^ (2 * m + 1)) := by
        refine Finset.prod_congr rfl fun m _ ↦ ?_
        have he : 2 * (M + m) = (2 * M - 1) + (2 * m + 1) := by omega
        dsimp only [x]
        rw [← pow_mul, he, pow_add]
        field_simp [hqpow (2 * M - 1)]
        ring
      have hB : ∏ m ∈ Finset.range M, (1 + x * (q ^ 2) ^ (M - 1 - m)) =
          (-1 : ℂ) ^ M * (q ^ (M ^ 2))⁻¹ * ∏ m ∈ Finset.range M, (1 - q ^ (2 * m + 1)) := by
        have hterm : ∀ m ∈ Finset.range M,
            1 + x * (q ^ 2) ^ (M - 1 - m) = -(q ^ (2 * m + 1))⁻¹ * (1 - q ^ (2 * m + 1)) := by
          intro m hm
          have hm' := Finset.mem_range.mp hm
          have he : 2 * M - 1 = 2 * (M - 1 - m) + (2 * m + 1) := by omega
          simp only [x, ← pow_mul, he, pow_add]
          field_simp [hqpow (2 * (M - 1 - m)), hqpow (2 * m + 1)]
          ring
        rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib]
        congr 1
        have hsum_odd : ∑ m ∈ Finset.range M, (2 * m + 1) = M ^ 2 := by
          induction M with
          | zero => simp
          | succ k ih => rw [Finset.sum_range_succ, ih]; ring
        calc
          ∏ m ∈ Finset.range M, -(q ^ (2 * m + 1))⁻¹
              = (∏ _m ∈ Finset.range M, (-1 : ℂ)) * (∏ m ∈ Finset.range M, (q ^ (2 * m + 1))⁻¹) := by
            rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun _ _ ↦ by ring
          _ = (-1 : ℂ) ^ M * (∏ m ∈ Finset.range M, q ^ (2 * m + 1))⁻¹ := by
            rw [Finset.prod_const, Finset.card_range, Finset.prod_inv_distrib]
          _ = (-1 : ℂ) ^ M * (q ^ (M ^ 2))⁻¹ := by rw [Finset.prod_pow_eq_pow_sum, hsum_odd]
      rw [hA, hB, Finset.prod_pow]
      have hsq : (∏ m ∈ Finset.range M, (1 - q ^ (2 * m + 1))) *
          (∏ m ∈ Finset.range M, (1 - q ^ (2 * m + 1))) =
          (∏ m ∈ Finset.range M, (1 - q ^ (2 * m + 1))) ^ 2 := (sq _).symm
      linear_combination (-1 : ℂ) ^ M * (q ^ (M ^ 2))⁻¹ * hsq
    have hrhs : ∑ k ∈ Finset.range (2 * M + 1),
          qBinom (q ^ 2) (2 * M) k * (q ^ 2) ^ (k * (k - 1) / 2) * x ^ k =
        (-1 : ℂ) ^ M * (q ^ (M ^ 2))⁻¹ *
          ∑ n ∈ Finset.Icc (-(M : ℤ)) M,
            (-1 : ℂ) ^ n * q ^ n.natAbs ^ 2 * qBinom (q ^ 2) (2 * M) (n + M).toNat := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun k _ ↦ (k : ℤ) - M) (fun k hk ↦ ?_) (fun a _ b _ h ↦ by omega)
        (fun n hn ↦ ⟨(n + M).toNat, Finset.mem_range.mpr (by
          have ⟨h1, h2⟩ := Finset.mem_Icc.mp hn; omega), by
          have ⟨h1, _⟩ := Finset.mem_Icc.mp hn; omega⟩) (fun k hk ↦ ?_)
      · have := Finset.mem_range.mp hk; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · have hk' := Finset.mem_range.mp hk
        have htoNat : ((k : ℤ) - M + M).toNat = k := by omega
        rw [htoNat]
        have hsign : (-1 : ℂ) ^ k = (-1 : ℂ) ^ M * (-1 : ℂ) ^ ((k : ℤ) - M) := by
          rw [zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast]
          have hinv : ((-1 : ℂ) ^ M)⁻¹ = (-1 : ℂ) ^ M := by
            rw [← inv_pow, inv_neg, inv_one]
          rw [div_eq_mul_inv, hinv]
          have : (-1 : ℂ) ^ M * (-1 : ℂ) ^ M = 1 := by
            rw [← pow_add, ← two_mul, pow_mul]; norm_num
          linear_combination -(-1 : ℂ) ^ k * this
        have hexp : 2 * (k * (k - 1) / 2) + M ^ 2 = ((k : ℤ) - M).natAbs ^ 2 + (2 * M - 1) * k := by
          have heven : 2 * (k * (k - 1) / 2) = k * (k - 1) :=
            Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd
          rw [heven]
          zify [show 1 ≤ 2 * M by omega]
          rw [sq_abs]
          rcases k with _ | k
          · simp
          · push_cast; ring
        have hqeq : (q ^ 2) ^ (k * (k - 1) / 2) * ((q ^ (2 * M - 1))⁻¹) ^ k =
            (q ^ (M ^ 2))⁻¹ * q ^ ((k : ℤ) - M).natAbs ^ 2 := by
          rw [← pow_mul, inv_pow, ← pow_mul]
          have h1 : (q ^ ((2 * M - 1) * k))⁻¹ = 1 / q ^ ((2 * M - 1) * k) := (one_div _).symm
          have h2 : (q ^ (M ^ 2))⁻¹ = 1 / q ^ (M ^ 2) := (one_div _).symm
          rw [h1, h2]
          field_simp [hqpow (M ^ 2), hqpow ((2 * M - 1) * k)]
          rw [← pow_add, ← pow_add, hexp, add_comm]
        have hxpow : x ^ k = (-1 : ℂ) ^ k * ((q ^ (2 * M - 1))⁻¹) ^ k := by
          rw [show x = (-1 : ℂ) * (q ^ (2 * M - 1))⁻¹ by simp [x], mul_pow]
        rw [hxpow, hsign]
        linear_combination (-1 : ℂ) ^ M * (-1 : ℂ) ^ ((k : ℤ) - M) * qBinom (q ^ 2) (2 * M) k * hqeq
    have hfactor : (-1 : ℂ) ^ M * (q ^ (M ^ 2))⁻¹ ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (by norm_num)) (inv_ne_zero (hqpow _))
    exact mul_left_cancel₀ hfactor (hlhs.symm.trans (h1.trans hrhs))

private lemma qFac_ne_zero {r : ℂ} (hr : ‖r‖ < 1) (m : ℕ) : qFac r m ≠ 0 := by
  unfold qFac
  rw [Finset.prod_ne_zero_iff]
  intro i _
  have h1 : ‖r ^ (i + 1)‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg r) hr (Nat.succ_ne_zero i)
  intro h0
  have heq : r ^ (i + 1) = 1 := by linear_combination -h0
  rw [heq, norm_one] at h1
  exact lt_irrefl 1 h1

private lemma qFac_norm_bounds {r : ℂ} (hr : ‖r‖ < 1) :
    ∃ c C : ℝ, 0 < c ∧ ∀ m : ℕ, c ≤ ‖qFac r m‖ ∧ ‖qFac r m‖ ≤ C := by
  have ht : Tendsto (fun m : ℕ ↦ ‖qFac r m‖) atTop (𝓝 ‖ef r‖) := (ef_tendsto hr).norm
  have hpos : 0 < ‖ef r‖ := norm_pos_iff.mpr (ef_ne_zero hr)
  have hev : ∀ᶠ m in atTop, ‖ef r‖ / 2 ≤ ‖qFac r m‖ ∧ ‖qFac r m‖ ≤ 2 * ‖ef r‖ := by
    filter_upwards [ht.eventually (Icc_mem_nhds (a := ‖ef r‖ / 2) (b := 2 * ‖ef r‖)
      (by linarith) (by linarith))] with m hm
    exact hm
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp hev
  let s : Finset ℕ := Finset.range (K + 1)
  have hs : s.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos K)⟩
  obtain ⟨m₁, hm₁, hmin⟩ := s.exists_min_image (fun m ↦ ‖qFac r m‖) hs
  obtain ⟨m₂, hm₂, hmax⟩ := s.exists_max_image (fun m ↦ ‖qFac r m‖) hs
  refine ⟨min (‖ef r‖ / 2) ‖qFac r m₁‖, max (2 * ‖ef r‖) ‖qFac r m₂‖,
    lt_min (by linarith) (norm_pos_iff.mpr (qFac_ne_zero hr m₁)), fun m ↦ ?_⟩
  by_cases hm : K ≤ m
  · exact ⟨le_trans (min_le_left _ _) (hK m hm).1, le_trans (hK m hm).2 (le_max_left _ _)⟩
  · have hmem : m ∈ s := Finset.mem_range.mpr (by omega)
    exact ⟨le_trans (min_le_right _ _) (hmin m hmem), le_trans (hmax m hmem) (le_max_right _ _)⟩

private lemma th4_eq_ef_sq_div {q : ℂ} (hq : ‖q‖ < 1) :
    th4 q = ef q ^ 2 / ef (q ^ 2) := by
  by_cases hq0 : q = 0
  · subst hq0
    have hef0 : ef 0 = 1 := by simp [ef]
    have hth0 : th4 0 = 1 := by
      unfold th4
      rw [tsum_eq_single (0 : ℤ)]
      · simp
      · intro n hn
        have hne : n.natAbs ^ 2 ≠ 0 := by positivity
        simp [zero_pow hne]
    simp [hef0, hth0]
  · have hq2 : ‖q ^ 2‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
    have hef2 : ef (q ^ 2) ≠ 0 := ef_ne_zero hq2
    obtain ⟨c, C, hc, hbounds⟩ := qFac_norm_bounds hq2
    let F : ℕ → ℤ → ℂ := fun N n ↦
      if -(N : ℤ) ≤ n ∧ n ≤ N then
        (-1 : ℂ) ^ n * q ^ n.natAbs ^ 2 * qBinom (q ^ 2) (2 * N) (n + N).toNat
      else 0
    have hF_tsum : ∀ N : ℕ, ∑' n : ℤ, F N n = ∏ m ∈ Finset.range N, (1 - q ^ (2 * m + 1)) ^ 2 := by
      intro N
      rw [finite_jacobi_th4 hq0 N, tsum_eq_sum (s := Finset.Icc (-(N : ℤ)) N)]
      · refine Finset.sum_congr rfl fun n hn ↦ ?_
        simp only [F, Finset.mem_Icc.mp hn, and_self, ↓reduceIte]
      · intro n hn
        simp only [F, Finset.mem_Icc] at hn ⊢
        simp [hn]
    have hF_lim : ∀ n : ℤ,
        Tendsto (fun N : ℕ ↦ F N n) atTop (𝓝 ((-1 : ℂ) ^ n * q ^ n.natAbs ^ 2 * (ef (q ^ 2))⁻¹)) := by
      intro n
      have hev : ∀ᶠ N : ℕ in atTop,
          F N n = (-1 : ℂ) ^ n * q ^ n.natAbs ^ 2 *
            (qFac (q ^ 2) (2 * N) / (qFac (q ^ 2) (n + N).toNat * qFac (q ^ 2) (2 * N - (n + N).toNat))) := by
        filter_upwards [Filter.eventually_ge_atTop n.natAbs] with N hN
        have hle1 : -(N : ℤ) ≤ n := by omega
        have hle2 : n ≤ N := by omega
        have hk : (n + N).toNat ≤ 2 * N := by omega
        simp only [F, hle1, hle2, and_self, ↓reduceIte]
        congr 1
        have hmul := qBinom_mul_qFac (q ^ 2) (2 * N) (n + N).toNat hk
        have hne1 := qFac_ne_zero hq2 (n + N).toNat
        have hne2 := qFac_ne_zero hq2 (2 * N - (n + N).toNat)
        field_simp [hne1, hne2]
        linear_combination hmul
      refine Tendsto.congr' (hev.mono fun _ h ↦ h.symm) ?_
      have h1 : Tendsto (fun N : ℕ ↦ qFac (q ^ 2) (2 * N)) atTop (𝓝 (ef (q ^ 2))) :=
        (ef_tendsto hq2).comp (Filter.tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ by omega) (fun b ↦ ⟨b, by omega⟩))
      have h2 : Tendsto (fun N : ℕ ↦ qFac (q ^ 2) (n + N).toNat) atTop (𝓝 (ef (q ^ 2))) :=
        (ef_tendsto hq2).comp (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b + n.natAbs, fun N hN ↦ by omega⟩)
      have h3 : Tendsto (fun N : ℕ ↦ qFac (q ^ 2) (2 * N - (n + N).toNat)) atTop (𝓝 (ef (q ^ 2))) :=
        (ef_tendsto hq2).comp (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b + n.natAbs, fun N hN ↦ by omega⟩)
      have hdiv : Tendsto (fun N : ℕ ↦ qFac (q ^ 2) (2 * N) /
          (qFac (q ^ 2) (n + N).toNat * qFac (q ^ 2) (2 * N - (n + N).toNat))) atTop
          (𝓝 (ef (q ^ 2) / (ef (q ^ 2) * ef (q ^ 2)))) :=
        h1.div (h2.mul h3) (mul_ne_zero hef2 hef2)
      rw [show ef (q ^ 2) / (ef (q ^ 2) * ef (q ^ 2)) = (ef (q ^ 2))⁻¹ by field_simp [hef2]] at hdiv
      exact hdiv.const_mul _
    have hF_bound : ∀ N : ℕ, ∀ n : ℤ, ‖F N n‖ ≤ (C / c ^ 2) * ‖q‖ ^ n.natAbs ^ 2 := by
      intro N n
      by_cases h : -(N : ℤ) ≤ n ∧ n ≤ N
      · have hk : (n + N).toNat ≤ 2 * N := by omega
        have hmul := qBinom_mul_qFac (q ^ 2) (2 * N) (n + N).toNat hk
        have hne1 := qFac_ne_zero hq2 (n + N).toNat
        have hne2 := qFac_ne_zero hq2 (2 * N - (n + N).toNat)
        have hqb : qBinom (q ^ 2) (2 * N) (n + N).toNat =
            qFac (q ^ 2) (2 * N) / (qFac (q ^ 2) (n + N).toNat * qFac (q ^ 2) (2 * N - (n + N).toNat)) := by
          field_simp [hne1, hne2]; linear_combination hmul
        simp only [F, h.1, h.2, and_self, ↓reduceIte, hqb, norm_mul, norm_zpow, norm_neg, norm_one,
          one_zpow, one_mul, norm_pow, norm_div]
        have hb1 := (hbounds (2 * N)).2
        have hb2 := (hbounds (n + N).toNat).1
        have hb3 := (hbounds (2 * N - (n + N).toNat)).1
        have hrat : ‖qFac (q ^ 2) (2 * N)‖ /
            (‖qFac (q ^ 2) (n + N).toNat‖ * ‖qFac (q ^ 2) (2 * N - (n + N).toNat)‖) ≤ C / c ^ 2 := by
          rw [sq c]
          exact div_le_div₀ (le_trans hc.le ((hbounds 0).1.trans (hbounds 0).2)) hb1
            (mul_pos hc hc) (mul_le_mul hb2 hb3 hc.le (le_trans hc.le hb2))
        rw [mul_comm (C / c ^ 2)]
        exact mul_le_mul_of_nonneg_left hrat (pow_nonneg (norm_nonneg q) _)
      · simp only [F, h, ↓reduceIte, norm_zero]
        exact mul_nonneg (div_nonneg (le_trans hc.le ((hbounds 0).1.trans (hbounds 0).2)) (sq_nonneg c))
          (pow_nonneg (norm_nonneg q) _)
    have hbound_sum : Summable (fun n : ℤ ↦ (C / c ^ 2) * ‖q‖ ^ n.natAbs ^ 2) := by
      refine Summable.mul_left _ ?_
      have hsub := (summable_th3_term hq).norm
      simpa [norm_pow] using hsub
    have htsum_lim : Tendsto (fun N : ℕ ↦ ∑' n : ℤ, F N n) atTop
        (𝓝 (∑' n : ℤ, (-1 : ℂ) ^ n * q ^ n.natAbs ^ 2 * (ef (q ^ 2))⁻¹)) :=
      tendsto_tsum_of_dominated_convergence hbound_sum hF_lim (Eventually.of_forall hF_bound)
    have hprod_lim : Tendsto (fun N : ℕ ↦ ∏ m ∈ Finset.range N, (1 - q ^ (2 * m + 1)) ^ 2) atTop
        (𝓝 (ef q ^ 2 / ef (q ^ 2) ^ 2)) := by
      have heq_prod : ∀ N : ℕ,
          ∏ m ∈ Finset.range N, (1 - q ^ (2 * m + 1)) ^ 2 =
            (∏ k ∈ Finset.range (2 * N), (1 - q ^ (k + 1))) ^ 2 /
              (qFac (q ^ 2) N) ^ 2 := by
        intro N
        have hne : qFac (q ^ 2) N ≠ 0 := qFac_ne_zero hq2 N
        rw [Finset.prod_pow]
        field_simp [hne]
        rw [← mul_pow]
        exact congrArg (· ^ 2) (prod_odd_mul_even q N)
      simp_rw [heq_prod]
      have h2top : Tendsto (fun N : ℕ ↦ 2 * N) atTop atTop :=
        Filter.tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ by omega) (fun b ↦ ⟨b, by omega⟩)
      exact (((ef_tendsto hq).comp h2top).pow 2).div ((ef_tendsto hq2).pow 2) (pow_ne_zero 2 hef2)
    have huniq := tendsto_nhds_unique (htsum_lim.congr hF_tsum) hprod_lim
    rw [tsum_mul_right] at huniq
    change th4 q * (ef (q ^ 2))⁻¹ = ef q ^ 2 / ef (q ^ 2) ^ 2 at huniq
    field_simp [hef2] at huniq ⊢
    exact huniq

private lemma zeta3_pow_sq_mod3 (n : ℤ) :
    zeta3 ^ n.natAbs ^ 2 = if 3 ∣ n then 1 else zeta3 := by
  have hpow : ∀ k : ℕ, zeta3 ^ k = zeta3 ^ (k % 3) := by
    intro k
    conv_lhs => rw [← Nat.div_add_mod k 3, pow_add, zeta3_pow_three_mul, one_mul]
  rw [hpow]
  have hdvd : ((3 : ℤ) ∣ n) ↔ (3 ∣ n.natAbs) := Int.ofNat_dvd_left
  simp only [hdvd]
  by_cases h : 3 ∣ n.natAbs
  · simp only [h, ↓reduceIte]
    have hm : n.natAbs ^ 2 % 3 = 0 := by
      rcases h with ⟨k, hk⟩
      rw [hk, show (3 * k) ^ 2 = 3 * (3 * k ^ 2) by ring, Nat.mul_mod_right]
    rw [hm, pow_zero]
  · simp only [h, ↓reduceIte]
    have hm : n.natAbs % 3 = 1 ∨ n.natAbs % 3 = 2 := by omega
    have hsq : n.natAbs ^ 2 % 3 = 1 := by
      rw [sq, Nat.mul_mod]
      rcases hm with h1 | h1 <;> simp [h1]
    rw [hsq, pow_one]

private lemma neg_one_zpow_mul (a b : ℤ) :
    (-1 : ℂ) ^ (a + b) = (-1 : ℂ) ^ a * (-1 : ℂ) ^ b :=
  zpow_add₀ (by norm_num) a b

private lemma neg_one_zpow_three_mul (a : ℤ) :
    (-1 : ℂ) ^ (3 * a) = (-1 : ℂ) ^ a := by
  rw [show (3 * a : ℤ) = a + (a + a) by ring, neg_one_zpow_mul, neg_one_zpow_mul]
  have h2 : (-1 : ℂ) ^ a * (-1 : ℂ) ^ a = 1 := by
    rw [← zpow_add₀ (by norm_num), ← two_mul, zpow_mul]; norm_num
  linear_combination (-1 : ℂ) ^ a * h2

private lemma neg_one_zpow_neg (a : ℤ) : (-1 : ℂ) ^ (-a) = (-1 : ℂ) ^ a := by
  rw [zpow_neg]
  have h2 : (-1 : ℂ) ^ a * (-1 : ℂ) ^ a = 1 := by
    rw [← zpow_add₀ (by norm_num), ← two_mul, zpow_mul]; norm_num
  exact inv_eq_of_mul_eq_one_right h2

private lemma summable_prod_w_sq {w : ℂ} (hw : ‖w‖ < 1) :
    Summable (fun p : ℤ × ℤ ↦ ‖w‖ ^ (p.1.natAbs ^ 2 + p.2.natAbs ^ 2)) := by
  have hs : Summable (fun n : ℤ ↦ ‖w‖ ^ n.natAbs ^ 2) := by
    simpa [norm_pow] using (summable_th3_term hw).norm
  simpa [pow_add] using hs.mul_of_nonneg hs (fun _ ↦ pow_nonneg (norm_nonneg w) _)
    (fun _ ↦ pow_nonneg (norm_nonneg w) _)

private lemma th4_mul_th3_sub {w : ℂ} (hw : ‖w‖ < 1) :
    th4 (zeta3 * w) * th3 w - th3 (zeta3 * w) * th4 w =
      4 * (1 - zeta3) * w * ef (w ^ 12) ^ 2 := by
  have hzw : ‖zeta3 * w‖ < 1 := by rw [norm_mul, norm_zeta3, one_mul]; exact hw
  have hprod1 : th4 (zeta3 * w) * th3 w =
      ∑' p : ℤ × ℤ, (-1 : ℂ) ^ p.1 * zeta3 ^ p.1.natAbs ^ 2 *
        w ^ (p.1.natAbs ^ 2 + p.2.natAbs ^ 2) := by
    unfold th4 th3
    rw [tsum_mul_tsum_of_summable_norm (summable_th4_term hzw).norm (summable_th3_term hw).norm]
    congr 1; ext ⟨a, b⟩
    rw [mul_pow, pow_add]; ring
  have hprod2 : th3 (zeta3 * w) * th4 w =
      ∑' p : ℤ × ℤ, (-1 : ℂ) ^ p.2 * zeta3 ^ p.1.natAbs ^ 2 *
        w ^ (p.1.natAbs ^ 2 + p.2.natAbs ^ 2) := by
    unfold th3 th4
    rw [tsum_mul_tsum_of_summable_norm (summable_th3_term hzw).norm (summable_th4_term hw).norm]
    congr 1; ext ⟨a, b⟩
    rw [mul_pow, pow_add]; ring
  have hs_base := summable_prod_w_sq hw
  have hs1 : Summable (fun p : ℤ × ℤ ↦ (-1 : ℂ) ^ p.1 * zeta3 ^ p.1.natAbs ^ 2 *
      w ^ (p.1.natAbs ^ 2 + p.2.natAbs ^ 2)) := by
    refine Summable.of_norm_bounded hs_base fun ⟨a, b⟩ ↦ ?_
    simp [norm_zpow, norm_pow, norm_zeta3]
  have hs2 : Summable (fun p : ℤ × ℤ ↦ (-1 : ℂ) ^ p.2 * zeta3 ^ p.1.natAbs ^ 2 *
      w ^ (p.1.natAbs ^ 2 + p.2.natAbs ^ 2)) := by
    refine Summable.of_norm_bounded hs_base fun ⟨a, b⟩ ↦ ?_
    simp [norm_zpow, norm_pow, norm_zeta3]
  let f : ℤ × ℤ → ℂ := fun p ↦
    ((-1 : ℂ) ^ p.1 - (-1 : ℂ) ^ p.2) * zeta3 ^ p.1.natAbs ^ 2 *
      w ^ (p.1.natAbs ^ 2 + p.2.natAbs ^ 2)
  have hdiff : th4 (zeta3 * w) * th3 w - th3 (zeta3 * w) * th4 w = ∑' p : ℤ × ℤ, f p := by
    rw [hprod1, hprod2, ← hs1.tsum_sub hs2]
    congr 1; ext ⟨a, b⟩; dsimp [f]; ring
  have hsf : Summable f := by
    simpa [f, sub_mul] using hs1.sub hs2
  have hswap : ∑' p : ℤ × ℤ, f p = ∑' p : ℤ × ℤ, f (p.2, p.1) :=
    (Equiv.prodComm ℤ ℤ).tsum_eq f |>.symm
  have hsf_swap : Summable (fun p : ℤ × ℤ ↦ f (p.2, p.1)) :=
    hsf.comp_injective (Equiv.prodComm ℤ ℤ).injective
  have h2lhs : 2 * (th4 (zeta3 * w) * th3 w - th3 (zeta3 * w) * th4 w) =
      ∑' p : ℤ × ℤ, (f p + f (p.2, p.1)) := by
    rw [two_mul, hdiff]
    nth_rw 2 [hswap]
    rw [← hsf.tsum_add hsf_swap]
  let g : ℤ × ℤ → ℂ := fun p ↦
    if (3 : ℤ) ∣ p.1 ∧ ¬((3 : ℤ) ∣ p.2) then
      (1 - zeta3) * ((-1 : ℂ) ^ p.1 - (-1 : ℂ) ^ p.2) * w ^ (p.1.natAbs ^ 2 + p.2.natAbs ^ 2)
    else 0
  have hsg : Summable g := by
    refine Summable.of_norm_bounded (hs_base.mul_left (‖1 - zeta3‖ * 2)) fun ⟨a, b⟩ ↦ ?_
    dsimp [g]
    split_ifs
    · rw [norm_mul, norm_mul, norm_pow]
      have hle : ‖(-1 : ℂ) ^ a - (-1 : ℂ) ^ b‖ ≤ 2 := by
        calc ‖(-1 : ℂ) ^ a - (-1 : ℂ) ^ b‖ ≤ ‖(-1 : ℂ) ^ a‖ + ‖(-1 : ℂ) ^ b‖ := norm_sub_le _ _
          _ = 2 := by simp; norm_num
      have h1 : ‖1 - zeta3‖ * ‖(-1 : ℂ) ^ a - (-1 : ℂ) ^ b‖ ≤ ‖1 - zeta3‖ * 2 :=
        mul_le_mul_of_nonneg_left hle (norm_nonneg _)
      exact mul_le_mul_of_nonneg_right h1 (pow_nonneg (norm_nonneg w) _)
    · rw [norm_zero]; positivity
  have hsg_swap : Summable (fun p : ℤ × ℤ ↦ g (p.2, p.1)) :=
    hsg.comp_injective (Equiv.prodComm ℤ ℤ).injective
  have hpt : ∀ p : ℤ × ℤ, f p + f (p.2, p.1) = g p + g (p.2, p.1) := by
    intro ⟨a, b⟩
    dsimp [f, g]
    rw [zeta3_pow_sq_mod3 a, zeta3_pow_sq_mod3 b]
    by_cases ha : (3 : ℤ) ∣ a <;> by_cases hb : (3 : ℤ) ∣ b <;>
      simp [ha, hb, add_comm] <;> ring
  have hsum_g : th4 (zeta3 * w) * th3 w - th3 (zeta3 * w) * th4 w = ∑' p : ℤ × ℤ, g p := by
    have h2 : 2 * (th4 (zeta3 * w) * th3 w - th3 (zeta3 * w) * th4 w) = 2 * ∑' p : ℤ × ℤ, g p := by
      rw [h2lhs, tsum_congr hpt, hsg.tsum_add hsg_swap, two_mul]
      congr 1
      exact (Equiv.prodComm ℤ ℤ).tsum_eq g
    exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) h2
  -- Now reindex `g` over `(j, k)` with `p.1 = 3*j` and `p.2 = ±(3*k + 1)`
  let g1 : ℤ × ℤ → ℂ := fun p ↦
    if (3 : ℤ) ∣ p.1 ∧ p.2 % 3 = 1 then
      (1 - zeta3) * ((-1 : ℂ) ^ p.1 - (-1 : ℂ) ^ p.2) * w ^ (p.1.natAbs ^ 2 + p.2.natAbs ^ 2)
    else 0
  let g2 : ℤ × ℤ → ℂ := fun p ↦
    if (3 : ℤ) ∣ p.1 ∧ p.2 % 3 = 2 then
      (1 - zeta3) * ((-1 : ℂ) ^ p.1 - (-1 : ℂ) ^ p.2) * w ^ (p.1.natAbs ^ 2 + p.2.natAbs ^ 2)
    else 0
  have hsg1 : Summable g1 := Summable.of_norm_bounded hsg.norm fun p ↦ by
    dsimp [g, g1]; split_ifs <;> first | exact le_rfl | (rw [norm_zero]; exact norm_nonneg _) | omega
  have hsg2 : Summable g2 := Summable.of_norm_bounded hsg.norm fun p ↦ by
    dsimp [g, g2]; split_ifs <;> first | exact le_rfl | (rw [norm_zero]; exact norm_nonneg _) | omega
  have hg_split : ∀ p : ℤ × ℤ, g p = g1 p + g2 p := by
    intro ⟨a, b⟩; dsimp [g, g1, g2]
    have hmod : ¬((3 : ℤ) ∣ b) ↔ b % 3 = 1 ∨ b % 3 = 2 := by omega
    by_cases ha : (3 : ℤ) ∣ a <;> by_cases h1 : b % 3 = 1 <;> by_cases h2 : b % 3 = 2 <;>
      simp [ha, h1, h2, hmod]
  have hg1_eq_g2 : ∑' p : ℤ × ℤ, g2 p = ∑' p : ℤ × ℤ, g1 p := by
    let e : ℤ × ℤ ≃ ℤ × ℤ :=
      { toFun := fun p ↦ (p.1, -p.2), invFun := fun p ↦ (p.1, -p.2),
        left_inv := fun ⟨_, _⟩ ↦ by simp, right_inv := fun ⟨_, _⟩ ↦ by simp }
    rw [← e.tsum_eq g2]
    congr 1; ext ⟨a, b⟩
    dsimp [e, g1, g2]
    have hmod : (-b) % 3 = 2 ↔ b % 3 = 1 := by omega
    simp only [hmod, neg_one_zpow_neg, Int.natAbs_neg]
  have hsum_g1 : th4 (zeta3 * w) * th3 w - th3 (zeta3 * w) * th4 w = 2 * ∑' p : ℤ × ℤ, g1 p := by
    rw [hsum_g, tsum_congr hg_split, hsg1.tsum_add hsg2, hg1_eq_g2, two_mul]
  -- Embed `(m, n) ↦ (3*(m+n), 3*(m-n)+1)` into the support of `g1`!
  let Φ : ℤ × ℤ → ℤ × ℤ := fun q ↦ (3 * (q.1 + q.2), 3 * (q.1 - q.2) + 1)
  have hΦ_inj : Function.Injective Φ := by
    intro ⟨m₁, n₁⟩ ⟨m₂, n₂⟩ h
    simp only [Φ, Prod.mk.injEq] at h
    ext <;> omega
  have hΦ_supp : ∀ p : ℤ × ℤ, p ∉ Set.range Φ → g1 p = 0 := by
    intro ⟨a, b⟩ hp
    dsimp [g1]
    split_ifs with h
    · rcases h.1 with ⟨j, rfl⟩
      have hb : b = 3 * (b / 3) + 1 := by omega
      set k := b / 3
      by_cases hpar : 2 ∣ (j + k)
      · exfalso
        rcases hpar with ⟨m, hm⟩
        refine hp ⟨(m, j - m), ?_⟩
        simp only [Φ, Prod.mk.injEq]
        omega
      · have hjk : (-1 : ℂ) ^ (3 * j) - (-1 : ℂ) ^ b = 0 := by
          rw [hb, neg_one_zpow_mul, neg_one_zpow_three_mul, neg_one_zpow_three_mul, zpow_one]
          have hodd : ∃ t : ℤ, j = 2 * t + 1 - k := ⟨(j + k - 1) / 2, by omega⟩
          rcases hodd with ⟨t, rfl⟩
          rw [show (2 * t + 1 - k : ℤ) = 2 * t + 1 + (-k) by ring,
            neg_one_zpow_mul, neg_one_zpow_mul, neg_one_zpow_neg]
          have h2t : (-1 : ℂ) ^ (2 * t) = 1 := by rw [zpow_mul]; norm_num
          rw [h2t]; ring
        rw [hjk, mul_zero, zero_mul]
    · rfl
  have hsum_Φ : ∑' p : ℤ × ℤ, g1 p = ∑' q : ℤ × ℤ, g1 (Φ q) :=
    (hΦ_inj.tsum_eq (fun p hp ↦ by by_contra hmem; exact hp (hΦ_supp p hmem))).symm
  have hΦ_eval : ∀ q : ℤ × ℤ, g1 (Φ q) =
      2 * (1 - zeta3) * w *
        (((-1 : ℂ) ^ q.1 * (w ^ 12) ^ pentagonal (-q.1)) *
         ((-1 : ℂ) ^ q.2 * (w ^ 12) ^ pentagonal q.2)) := by
    intro ⟨m, n⟩
    dsimp [g1, Φ]
    have hcond : (3 : ℤ) ∣ (3 * (m + n)) ∧ (3 * (m - n) + 1) % 3 = 1 := ⟨dvd_mul_right 3 _, by omega⟩
    simp only [hcond, and_self, ↓reduceIte]
    have hsign : (-1 : ℂ) ^ (3 * (m + n)) - (-1 : ℂ) ^ (3 * (m - n) + 1) =
        2 * ((-1 : ℂ) ^ m * (-1 : ℂ) ^ n) := by
      rw [neg_one_zpow_three_mul, neg_one_zpow_mul (3 * (m - n)) 1, neg_one_zpow_three_mul,
        zpow_one, neg_one_zpow_mul, sub_eq_add_neg m n, neg_one_zpow_mul, neg_one_zpow_neg]
      ring
    have hexp : (3 * (m + n)).natAbs ^ 2 + (3 * (m - n) + 1).natAbs ^ 2 =
        1 + 12 * pentagonal (-m) + 12 * pentagonal n := by
      zify
      rw [sq_abs, sq_abs]
      have h1 := two_mul_natCast_pentagonal_neg m
      have h2 := two_mul_natCast_pentagonal n
      linarith
    rw [hsign, hexp, pow_add, pow_add, pow_one, pow_mul, pow_mul]
    ring
  have hw12 : ‖w ^ 12‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg w) hw (by norm_num)
  have htsum_m : ∑' m : ℤ, (-1 : ℂ) ^ m * (w ^ 12) ^ pentagonal (-m) = ef (w ^ 12) := by
    rw [ef_eq_pentagonal_tsum hw12]
    rw [← (Equiv.neg ℤ).tsum_eq (fun m ↦ (-1 : ℂ) ^ m * (w ^ 12) ^ pentagonal m)]
    congr 1; ext m
    change (-1 : ℂ) ^ m * (w ^ 12) ^ pentagonal (-m) = (-1 : ℂ) ^ (-m) * (w ^ 12) ^ pentagonal (-m)
    rw [neg_one_zpow_neg]
  have hs_neg_m : Summable (fun m : ℤ ↦ (-1 : ℂ) ^ m * (w ^ 12) ^ pentagonal (-m)) := by
    have h := (summable_int_pentagonal hw12).comp_injective neg_injective
    exact h.congr fun m ↦ by dsimp; rw [neg_one_zpow_neg]
  have hs_n : Summable (fun n : ℤ ↦ (-1 : ℂ) ^ n * (w ^ 12) ^ pentagonal n) :=
    summable_int_pentagonal hw12
  rw [hsum_g1, hsum_Φ, tsum_congr hΦ_eval, tsum_mul_left,
    ← tsum_mul_tsum_of_summable_norm hs_neg_m.norm hs_n.norm,
    htsum_m, ← ef_eq_pentagonal_tsum hw12]
  ring

private lemma chi_symm_mod3 (x y : ℤ) :
    (zeta3 ^ (x + y).natAbs ^ 2 + zeta3 ^ (x - y).natAbs ^ 2 + (zeta3 ^ 2) ^ y.natAbs ^ 2) +
    (zeta3 ^ (y + x).natAbs ^ 2 + zeta3 ^ (y - x).natAbs ^ 2 + (zeta3 ^ 2) ^ x.natAbs ^ 2) =
    (if (3 : ℤ) ∣ y then 3 * zeta3 ^ x.natAbs ^ 2 else 0) +
    (if (3 : ℤ) ∣ x then 3 * zeta3 ^ y.natAbs ^ 2 else 0) := by
  have hz2 : ∀ n : ℤ, (zeta3 ^ 2) ^ n.natAbs ^ 2 = if (3 : ℤ) ∣ n then 1 else zeta3 ^ 2 := by
    intro n
    rw [← pow_mul, mul_comm 2, pow_mul, zeta3_pow_sq_mod3]
    split_ifs <;> simp
  rw [zeta3_pow_sq_mod3, zeta3_pow_sq_mod3, zeta3_pow_sq_mod3, zeta3_pow_sq_mod3,
    zeta3_pow_sq_mod3, zeta3_pow_sq_mod3, hz2, hz2]
  have h3 := zeta3_sq_add_zeta3_add_one
  have hx : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  have hy : y % 3 = 0 ∨ y % 3 = 1 ∨ y % 3 = 2 := by omega
  rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;>
    simp only [Int.dvd_iff_emod_eq_zero,
      show (x + y) % 3 = (x % 3 + y % 3) % 3 from Int.add_emod x y 3,
      show (x - y) % 3 = (x % 3 - y % 3) % 3 from Int.sub_emod x y 3,
      show (y + x) % 3 = (y % 3 + x % 3) % 3 from Int.add_emod y x 3,
      show (y - x) % 3 = (y % 3 - x % 3) % 3 from Int.sub_emod y x 3,
      hx, hy] <;>
    norm_num <;>
    first | linear_combination 0 | linear_combination h3

private lemma th4_mul_th3_add {w : ℂ} (hw : ‖w‖ < 1) :
    th4 (zeta3 * w) * th3 w + th3 (zeta3 * w) * th4 w +
      th4 (w ^ 2) * th4 (zeta3 ^ 2 * w ^ 2) =
    3 * th4 (zeta3 * w ^ 2) * th4 (w ^ 18) := by
  have hzw : ‖zeta3 * w‖ < 1 := by rw [norm_mul, norm_zeta3, one_mul]; exact hw
  have hw2 : ‖w ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg w) hw (by norm_num)
  have hzw2 : ‖zeta3 * w ^ 2‖ < 1 := by rw [norm_mul, norm_zeta3, one_mul]; exact hw2
  have hz2w2 : ‖zeta3 ^ 2 * w ^ 2‖ < 1 := by
    rw [norm_mul, norm_pow, norm_zeta3, one_pow, one_mul]; exact hw2
  have hw18 : ‖w ^ 18‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg w) hw (by norm_num)
  have hprod1 : th4 (zeta3 * w) * th3 w =
      ∑' p : ℤ × ℤ, (-1 : ℂ) ^ p.1 * zeta3 ^ p.1.natAbs ^ 2 *
        w ^ (p.1.natAbs ^ 2 + p.2.natAbs ^ 2) := by
    unfold th4 th3
    rw [tsum_mul_tsum_of_summable_norm (summable_th4_term hzw).norm (summable_th3_term hw).norm]
    congr 1; ext ⟨a, b⟩; rw [mul_pow, pow_add]; ring
  have hprod2 : th3 (zeta3 * w) * th4 w =
      ∑' p : ℤ × ℤ, (-1 : ℂ) ^ p.2 * zeta3 ^ p.1.natAbs ^ 2 *
        w ^ (p.1.natAbs ^ 2 + p.2.natAbs ^ 2) := by
    unfold th3 th4
    rw [tsum_mul_tsum_of_summable_norm (summable_th3_term hzw).norm (summable_th4_term hw).norm]
    congr 1; ext ⟨a, b⟩; rw [mul_pow, pow_add]; ring
  have hs_base := summable_prod_w_sq hw
  have hs1 : Summable (fun p : ℤ × ℤ ↦ (-1 : ℂ) ^ p.1 * zeta3 ^ p.1.natAbs ^ 2 *
      w ^ (p.1.natAbs ^ 2 + p.2.natAbs ^ 2)) :=
    Summable.of_norm_bounded hs_base fun ⟨a, b⟩ ↦ by simp [norm_zpow, norm_pow, norm_zeta3]
  have hs2 : Summable (fun p : ℤ × ℤ ↦ (-1 : ℂ) ^ p.2 * zeta3 ^ p.1.natAbs ^ 2 *
      w ^ (p.1.natAbs ^ 2 + p.2.natAbs ^ 2)) :=
    Summable.of_norm_bounded hs_base fun ⟨a, b⟩ ↦ by simp [norm_zpow, norm_pow, norm_zeta3]
  let f12 : ℤ × ℤ → ℂ := fun p ↦
    ((-1 : ℂ) ^ p.1 + (-1 : ℂ) ^ p.2) * zeta3 ^ p.1.natAbs ^ 2 *
      w ^ (p.1.natAbs ^ 2 + p.2.natAbs ^ 2)
  have h12 : th4 (zeta3 * w) * th3 w + th3 (zeta3 * w) * th4 w = ∑' p : ℤ × ℤ, f12 p := by
    rw [hprod1, hprod2, ← hs1.tsum_add hs2]
    congr 1; ext ⟨a, b⟩; dsimp [f12]; ring
  let Ψ : ℤ × ℤ → ℤ × ℤ := fun q ↦ (q.1 + q.2, q.1 - q.2)
  have hΨ_inj : Function.Injective Ψ := by
    intro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
    simp only [Ψ, Prod.mk.injEq] at h; ext <;> omega
  have hΨ_supp : ∀ p : ℤ × ℤ, p ∉ Set.range Ψ → f12 p = 0 := by
    intro ⟨a, b⟩ hp
    dsimp [f12]
    by_cases hpar : (2 : ℤ) ∣ (a + b)
    · exfalso
      rcases hpar with ⟨x, hx⟩
      refine hp ⟨(x, a - x), ?_⟩
      simp only [Ψ, Prod.mk.injEq]; omega
    · have hzero : (-1 : ℂ) ^ a + (-1 : ℂ) ^ b = 0 := by
        have hodd : ∃ t : ℤ, a = 2 * t + 1 - b := ⟨(a + b - 1) / 2, by omega⟩
        rcases hodd with ⟨t, rfl⟩
        rw [show (2 * t + 1 - b : ℤ) = 2 * t + 1 + (-b) by ring,
          neg_one_zpow_mul, neg_one_zpow_mul, neg_one_zpow_neg]
        have h2t : (-1 : ℂ) ^ (2 * t) = 1 := by rw [zpow_mul]; norm_num
        rw [h2t]; ring
      rw [hzero, zero_mul, zero_mul]
  have h12_Ψ : th4 (zeta3 * w) * th3 w + th3 (zeta3 * w) * th4 w =
      ∑' q : ℤ × ℤ, 2 * (-1 : ℂ) ^ (q.1 + q.2) * zeta3 ^ (q.1 + q.2).natAbs ^ 2 *
        (w ^ 2) ^ (q.1.natAbs ^ 2 + q.2.natAbs ^ 2) := by
    rw [h12, ← hΨ_inj.tsum_eq (fun p hp ↦ by by_contra hmem; exact hp (hΨ_supp p hmem))]
    congr 1; ext ⟨x, y⟩
    dsimp [f12, Ψ]
    have hsign : (-1 : ℂ) ^ (x + y) + (-1 : ℂ) ^ (x - y) = 2 * (-1 : ℂ) ^ (x + y) := by
      rw [sub_eq_add_neg, neg_one_zpow_mul, neg_one_zpow_mul, neg_one_zpow_neg]; ring
    have hexp : (x + y).natAbs ^ 2 + (x - y).natAbs ^ 2 = 2 * (x.natAbs ^ 2 + y.natAbs ^ 2) := by
      zify; rw [sq_abs, sq_abs, sq_abs, sq_abs]; ring
    rw [hsign, hexp, pow_mul]
  have hs_w2 : Summable (fun q : ℤ × ℤ ↦ ‖w ^ 2‖ ^ (q.1.natAbs ^ 2 + q.2.natAbs ^ 2)) :=
    summable_prod_w_sq hw2
  let hA : ℤ × ℤ → ℂ := fun q ↦
    (-1 : ℂ) ^ (q.1 + q.2) * zeta3 ^ (q.1 + q.2).natAbs ^ 2 *
      (w ^ 2) ^ (q.1.natAbs ^ 2 + q.2.natAbs ^ 2)
  let hB : ℤ × ℤ → ℂ := fun q ↦
    (-1 : ℂ) ^ (q.1 + q.2) * zeta3 ^ (q.1 - q.2).natAbs ^ 2 *
      (w ^ 2) ^ (q.1.natAbs ^ 2 + q.2.natAbs ^ 2)
  have hshA : Summable hA := Summable.of_norm_bounded hs_w2 fun ⟨x, y⟩ ↦ by
    dsimp [hA]; simp [norm_zpow, norm_pow, norm_zeta3]
  have hshB : Summable hB := Summable.of_norm_bounded hs_w2 fun ⟨x, y⟩ ↦ by
    dsimp [hB]; simp [norm_zpow, norm_pow, norm_zeta3]
  have hhA_eq_hB : ∑' q : ℤ × ℤ, hA q = ∑' q : ℤ × ℤ, hB q := by
    let e : ℤ × ℤ ≃ ℤ × ℤ :=
      { toFun := fun q ↦ (q.1, -q.2), invFun := fun q ↦ (q.1, -q.2),
        left_inv := fun ⟨_, _⟩ ↦ by simp, right_inv := fun ⟨_, _⟩ ↦ by simp }
    rw [← e.tsum_eq hB]
    congr 1; ext ⟨x, y⟩
    dsimp [e, hA, hB]
    rw [sub_neg_eq_add, neg_one_zpow_mul, neg_one_zpow_mul, neg_one_zpow_neg, Int.natAbs_neg]
  have h12_AB : th4 (zeta3 * w) * th3 w + th3 (zeta3 * w) * th4 w =
      ∑' q : ℤ × ℤ, (hA q + hB q) := by
    rw [hshA.tsum_add hshB, ← hhA_eq_hB, ← two_mul, h12_Ψ, ← tsum_mul_left]
    congr 1; ext ⟨x, y⟩; dsimp [hA]; ring
  let hC : ℤ × ℤ → ℂ := fun q ↦
    (-1 : ℂ) ^ (q.1 + q.2) * (zeta3 ^ 2) ^ q.2.natAbs ^ 2 *
      (w ^ 2) ^ (q.1.natAbs ^ 2 + q.2.natAbs ^ 2)
  have hshC : Summable hC := Summable.of_norm_bounded hs_w2 fun ⟨x, y⟩ ↦ by
    dsimp [hC]; simp [norm_zpow, norm_pow, norm_zeta3]
  have hprod3 : th4 (w ^ 2) * th4 (zeta3 ^ 2 * w ^ 2) = ∑' q : ℤ × ℤ, hC q := by
    unfold th4
    rw [tsum_mul_tsum_of_summable_norm (summable_th4_term hw2).norm (summable_th4_term hz2w2).norm]
    congr 1; ext ⟨x, y⟩
    dsimp [hC]
    rw [neg_one_zpow_mul, mul_pow, pow_add]; ring
  let H : ℤ × ℤ → ℂ := fun q ↦ hA q + hB q + hC q
  have hsH : Summable H := (hshA.add hshB).add hshC
  have hsH_swap : Summable (fun q : ℤ × ℤ ↦ H (q.2, q.1)) :=
    hsH.comp_injective (Equiv.prodComm ℤ ℤ).injective
  have hLHS : th4 (zeta3 * w) * th3 w + th3 (zeta3 * w) * th4 w +
      th4 (w ^ 2) * th4 (zeta3 ^ 2 * w ^ 2) = ∑' q : ℤ × ℤ, H q := by
    rw [h12_AB, hprod3, ← (hshA.add hshB).tsum_add hshC]
  let R : ℤ × ℤ → ℂ := fun q ↦
    if (3 : ℤ) ∣ q.2 then
      3 * (-1 : ℂ) ^ (q.1 + q.2) * zeta3 ^ q.1.natAbs ^ 2 *
        (w ^ 2) ^ (q.1.natAbs ^ 2 + q.2.natAbs ^ 2)
    else 0
  have hsR : Summable R := Summable.of_norm_bounded (hs_w2.mul_left 3) fun ⟨x, y⟩ ↦ by
    dsimp [R]; split_ifs
    · simp [norm_zpow, norm_pow, norm_zeta3]
    · rw [norm_zero]; positivity
  have hsR_swap : Summable (fun q : ℤ × ℤ ↦ R (q.2, q.1)) :=
    hsR.comp_injective (Equiv.prodComm ℤ ℤ).injective
  have hH_symm : ∀ q : ℤ × ℤ, H q + H (q.2, q.1) = R q + R (q.2, q.1) := by
    intro ⟨x, y⟩
    have hchi := chi_symm_mod3 x y
    dsimp [H, hA, hB, hC, R]
    have hcom1 : (-1 : ℂ) ^ (y + x) = (-1 : ℂ) ^ (x + y) := by rw [add_comm]
    have hcom2 : (w ^ 2) ^ (y.natAbs ^ 2 + x.natAbs ^ 2) = (w ^ 2) ^ (x.natAbs ^ 2 + y.natAbs ^ 2) := by
      rw [add_comm]
    rw [hcom1, hcom2]
    split_ifs at hchi ⊢ <;>
      linear_combination (-1 : ℂ) ^ (x + y) * (w ^ 2) ^ (x.natAbs ^ 2 + y.natAbs ^ 2) * hchi
  have hLHS_R : th4 (zeta3 * w) * th3 w + th3 (zeta3 * w) * th4 w +
      th4 (w ^ 2) * th4 (zeta3 ^ 2 * w ^ 2) = ∑' q : ℤ × ℤ, R q := by
    have hHsw : ∑' q : ℤ × ℤ, H q = ∑' q : ℤ × ℤ, H (q.2, q.1) :=
      ((Equiv.prodComm ℤ ℤ).tsum_eq H).symm
    have hRsw : ∑' q : ℤ × ℤ, R q = ∑' q : ℤ × ℤ, R (q.2, q.1) :=
      ((Equiv.prodComm ℤ ℤ).tsum_eq R).symm
    have h2 : 2 * (∑' q : ℤ × ℤ, H q) = 2 * (∑' q : ℤ × ℤ, R q) := by
      rw [two_mul, two_mul]
      nth_rw 2 [hHsw]
      nth_rw 2 [hRsw]
      rw [← hsH.tsum_add hsH_swap, ← hsR.tsum_add hsR_swap]
      exact tsum_congr hH_symm
    rw [hLHS]
    exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) h2
  -- Reindex `R` by `(x, v) ↦ (x, 3 * v)`
  let Υ : ℤ × ℤ → ℤ × ℤ := fun q ↦ (q.1, 3 * q.2)
  have hΥ_inj : Function.Injective Υ := by
    intro ⟨x₁, v₁⟩ ⟨x₂, v₂⟩ h; simp only [Υ, Prod.mk.injEq] at h; ext <;> omega
  have hΥ_supp : ∀ q : ℤ × ℤ, q ∉ Set.range Υ → R q = 0 := by
    intro ⟨x, y⟩ hq
    dsimp [R]
    split_ifs with h
    · exfalso; rcases h with ⟨v, rfl⟩; exact hq ⟨(x, v), rfl⟩
    · rfl
  rw [hLHS_R, ← hΥ_inj.tsum_eq (fun q hq ↦ by by_contra hmem; exact hq (hΥ_supp q hmem))]
  have hRHS_prod : 3 * th4 (zeta3 * w ^ 2) * th4 (w ^ 18) =
      ∑' q : ℤ × ℤ, 3 * ((-1 : ℂ) ^ q.1 * (zeta3 * w ^ 2) ^ q.1.natAbs ^ 2 *
        ((-1 : ℂ) ^ q.2 * (w ^ 18) ^ q.2.natAbs ^ 2)) := by
    rw [mul_assoc, th4, th4,
      tsum_mul_tsum_of_summable_norm (summable_th4_term hzw2).norm (summable_th4_term hw18).norm,
      ← tsum_mul_left]
  rw [hRHS_prod]
  congr 1; ext ⟨x, v⟩
  dsimp [R, Υ]
  simp only [dvd_mul_right, ↓reduceIte]
  rw [neg_one_zpow_mul, neg_one_zpow_three_mul, mul_pow, pow_add, ← pow_mul, ← pow_mul,
    show (3 * v).natAbs = 3 * v.natAbs by simp [Int.natAbs_mul]]
  have he : 2 * (3 * v.natAbs) ^ 2 = 18 * v.natAbs ^ 2 := by ring
  rw [he]
  ring

private lemma th4_mul_three {z : ℂ} (hz : ‖z‖ < 1) :
    th4 z * th4 (zeta3 * z) * th4 (zeta3 ^ 2 * z) * th4 (z ^ 9) = th4 (z ^ 3) ^ 4 := by
  have hz2 : ‖z ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg z) hz (by norm_num)
  have hz3 : ‖z ^ 3‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg z) hz (by norm_num)
  have hz6 : ‖z ^ 6‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg z) hz (by norm_num)
  have hz9 : ‖z ^ 9‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg z) hz (by norm_num)
  have hz18 : ‖z ^ 18‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg z) hz (by norm_num)
  have hzz : ‖zeta3 * z‖ < 1 := by rw [norm_mul, norm_zeta3, one_mul]; exact hz
  have hzz2 : ‖zeta3 ^ 2 * z‖ < 1 := by
    rw [norm_mul, norm_pow, norm_zeta3, one_pow, one_mul]; exact hz
  have hz2z : ‖zeta3 * z ^ 2‖ < 1 := by rw [norm_mul, norm_zeta3, one_mul]; exact hz2
  have hz2z2 : ‖zeta3 ^ 2 * z ^ 2‖ < 1 := by
    rw [norm_mul, norm_pow, norm_zeta3, one_pow, one_mul]; exact hz2
  rw [th4_eq_ef_sq_div hz, th4_eq_ef_sq_div hzz, th4_eq_ef_sq_div hzz2,
    th4_eq_ef_sq_div hz9, th4_eq_ef_sq_div hz3]
  have hp1 : (zeta3 * z) ^ 2 = zeta3 ^ 2 * z ^ 2 := by ring
  have hp2 : (zeta3 ^ 2 * z) ^ 2 = zeta3 * z ^ 2 := by
    have hc := zeta3_cube
    linear_combination z ^ 2 * zeta3 * hc
  have hp3 : (z ^ 9) ^ 2 = z ^ 18 := by ring
  have hp4 : (z ^ 3) ^ 2 = z ^ 6 := by ring
  have hp5 : (z ^ 2) ^ 3 = z ^ 6 := by ring
  have hp6 : (z ^ 2) ^ 9 = z ^ 18 := by ring
  rw [hp1, hp2, hp3, hp4]
  have h3a := ef_mul_three hz
  have h3b := ef_mul_three hz2
  rw [hp5, hp6] at h3b
  have hne1 : ef (z ^ 2) ≠ 0 := ef_ne_zero hz2
  have hne2 : ef (zeta3 * z ^ 2) ≠ 0 := ef_ne_zero hz2z
  have hne3 : ef (zeta3 ^ 2 * z ^ 2) ≠ 0 := ef_ne_zero hz2z2
  have hne4 : ef (z ^ 6) ≠ 0 := ef_ne_zero hz6
  have hne5 : ef (z ^ 18) ≠ 0 := ef_ne_zero hz18
  have hmain : (ef z * ef (zeta3 * z) * ef (zeta3 ^ 2 * z) * ef (z ^ 9)) ^ 2 * ef (z ^ 6) ^ 4 =
      ef (z ^ 3) ^ 8 * (ef (z ^ 2) * ef (zeta3 * z ^ 2) * ef (zeta3 ^ 2 * z ^ 2) * ef (z ^ 18)) := by
    rw [h3a, h3b]; ring
  have hdiv : (ef z ^ 2 / ef (z ^ 2)) * (ef (zeta3 * z) ^ 2 / ef (zeta3 ^ 2 * z ^ 2)) *
      (ef (zeta3 ^ 2 * z) ^ 2 / ef (zeta3 * z ^ 2)) * (ef (z ^ 9) ^ 2 / ef (z ^ 18)) =
      (ef (z ^ 3) ^ 2 / ef (z ^ 6)) ^ 4 := by
    rw [div_pow, div_mul_div_comm, div_mul_div_comm, div_mul_div_comm]
    rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero hne1 hne3) hne2) hne5) (pow_ne_zero 4 hne4)]
    linear_combination hmain
  exact hdiv

private lemma h1_disc_identity {w : ℂ} (hw : ‖w‖ < 1) :
    let c := ef (zeta3 * w) * ef (-w)
    let d := ef w * ef (-zeta3 * w)
    ef (w ^ 6) ^ 8 * (c ^ 2 - d ^ 2) ^ 2 +
      16 * zeta3 * w ^ 2 * ef (w ^ 12) ^ 8 * c * d * (c ^ 2 + c * d + d ^ 2) = 0 := by
  intro c d
  have hneg : ‖-w‖ < 1 := by rwa [norm_neg]
  have hzw : ‖zeta3 * w‖ < 1 := by rw [norm_mul, norm_zeta3, one_mul]; exact hw
  have hnzw : ‖-(zeta3 * w)‖ < 1 := by rwa [norm_neg]
  have hw2 : ‖w ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg w) hw (by norm_num)
  have hw4 : ‖w ^ 4‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg w) hw (by norm_num)
  have hw6 : ‖w ^ 6‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg w) hw (by norm_num)
  have hw12 : ‖w ^ 12‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg w) hw (by norm_num)
  have hz2w2 : ‖zeta3 ^ 2 * w ^ 2‖ < 1 := by
    rw [norm_mul, norm_pow, norm_zeta3, one_pow, one_mul]; exact hw2
  have hzw4 : ‖zeta3 * w ^ 4‖ < 1 := by rw [norm_mul, norm_zeta3, one_mul]; exact hw4
  have hne_w2 : ef (w ^ 2) ≠ 0 := ef_ne_zero hw2
  have hne_w4 : ef (w ^ 4) ≠ 0 := ef_ne_zero hw4
  have hne_z2w2 : ef (zeta3 ^ 2 * w ^ 2) ≠ 0 := ef_ne_zero hz2w2
  have hne_zw4 : ef (zeta3 * w ^ 4) ≠ 0 := ef_ne_zero hzw4
  have hne_w12 : ef (w ^ 12) ≠ 0 := ef_ne_zero hw12
  have hc2 : c ^ 2 = ef (w ^ 2) * ef (zeta3 ^ 2 * w ^ 2) * (th4 (zeta3 * w) * th3 w) := by
    dsimp only [c]
    rw [th4_eq_ef_sq_div hzw, th3_eq_th4_neg, th4_eq_ef_sq_div hneg]
    have hp1 : (zeta3 * w) ^ 2 = zeta3 ^ 2 * w ^ 2 := by ring
    have hp2 : (-w) ^ 2 = w ^ 2 := by ring
    rw [hp1, hp2]
    field_simp [hne_w2, hne_z2w2]
  have hd2 : d ^ 2 = ef (w ^ 2) * ef (zeta3 ^ 2 * w ^ 2) * (th3 (zeta3 * w) * th4 w) := by
    dsimp only [d]
    rw [th3_eq_th4_neg, th4_eq_ef_sq_div hnzw, th4_eq_ef_sq_div hw]
    have hp1 : (-(zeta3 * w)) ^ 2 = zeta3 ^ 2 * w ^ 2 := by ring
    have hp2 : -zeta3 * w = -(zeta3 * w) := by ring
    rw [hp1, hp2]
    field_simp [hne_w2, hne_z2w2]
  have hcd : c * d = ef (w ^ 2) * ef (zeta3 ^ 2 * w ^ 2) * (th4 (w ^ 2) * th4 (zeta3 ^ 2 * w ^ 2)) := by
    dsimp only [c, d]
    rw [th4_eq_ef_sq_div hw2, th4_eq_ef_sq_div hz2w2]
    have hp1 : (w ^ 2) ^ 2 = w ^ 4 := by ring
    have hp2 : (zeta3 ^ 2 * w ^ 2) ^ 2 = zeta3 * w ^ 4 := by
      have hc := zeta3_cube
      linear_combination w ^ 4 * zeta3 * hc
    have hp3 : (zeta3 * w) ^ 2 = zeta3 ^ 2 * w ^ 2 := by ring
    have hp4 : (zeta3 * w) ^ 4 = zeta3 * w ^ 4 := by
      have hc := zeta3_cube
      linear_combination w ^ 4 * zeta3 * hc
    have hp5 : -zeta3 * w = -(zeta3 * w) := by ring
    have h2a := ef_mul_ef_neg hw
    have h2b := ef_mul_ef_neg hzw
    rw [hp3, hp4] at h2b
    rw [hp1, hp2, hp5]
    have hmain : ef (zeta3 * w) * ef (-w) * (ef w * ef (-(zeta3 * w))) *
        (ef (w ^ 4) * ef (zeta3 * w ^ 4)) =
        ef (w ^ 2) ^ 3 * ef (zeta3 ^ 2 * w ^ 2) ^ 3 := by
      calc
        ef (zeta3 * w) * ef (-w) * (ef w * ef (-(zeta3 * w))) * (ef (w ^ 4) * ef (zeta3 * w ^ 4))
            = (ef w * ef (-w) * ef (w ^ 4)) * (ef (zeta3 * w) * ef (-(zeta3 * w)) * ef (zeta3 * w ^ 4)) := by
          ring
        _ = ef (w ^ 2) ^ 3 * ef (zeta3 ^ 2 * w ^ 2) ^ 3 := by rw [h2a, h2b]
    field_simp [hne_w4, hne_zw4]
    linear_combination hmain
  have hdiff : c ^ 2 - d ^ 2 =
      4 * (1 - zeta3) * w * ef (w ^ 2) * ef (zeta3 ^ 2 * w ^ 2) * ef (w ^ 12) ^ 2 := by
    rw [hc2, hd2]
    have hsub := th4_mul_th3_sub hw
    linear_combination ef (w ^ 2) * ef (zeta3 ^ 2 * w ^ 2) * hsub
  have hdiff_sq : (c ^ 2 - d ^ 2) ^ 2 =
      -48 * zeta3 * w ^ 2 * ef (w ^ 2) ^ 2 * ef (zeta3 ^ 2 * w ^ 2) ^ 2 * ef (w ^ 12) ^ 4 := by
    rw [hdiff]
    have h1z : (1 - zeta3) ^ 2 = -3 * zeta3 := by
      have h3 := zeta3_sq_add_zeta3_add_one
      linear_combination h3
    calc
      (4 * (1 - zeta3) * w * ef (w ^ 2) * ef (zeta3 ^ 2 * w ^ 2) * ef (w ^ 12) ^ 2) ^ 2
          = 16 * (1 - zeta3) ^ 2 * w ^ 2 * ef (w ^ 2) ^ 2 * ef (zeta3 ^ 2 * w ^ 2) ^ 2 * ef (w ^ 12) ^ 4 := by
        ring
      _ = _ := by rw [h1z]; ring
  have hsum : c ^ 2 + c * d + d ^ 2 =
      3 * ef (w ^ 2) * ef (zeta3 ^ 2 * w ^ 2) * th4 (zeta3 * w ^ 2) * th4 (w ^ 18) := by
    rw [hc2, hd2, hcd]
    have hadd := th4_mul_th3_add hw
    linear_combination ef (w ^ 2) * ef (zeta3 ^ 2 * w ^ 2) * hadd
  have hth3 : th4 (w ^ 2) * th4 (zeta3 * w ^ 2) * th4 (zeta3 ^ 2 * w ^ 2) * th4 (w ^ 18) =
      ef (w ^ 6) ^ 8 / ef (w ^ 12) ^ 4 := by
    have h := th4_mul_three hw2
    have hp1 : (w ^ 2) ^ 9 = w ^ 18 := by ring
    have hp2 : (w ^ 2) ^ 3 = w ^ 6 := by ring
    have hp3 : (w ^ 6) ^ 2 = w ^ 12 := by ring
    rw [hp1, hp2, th4_eq_ef_sq_div hw6, hp3] at h
    rw [h, div_pow, ← pow_mul]
  rw [hdiff_sq, hsum]
  have hprod : th4 (w ^ 2) * th4 (zeta3 ^ 2 * w ^ 2) * (th4 (zeta3 * w ^ 2) * th4 (w ^ 18)) =
      ef (w ^ 6) ^ 8 / ef (w ^ 12) ^ 4 := by
    rw [← hth3]; ring
  have hprod' : th4 (w ^ 2) * th4 (zeta3 ^ 2 * w ^ 2) * th4 (zeta3 * w ^ 2) * th4 (w ^ 18) *
      ef (w ^ 12) ^ 4 = ef (w ^ 6) ^ 8 := by
    calc
      th4 (w ^ 2) * th4 (zeta3 ^ 2 * w ^ 2) * th4 (zeta3 * w ^ 2) * th4 (w ^ 18) * ef (w ^ 12) ^ 4
          = (th4 (w ^ 2) * th4 (zeta3 ^ 2 * w ^ 2) * (th4 (zeta3 * w ^ 2) * th4 (w ^ 18))) *
              ef (w ^ 12) ^ 4 := by ring
      _ = (ef (w ^ 6) ^ 8 / ef (w ^ 12) ^ 4) * ef (w ^ 12) ^ 4 := by rw [hprod]
      _ = ef (w ^ 6) ^ 8 := div_mul_cancel₀ _ (pow_ne_zero 4 hne_w12)
  linear_combination 48 * zeta3 * w ^ 2 * ef (w ^ 2) ^ 2 * ef (zeta3 ^ 2 * w ^ 2) ^ 2 *
    ef (w ^ 12) ^ 4 * hprod' +
    48 * zeta3 * w ^ 2 * ef (w ^ 12) ^ 8 * ef (w ^ 2) * ef (zeta3 ^ 2 * w ^ 2) *
      th4 (zeta3 * w ^ 2) * th4 (w ^ 18) * hcd

private lemma eta_eq_exp_mul_ef (z : ℂ) :
    ModularForm.eta z = cexp (2 * Real.pi * I * z / 24) * ef (cexp (2 * Real.pi * I * z)) := by
  unfold ModularForm.eta ef
  congr 1
  congr 1; ext n; rw [eta_q_eq_pow]

end

end OMA.P_mo_256685_R1_H1

open Complex ModularForm OMA.S_mo_256685 OMA.P_mo_256685_R1_H1 in
theorem OMA.solution : OMA.R_mo_256685_R1.H1 := by
  intro τ hτ
  dsimp only
  set w : ℂ := cexp (2 * Real.pi * I * τ / 6) with hw_def
  have hw : ‖w‖ < 1 := by
    rw [hw_def, Complex.norm_exp]
    have hre : (2 * (Real.pi : ℂ) * I * τ / 6).re = -(Real.pi * τ.im / 3) := by
      have h1 : 2 * (Real.pi : ℂ) * I * τ / 6 = ((Real.pi / 3 : ℝ) : ℂ) * (I * τ) := by
        push_cast; ring
      rw [h1, Complex.re_ofReal_mul, Complex.I_mul]
      change Real.pi / 3 * (-τ.im) = -(Real.pi * τ.im / 3)
      ring
    rw [hre, Real.exp_lt_one_iff]
    have hpi : 0 < Real.pi := Real.pi_pos
    nlinarith
  have he1 : cexp (2 * Real.pi * I * ((τ + 2) / 6)) = zeta3 * w := by
    rw [hw_def, zeta3, ← Complex.exp_add]
    congr 1; ring
  have he2 : cexp (2 * Real.pi * I * ((τ - 3) / 6)) = -w := by
    rw [hw_def]
    have hpi : cexp (-(Real.pi * I)) = -1 := by
      rw [Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
    calc
      cexp (2 * Real.pi * I * ((τ - 3) / 6))
          = cexp (-(Real.pi * I) + 2 * Real.pi * I * τ / 6) := by congr 1; ring
      _ = cexp (-(Real.pi * I)) * cexp (2 * Real.pi * I * τ / 6) := Complex.exp_add _ _
      _ = -cexp (2 * Real.pi * I * τ / 6) := by rw [hpi]; ring
  have he3 : cexp (2 * Real.pi * I * (τ / 6)) = w := by
    rw [hw_def]; congr 1; ring
  have he4 : cexp (2 * Real.pi * I * ((τ - 1) / 6)) = -zeta3 * w := by
    rw [hw_def, zeta3]
    have hpi : cexp (-(Real.pi * I)) = -1 := by
      rw [Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
    calc
      cexp (2 * Real.pi * I * ((τ - 1) / 6))
          = cexp (-(Real.pi * I) + (2 * Real.pi * I / 3 + 2 * Real.pi * I * τ / 6)) := by
        congr 1; ring
      _ = cexp (-(Real.pi * I)) * (cexp (2 * Real.pi * I / 3) * cexp (2 * Real.pi * I * τ / 6)) := by
        rw [Complex.exp_add, Complex.exp_add]
      _ = -(cexp (2 * Real.pi * I / 3)) * cexp (2 * Real.pi * I * τ / 6) := by rw [hpi]; ring
  have he5 : cexp (2 * Real.pi * I * τ) = w ^ 6 := by
    rw [hw_def, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have he6 : cexp (2 * Real.pi * I * (2 * τ)) = w ^ 12 := by
    rw [hw_def, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  set P : ℂ := cexp (2 * Real.pi * I * (2 * τ - 1) / 144) with hP_def
  have hC : ModularForm.eta ((τ + 2) / 6) * ModularForm.eta ((τ - 3) / 6) =
      P * (ef (zeta3 * w) * ef (-w)) := by
    rw [eta_eq_exp_mul_ef, eta_eq_exp_mul_ef, he1, he2, hP_def]
    have hp : cexp (2 * Real.pi * I * ((τ + 2) / 6) / 24) *
        cexp (2 * Real.pi * I * ((τ - 3) / 6) / 24) =
        cexp (2 * Real.pi * I * (2 * τ - 1) / 144) := by
      rw [← Complex.exp_add]; congr 1; ring
    linear_combination ef (zeta3 * w) * ef (-w) * hp
  have hD : ModularForm.eta (τ / 6) * ModularForm.eta ((τ - 1) / 6) =
      P * (ef w * ef (-zeta3 * w)) := by
    rw [eta_eq_exp_mul_ef, eta_eq_exp_mul_ef, he3, he4, hP_def]
    have hp : cexp (2 * Real.pi * I * (τ / 6) / 24) *
        cexp (2 * Real.pi * I * ((τ - 1) / 6) / 24) =
        cexp (2 * Real.pi * I * (2 * τ - 1) / 144) := by
      rw [← Complex.exp_add]; congr 1; ring
    linear_combination ef w * ef (-zeta3 * w) * hp
  have hA8 : ModularForm.eta τ ^ 8 = w ^ 2 * ef (w ^ 6) ^ 8 := by
    rw [eta_eq_exp_mul_ef, he5, mul_pow]
    congr 1
    rw [hw_def, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  have hB8 : ModularForm.eta (2 * τ) ^ 8 = w ^ 4 * ef (w ^ 12) ^ 8 := by
    rw [eta_eq_exp_mul_ef, he6, mul_pow]
    congr 1
    rw [hw_def, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  rw [hC, hD, hA8, hB8]
  have hmain := h1_disc_identity hw
  dsimp only at hmain
  linear_combination P ^ 4 * w ^ 2 * hmain
