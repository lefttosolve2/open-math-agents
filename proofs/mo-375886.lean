import OMAStatements.S_mo_375886
import Mathlib

-- Problem: Prove that the real part of this limit converges to 1/2
-- Credit: @hooplajoop

namespace OMA.S_mo_375886

open Complex Filter Topology Metric Set




/-!
## Block A: Analytic convergence from a simple dominant zero of `riemannZeta`

Let `c0 = 5/6 + 14*I` and `R0 = 14/10`. Given any `ρ : ℂ` with `‖ρ - (1/2 + 14.135*I)‖ ≤ 1/20`
such that `riemannZeta ρ = 0` and `q := dslope riemannZeta ρ` is nonzero on `closedBall c0 R0`,
we prove `Tendsto z atTop (nhds ρ)`.
-/

noncomputable def c0 : ℂ := 5 / 6 + 14 * I
noncomputable def R0 : ℝ := 14 / 10

/-- Exact finite-difference identity for `1 / (a + j * h)` over `j ∈ Finset.range (m + 1)`. -/
private lemma alt_binom_inv_sum (m : ℕ) (h : ℂ) :
    ∀ a : ℂ, (∀ j ∈ Finset.range (m + 1), a + (j : ℂ) * h ≠ 0) →
      ∑ j ∈ Finset.range (m + 1), (-1 : ℂ) ^ j * ((m.choose j : ℕ) : ℂ) / (a + (j : ℂ) * h) =
        ((m.factorial : ℕ) : ℂ) * h ^ m / ∏ j ∈ Finset.range (m + 1), (a + (j : ℂ) * h) := by
  induction m with
  | zero =>
    intro a _
    simp
  | succ m ih =>
    intro a ha
    have ha0 : ∀ j ∈ Finset.range (m + 1), a + (j : ℂ) * h ≠ 0 := by
      intro j hj
      exact ha j (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)))
    have ha1 : ∀ j ∈ Finset.range (m + 1), (a + h) + (j : ℂ) * h ≠ 0 := by
      intro j hj
      have hj' : j + 1 ∈ Finset.range (m + 2) :=
        Finset.mem_range.mpr (Nat.add_lt_add_right (Finset.mem_range.mp hj) 1)
      have hne := ha (j + 1) hj'
      convert hne using 1
      push_cast
      ring
    have hsplit :
        ∑ j ∈ Finset.range (m + 2),
          (-1 : ℂ) ^ j * (((m + 1).choose j : ℕ) : ℂ) / (a + (j : ℂ) * h) =
        (∑ j ∈ Finset.range (m + 1),
          (-1 : ℂ) ^ j * ((m.choose j : ℕ) : ℂ) / (a + (j : ℂ) * h)) -
        (∑ j ∈ Finset.range (m + 1),
          (-1 : ℂ) ^ j * ((m.choose j : ℕ) : ℂ) / ((a + h) + (j : ℂ) * h)) := by
      rw [Finset.sum_range_succ']
      have h0 : (-1 : ℂ) ^ 0 * (((m + 1).choose 0 : ℕ) : ℂ) / (a + ((0 : ℕ) : ℂ) * h) =
          (-1 : ℂ) ^ 0 * ((m.choose 0 : ℕ) : ℂ) / (a + ((0 : ℕ) : ℂ) * h) := by simp
      rw [h0]
      have h1 :
          ∑ k ∈ Finset.range (m + 1),
            (-1 : ℂ) ^ (k + 1) * (((m + 1).choose (k + 1) : ℕ) : ℂ) /
              (a + ((k + 1 : ℕ) : ℂ) * h) =
          (∑ k ∈ Finset.range (m + 1),
            (-1 : ℂ) ^ (k + 1) * ((m.choose (k + 1) : ℕ) : ℂ) /
              (a + ((k + 1 : ℕ) : ℂ) * h)) -
          (∑ k ∈ Finset.range (m + 1),
            (-1 : ℂ) ^ k * ((m.choose k : ℕ) : ℂ) / ((a + h) + (k : ℂ) * h)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Nat.choose_succ_succ, Nat.cast_add]
        have hden : a + ((k + 1 : ℕ) : ℂ) * h = (a + h) + (k : ℂ) * h := by push_cast; ring
        rw [hden, pow_succ]
        ring
      rw [h1]
      have h2 :
          ∑ j ∈ Finset.range (m + 1),
            (-1 : ℂ) ^ j * ((m.choose j : ℕ) : ℂ) / (a + (j : ℂ) * h) =
          (∑ k ∈ Finset.range (m + 1),
            (-1 : ℂ) ^ (k + 1) * ((m.choose (k + 1) : ℕ) : ℂ) /
              (a + ((k + 1 : ℕ) : ℂ) * h)) +
          (-1 : ℂ) ^ 0 * ((m.choose 0 : ℕ) : ℂ) / (a + ((0 : ℕ) : ℂ) * h) := by
        have hlast : (-1 : ℂ) ^ (m + 1) * ((m.choose (m + 1) : ℕ) : ℂ) /
            (a + ((m + 1 : ℕ) : ℂ) * h) = 0 := by simp
        have hrange := Finset.sum_range_succ'
          (fun j => (-1 : ℂ) ^ j * ((m.choose j : ℕ) : ℂ) / (a + (j : ℂ) * h)) (m + 1)
        rw [Finset.sum_range_succ, hlast, add_zero] at hrange
        exact hrange
      rw [h2]
      ring
    rw [hsplit, ih a ha0, ih (a + h) ha1]
    have hp0 : ∏ j ∈ Finset.range (m + 1), (a + (j : ℂ) * h) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr ha0
    have hp1 : ∏ j ∈ Finset.range (m + 1), ((a + h) + (j : ℂ) * h) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr ha1
    have hprod_left :
        ∏ j ∈ Finset.range (m + 2), (a + (j : ℂ) * h) =
        (∏ j ∈ Finset.range (m + 1), (a + (j : ℂ) * h)) * (a + ((m + 1 : ℕ) : ℂ) * h) :=
      Finset.prod_range_succ _ (m + 1)
    have hprod_right :
        ∏ j ∈ Finset.range (m + 2), (a + (j : ℂ) * h) =
        a * (∏ j ∈ Finset.range (m + 1), ((a + h) + (j : ℂ) * h)) := by
      rw [Finset.prod_range_succ']
      simp only [Nat.cast_zero, zero_mul, add_zero]
      rw [mul_comm]
      congr 1
      refine Finset.prod_congr rfl fun j _ => ?_
      push_cast
      ring
    have hp2 : ∏ j ∈ Finset.range (m + 2), (a + (j : ℂ) * h) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr ha
    have hmul :
        (((m.factorial : ℕ) : ℂ) * h ^ m / ∏ j ∈ Finset.range (m + 1), (a + (j : ℂ) * h) -
         ((m.factorial : ℕ) : ℂ) * h ^ m / ∏ j ∈ Finset.range (m + 1), ((a + h) + (j : ℂ) * h)) *
        (∏ j ∈ Finset.range (m + 2), (a + (j : ℂ) * h)) =
        (((m + 1).factorial : ℕ) : ℂ) * h ^ (m + 1) := by
      rw [sub_mul]
      have ht1 :
          (((m.factorial : ℕ) : ℂ) * h ^ m / ∏ j ∈ Finset.range (m + 1), (a + (j : ℂ) * h)) *
            ∏ j ∈ Finset.range (m + 2), (a + (j : ℂ) * h) =
          ((m.factorial : ℕ) : ℂ) * h ^ m * (a + ((m + 1 : ℕ) : ℂ) * h) := by
        rw [hprod_left, ← mul_assoc, div_mul_cancel₀ _ hp0]
      have ht2 :
          (((m.factorial : ℕ) : ℂ) * h ^ m / ∏ j ∈ Finset.range (m + 1), ((a + h) + (j : ℂ) * h)) *
            ∏ j ∈ Finset.range (m + 2), (a + (j : ℂ) * h) =
          ((m.factorial : ℕ) : ℂ) * h ^ m * a := by
        rw [hprod_right, mul_comm a, ← mul_assoc, div_mul_cancel₀ _ hp1]
      rw [ht1, ht2, Nat.factorial_succ, Nat.cast_mul, pow_succ]
      push_cast
      ring
    exact (eq_div_iff hp2).mpr hmul

/-- Reindexed `Icc 1 n` version of `alt_binom_inv_sum`. -/
private lemma alt_binom_inv_Icc (n : ℕ) (hn : 1 ≤ n) (t w : ℂ)
    (hden : ∀ k ∈ Finset.Icc 1 n, (k : ℂ) / n + t - w ≠ 0) :
    ∑ k ∈ Finset.Icc 1 n,
      (-1 : ℂ) ^ (k - 1) * (((n - 1).choose (k - 1) : ℕ) : ℂ) / ((k : ℂ) / n + t - w) =
    (((n - 1).factorial : ℕ) : ℂ) * (1 / (n : ℂ)) ^ (n - 1) /
      ∏ k ∈ Finset.Icc 1 n, ((k : ℂ) / n + t - w) := by
  have hm : n - 1 + 1 = n := Nat.sub_add_cancel hn
  have hsum :
      ∑ k ∈ Finset.Icc 1 n,
        (-1 : ℂ) ^ (k - 1) * (((n - 1).choose (k - 1) : ℕ) : ℂ) / ((k : ℂ) / n + t - w) =
      ∑ j ∈ Finset.range (n - 1 + 1),
        (-1 : ℂ) ^ j * (((n - 1).choose j : ℕ) : ℂ) / ((1 / (n : ℂ) + t - w) + (j : ℂ) * (1 / (n : ℂ))) := by
    refine Finset.sum_nbij' (fun k => k - 1) (fun j => j + 1) ?_ ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega
    · intro j hj; simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢; omega
    · intro k hk; simp only [Finset.mem_Icc] at hk; omega
    · intro j _; omega
    · intro k hk
      rw [Finset.mem_Icc] at hk
      have hk1 : ((k - 1 : ℕ) : ℂ) = (k : ℂ) - 1 := by
        rw [Nat.cast_sub hk.1, Nat.cast_one]
      congr 1
      rw [hk1]
      ring
  have hprod :
      ∏ k ∈ Finset.Icc 1 n, ((k : ℂ) / n + t - w) =
      ∏ j ∈ Finset.range (n - 1 + 1), ((1 / (n : ℂ) + t - w) + (j : ℂ) * (1 / (n : ℂ))) := by
    refine Finset.prod_nbij' (fun k => k - 1) (fun j => j + 1) ?_ ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega
    · intro j hj; simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢; omega
    · intro k hk; simp only [Finset.mem_Icc] at hk; omega
    · intro j _; omega
    · intro k hk
      rw [Finset.mem_Icc] at hk
      have hk1 : ((k - 1 : ℕ) : ℂ) = (k : ℂ) - 1 := by
        rw [Nat.cast_sub hk.1, Nat.cast_one]
      rw [hk1]
      ring
  rw [hsum, hprod]
  apply alt_binom_inv_sum
  intro j hj
  rw [Finset.mem_range] at hj
  have hmem : j + 1 ∈ Finset.Icc 1 n := by rw [Finset.mem_Icc]; omega
  have hne := hden (j + 1) hmem
  convert hne using 1
  push_cast
  ring

private lemma circleIntegrable_finset_sum {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (c : ℂ) (R : ℝ) (f : ι → ℂ → ℂ) (hf : ∀ i ∈ s, CircleIntegrable (f i) c R) :
    CircleIntegrable (fun w => ∑ i ∈ s, f i w) c R := by
  induction s using Finset.induction with
  | empty => simp [circleIntegrable_const]
  | insert a s ha ih =>
    have hfa : CircleIntegrable (f a) c R := hf a (Finset.mem_insert_self a s)
    have hfs : CircleIntegrable (fun w => ∑ i ∈ s, f i w) c R :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    simp_rw [Finset.sum_insert ha]
    exact hfa.add hfs

private lemma circleIntegral_finset_sum {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (c : ℂ) (R : ℝ) (f : ι → ℂ → ℂ) (hf : ∀ i ∈ s, CircleIntegrable (f i) c R) :
    ∮ w in C(c, R), (∑ i ∈ s, f i w) = ∑ i ∈ s, ∮ w in C(c, R), f i w := by
  induction s using Finset.induction with
  | empty => simp [circleIntegral]
  | insert a s ha ih =>
    have hfa : CircleIntegrable (f a) c R := hf a (Finset.mem_insert_self a s)
    have hfs : CircleIntegrable (fun w => ∑ i ∈ s, f i w) c R :=
      circleIntegrable_finset_sum s c R f (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    simp_rw [Finset.sum_insert ha]
    rw [circleIntegral.integral_add hfa hfs, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

/-- Cauchy integral representation of the alternating binomial sum of a holomorphic function `g`. -/
private lemma alt_binom_holo_eq_circleIntegral (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g (closedBall c0 R0))
    (n : ℕ) (hn : 1 ≤ n) (t : ℂ)
    (hmem : ∀ k ∈ Finset.Icc 1 n, (k : ℂ) / n + t ∈ ball c0 R0) :
    ∑ k ∈ Finset.Icc 1 n,
      (-1 : ℂ) ^ (k - 1) * (((n - 1).choose (k - 1) : ℕ) : ℂ) * g ((k : ℂ) / n + t) =
    -(2 * Real.pi * I)⁻¹ *
      ∮ w in C(c0, R0),
        g w * ((((n - 1).factorial : ℕ) : ℂ) * (1 / (n : ℂ)) ^ (n - 1) /
          ∏ k ∈ Finset.Icc 1 n, ((k : ℂ) / n + t - w)) := by
  have hR0 : 0 < R0 := by norm_num [R0]
  have hdiff_cl : DiffContOnCl ℂ g (ball c0 R0) :=
    ⟨hg.mono ball_subset_closedBall, by rw [closure_ball c0 hR0.ne']; exact hg.continuousOn⟩
  have hterm : ∀ k ∈ Finset.Icc 1 n,
      g ((k : ℂ) / n + t) =
      -(2 * Real.pi * I)⁻¹ * ∮ w in C(c0, R0), g w / ((k : ℂ) / n + t - w) := by
    intro k hk
    have hcauchy := hdiff_cl.two_pi_i_inv_smul_circleIntegral_sub_inv_smul (hmem k hk)
    rw [← hcauchy, smul_eq_mul,
        show -(2 * Real.pi * I)⁻¹ * ∮ w in C(c0, R0), g w / ((k : ℂ) / n + t - w) =
          (2 * Real.pi * I)⁻¹ * ((-1 : ℂ) * ∮ w in C(c0, R0), g w / ((k : ℂ) / n + t - w)) by ring,
        ← circleIntegral.integral_const_mul (-1 : ℂ) (fun w => g w / ((k : ℂ) / n + t - w)) c0 R0]
    congr 1
    refine circleIntegral.integral_congr hR0.le fun w _ => ?_
    simp only [smul_eq_mul]
    rw [show (k : ℂ) / n + t - w = -(w - ((k : ℂ) / n + t)) by ring, div_neg, neg_one_mul, neg_neg,
        div_eq_inv_mul]
    ring
  calc
    ∑ k ∈ Finset.Icc 1 n,
        (-1 : ℂ) ^ (k - 1) * (((n - 1).choose (k - 1) : ℕ) : ℂ) * g ((k : ℂ) / n + t)
      = ∑ k ∈ Finset.Icc 1 n,
          -(2 * Real.pi * I)⁻¹ *
            ∮ w in C(c0, R0),
              (-1 : ℂ) ^ (k - 1) * (((n - 1).choose (k - 1) : ℕ) : ℂ) *
                (g w / ((k : ℂ) / n + t - w)) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [hterm k hk, ← mul_assoc, mul_comm _ (-(2 * Real.pi * I)⁻¹), mul_assoc]
        congr 1
        exact (circleIntegral.integral_const_mul
          ((-1 : ℂ) ^ (k - 1) * (((n - 1).choose (k - 1) : ℕ) : ℂ))
          (fun w => g w / ((k : ℂ) / n + t - w)) c0 R0).symm
    _ = -(2 * Real.pi * I)⁻¹ *
          ∑ k ∈ Finset.Icc 1 n,
            ∮ w in C(c0, R0),
              (-1 : ℂ) ^ (k - 1) * (((n - 1).choose (k - 1) : ℕ) : ℂ) *
                (g w / ((k : ℂ) / n + t - w)) := by
        rw [Finset.mul_sum]
    _ = -(2 * Real.pi * I)⁻¹ *
          ∮ w in C(c0, R0),
            ∑ k ∈ Finset.Icc 1 n,
              (-1 : ℂ) ^ (k - 1) * (((n - 1).choose (k - 1) : ℕ) : ℂ) *
                (g w / ((k : ℂ) / n + t - w)) := by
        congr 1
        symm
        apply circleIntegral_finset_sum
        intro k hk
        refine ContinuousOn.circleIntegrable hR0.le ?_
        refine ContinuousOn.mul continuousOn_const ?_
        refine ContinuousOn.div (hg.continuousOn.mono sphere_subset_closedBall)
          (continuousOn_const.sub continuousOn_id) ?_
        intro w hw
        have hlt : ‖(k : ℂ) / n + t - c0‖ < R0 := by simpa [mem_ball, dist_eq_norm] using hmem k hk
        have heq : ‖w - c0‖ = R0 := by simpa [mem_sphere, dist_eq_norm] using hw
        intro hzero
        have hweq : w = (k : ℂ) / n + t := (sub_eq_zero.mp hzero).symm
        rw [hweq] at heq
        linarith
    _ = -(2 * Real.pi * I)⁻¹ *
          ∮ w in C(c0, R0),
            g w * ((((n - 1).factorial : ℕ) : ℂ) * (1 / (n : ℂ)) ^ (n - 1) /
              ∏ k ∈ Finset.Icc 1 n, ((k : ℂ) / n + t - w)) := by
        congr 1
        refine circleIntegral.integral_congr hR0.le fun w hw => ?_
        have hden : ∀ k ∈ Finset.Icc 1 n, (k : ℂ) / n + t - w ≠ 0 := by
          intro k hk hzero
          have hlt : ‖(k : ℂ) / n + t - c0‖ < R0 := by simpa [mem_ball, dist_eq_norm] using hmem k hk
          have heq : ‖w - c0‖ = R0 := by simpa [mem_sphere, dist_eq_norm] using hw
          rw [(sub_eq_zero.mp hzero).symm] at heq
          linarith
        have hid := alt_binom_inv_Icc n hn t w hden
        rw [← hid, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring

/-- Distance bounds for grid points `k/n + t` when `t = s0` or `t = s0 + 1/n` and `n ≥ 200`. -/
private lemma grid_point_bounds {ρ : ℂ} (hρ : ‖ρ - (1 / 2 + 14135 / 1000 * I)‖ ≤ 1 / 50)
    {n : ℕ} (hn : 200 ≤ n) {t : ℂ} (ht : t = s0 ∨ t = s0 + 1 / (n : ℂ))
    {k : ℕ} (hk : k ∈ Finset.Icc 1 n) :
    ‖(k : ℂ) / n + t - c0‖ ≤ 505 / 1000 ∧ ‖(k : ℂ) / n + t - ρ‖ ≤ 875 / 1000 := by
  rw [Finset.mem_Icc] at hk
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge : (200 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hk_le : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk.2
  have hkn_ge : (0 : ℝ) ≤ (k : ℝ) / (n : ℝ) := by positivity
  have hkn_le : (k : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr hk_le
  have hinv_le : (n : ℝ)⁻¹ ≤ 1 / 200 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hn_ge
  have hre_range : 1 / 3 ≤ ((k : ℂ) / n + t).re ∧ ((k : ℂ) / n + t).re ≤ 4 / 3 + 1 / 200 := by
    have hdiv1 : ((k : ℂ) / (n : ℂ)).re = (k : ℝ) / (n : ℝ) := by
      rw [← ofReal_natCast, ← ofReal_natCast, ← ofReal_div, ofReal_re]
    have hdiv2 : ((1 : ℂ) / (n : ℂ)).re = (n : ℝ)⁻¹ := by
      rw [← ofReal_one, ← ofReal_natCast, ← ofReal_div, ofReal_re, one_div]
    rcases ht with rfl | rfl
    · have hs0_re : s0.re = 1 / 3 := by simp [s0]
      rw [add_re, hdiv1, hs0_re]
      constructor <;> linarith
    · have hs0_re : s0.re = 1 / 3 := by simp [s0]
      rw [add_re, add_re, hdiv1, hdiv2, hs0_re]
      have hinv_ge : (0 : ℝ) ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr hn_pos.le
      constructor <;> linarith
  have him_eq : ((k : ℂ) / n + t).im = 14 := by
    have hdiv1 : ((k : ℂ) / (n : ℂ)).im = 0 := by
      rw [← ofReal_natCast, ← ofReal_natCast, ← ofReal_div, ofReal_im]
    have hdiv2 : ((1 : ℂ) / (n : ℂ)).im = 0 := by
      rw [← ofReal_one, ← ofReal_natCast, ← ofReal_div, ofReal_im]
    rcases ht with rfl | rfl
    · simp [s0, hdiv1]
    · simp [s0, hdiv1]
  constructor
  · have hsub_re : ((k : ℂ) / n + t - c0).re = ((k : ℂ) / n + t).re - 5 / 6 := by
      simp [c0]
    have hsub_im : ((k : ℂ) / n + t - c0).im = 0 := by
      simp [c0, him_eq]
    have hnorm : ‖(k : ℂ) / n + t - c0‖ = |((k : ℂ) / n + t).re - 5 / 6| := by
      rw [Complex.norm_def, Complex.normSq_apply, hsub_re, hsub_im]
      simp [Real.sqrt_mul_self_eq_abs]
    rw [hnorm, abs_le]
    constructor <;> linarith
  · let ρa : ℂ := 1 / 2 + 14135 / 1000 * I
    have htri : ‖(k : ℂ) / n + t - ρ‖ ≤ ‖(k : ℂ) / n + t - ρa‖ + ‖ρa - ρ‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ ρa _
    have hρ' : ‖ρa - ρ‖ ≤ 1 / 50 := by rwa [norm_sub_rev]
    have hsq : ‖(k : ℂ) / n + t - ρa‖ ≤ 855 / 1000 := by
      rw [Complex.norm_def]
      refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
      rw [Complex.normSq_apply]
      have hre : ((k : ℂ) / n + t - ρa).re = ((k : ℂ) / n + t).re - 1 / 2 := by simp [ρa]
      have him : ((k : ℂ) / n + t - ρa).im = -135 / 1000 := by
        simp [ρa, him_eq]; norm_num
      rw [hre, him]
      have hre_abs : |((k : ℂ) / n + t).re - 1 / 2| ≤ 4 / 3 + 1 / 200 - 1 / 2 := by
        rw [abs_le]; constructor <;> linarith
      have hre_sq : (((k : ℂ) / n + t).re - 1 / 2) ^ 2 ≤ (4 / 3 + 1 / 200 - 1 / 2) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hre_abs 2
      nlinarith
    linarith

/-- Block A main theorem: a simple isolated zero `ρ` of `riemannZeta` near `1/2 + 14.135*I`
is the limit of `z n`. -/
theorem tendsto_z_of_simple_dominant_zero (ρ : ℂ)
    (hρ_near : ‖ρ - (1 / 2 + 14135 / 1000 * I)‖ ≤ 1 / 50)
    (hζρ : riemannZeta ρ = 0)
    (hq_ne : ∀ w ∈ closedBall c0 R0, dslope riemannZeta ρ w ≠ 0) :
    Tendsto z atTop (nhds ρ) := by
  have hR0 : 0 < R0 := by norm_num [R0]
  have hρ_in_ball : ρ ∈ ball c0 R0 := by
    rw [mem_ball, dist_eq_norm]
    have htri : ‖ρ - c0‖ ≤ ‖ρ - (1 / 2 + 14135 / 1000 * I)‖ + ‖(1 / 2 + 14135 / 1000 * I) - c0‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ (1 / 2 + 14135 / 1000 * I) _
    have hc_dist : ‖(1 / 2 + 14135 / 1000 * I) - c0‖ ≤ 1 / 2 := by
      rw [Complex.norm_def]
      refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
      rw [Complex.normSq_apply]
      simp [c0]
      norm_num
    linarith [show R0 = 14 / 10 by rfl]
  have h1_not_mem : (1 : ℂ) ∉ closedBall c0 R0 := by
    intro hmem
    rw [mem_closedBall, dist_eq_norm] at hmem
    have him : |(1 - c0).im| ≤ ‖(1 : ℂ) - c0‖ := Complex.abs_im_le_norm _
    have him14 : (1 - c0).im = -14 := by simp [c0]
    rw [him14] at him
    norm_num [R0] at him hmem
    linarith
  have hζ_diff : DifferentiableOn ℂ riemannZeta (closedBall c0 R0) := by
    intro w hw
    exact (differentiableAt_riemannZeta (fun h => h1_not_mem (h ▸ hw))).differentiableWithinAt
  have hball_nhds : closedBall c0 R0 ∈ 𝓝 ρ :=
    Filter.mem_of_superset (isOpen_ball.mem_nhds hρ_in_ball) ball_subset_closedBall
  let q : ℂ → ℂ := dslope riemannZeta ρ
  have hq_diff : DifferentiableOn ℂ q (closedBall c0 R0) :=
    (differentiableOn_dslope hball_nhds).mpr hζ_diff
  have hc1_ne : q ρ ≠ 0 := hq_ne ρ (ball_subset_closedBall hρ_in_ball)
  -- Holomorphic remainder g(w) = - dslope q ρ w / (q ρ * q w)
  let g : ℂ → ℂ := fun w => -dslope q ρ w / (q ρ * q w)
  have hg_diff : DifferentiableOn ℂ g (closedBall c0 R0) := by
    have hdq : DifferentiableOn ℂ (dslope q ρ) (closedBall c0 R0) :=
      (differentiableOn_dslope hball_nhds).mpr hq_diff
    refine (hdq.neg).div (differentiableOn_const _ |>.mul hq_diff) ?_
    intro w hw
    exact mul_ne_zero hc1_ne (hq_ne w hw)
  have hdecomp : ∀ w ∈ closedBall c0 R0, w ≠ ρ →
      (riemannZeta w)⁻¹ = (q ρ * (w - ρ))⁻¹ + g w := by
    intro w hw hwρ
    have hζw : riemannZeta w = (w - ρ) * q w := by
      have := sub_smul_dslope riemannZeta ρ w
      simpa [q, hζρ, smul_eq_mul] using this.symm
    have hqw_ne : q w ≠ 0 := hq_ne w hw
    have hwρ_ne : w - ρ ≠ 0 := sub_ne_zero.mpr hwρ
    have hdq : dslope q ρ w = (q w - q ρ) / (w - ρ) := by
      rw [dslope_of_ne _ hwρ, slope_def_field]
    rw [hζw]
    simp only [g, hdq]
    field_simp [hc1_ne, hqw_ne, hwρ_ne]
    ring
  -- Bound |g| on sphere c0 R0 by compactness
  have hMg_exists : ∃ Mg : ℝ, 0 ≤ Mg ∧ ∀ w ∈ sphere c0 R0, ‖g w‖ ≤ Mg := by
    have hcomp : IsCompact (sphere c0 R0) := isCompact_sphere c0 R0
    have hcont : ContinuousOn (fun w => ‖g w‖) (sphere c0 R0) :=
      (hg_diff.continuousOn.mono sphere_subset_closedBall).norm
    obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hcont
    refine ⟨max M 0, le_max_right _ _, fun w hw => ?_⟩
    have := hM w hw
    rw [Real.norm_of_nonneg (norm_nonneg _)] at this
    exact le_trans this (le_max_left _ _)
  obtain ⟨Mg, hMg_nonneg, hMg⟩ := hMg_exists
  -- Pole sum P n t
  let P : ℕ → ℂ → ℂ := fun n t =>
    (((n - 1).factorial : ℕ) : ℂ) * (1 / (n : ℂ)) ^ (n - 1) /
      ∏ k ∈ Finset.Icc 1 n, ((k : ℂ) / n + t - ρ)
  -- For n ≥ 200 and t ∈ {s0, s0 + 1/n}, altSum n t = (q ρ)⁻¹ * P n t * (1 + err)
  have halt_rel : ∀ (n : ℕ), 200 ≤ n → ∀ (t : ℂ), (t = s0 ∨ t = s0 + 1 / (n : ℂ)) →
      P n t ≠ 0 ∧ ‖altSum n t / P n t - (q ρ)⁻¹‖ ≤ R0 * Mg * ((875 : ℝ) / 895) ^ n := by
    intro n hn t ht
    have hn1 : 1 ≤ n := by omega
    have hmem_ball : ∀ k ∈ Finset.Icc 1 n, (k : ℂ) / n + t ∈ ball c0 R0 := by
      intro k hk
      rw [mem_ball, dist_eq_norm]
      have h1 := (grid_point_bounds hρ_near hn ht hk).1
      norm_num [R0] at h1 ⊢
      linarith
    have hne_ρ : ∀ k ∈ Finset.Icc 1 n, (k : ℂ) / n + t ≠ ρ := by
      intro k hk heq
      have him_grid : ((k : ℂ) / n + t).im = 14 := by
        have hdiv1 : ((k : ℂ) / (n : ℂ)).im = 0 := by
          rw [← ofReal_natCast, ← ofReal_natCast, ← ofReal_div, ofReal_im]
        have hdiv2 : ((1 : ℂ) / (n : ℂ)).im = 0 := by
          rw [← ofReal_one, ← ofReal_natCast, ← ofReal_div, ofReal_im]
        rcases ht with rfl | rfl
        · simp [s0, hdiv1]
        · simp [s0, hdiv1]
      have him_ρ : |ρ.im - 14135 / 1000| ≤ 1 / 50 := by
        have h1 := Complex.abs_im_le_norm (ρ - (1 / 2 + 14135 / 1000 * I))
        have h2 : (ρ - (1 / 2 + 14135 / 1000 * I)).im = ρ.im - 14135 / 1000 := by simp
        rw [h2] at h1
        exact le_trans h1 hρ_near
      have : ρ.im = 14 := by rw [← heq, him_grid]
      rw [this] at him_ρ
      rw [abs_le] at him_ρ
      linarith
    have hden_ρ : ∀ k ∈ Finset.Icc 1 n, (k : ℂ) / n + t - ρ ≠ 0 :=
      fun k hk => sub_ne_zero.mpr (hne_ρ k hk)
    have hP_ne : P n t ≠ 0 := by
      refine div_ne_zero ?_ (Finset.prod_ne_zero_iff.mpr hden_ρ)
      refine mul_ne_zero ?_ ?_
      · exact_mod_cast Nat.factorial_ne_zero (n - 1)
      · exact pow_ne_zero _ (one_div_ne_zero (by exact_mod_cast (by omega : n ≠ 0)))
    have halt_split :
        altSum n t = (q ρ)⁻¹ * P n t +
          ∑ k ∈ Finset.Icc 1 n,
            (-1 : ℂ) ^ (k - 1) * (((n - 1).choose (k - 1) : ℕ) : ℂ) * g ((k : ℂ) / n + t) := by
      have h1 : altSum n t =
          ∑ k ∈ Finset.Icc 1 n,
            ((-1 : ℂ) ^ (k - 1) * (((n - 1).choose (k - 1) : ℕ) : ℂ) *
              (q ρ * ((k : ℂ) / n + t - ρ))⁻¹ +
             (-1 : ℂ) ^ (k - 1) * (((n - 1).choose (k - 1) : ℕ) : ℂ) * g ((k : ℂ) / n + t)) := by
        unfold altSum
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [div_eq_mul_inv, hdecomp _ (ball_subset_closedBall (hmem_ball k hk)) (hne_ρ k hk), mul_add]
      rw [h1, Finset.sum_add_distrib]
      congr 1
      have h2 := alt_binom_inv_Icc n hn1 t ρ hden_ρ
      rw [show P n t = (((n - 1).factorial : ℕ) : ℂ) * (1 / (n : ℂ)) ^ (n - 1) /
          ∏ k ∈ Finset.Icc 1 n, ((k : ℂ) / n + t - ρ) from rfl, ← h2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_inv, div_eq_mul_inv]
      ring
    refine ⟨hP_ne, ?_⟩
    rw [halt_split, add_div, mul_div_cancel_right₀ _ hP_ne, add_sub_cancel_left]
    rw [alt_binom_holo_eq_circleIntegral g hg_diff n hn1 t hmem_ball]
    have hdiv_int :
        -(2 * Real.pi * I)⁻¹ *
          (∮ w in C(c0, R0),
            g w * ((((n - 1).factorial : ℕ) : ℂ) * (1 / (n : ℂ)) ^ (n - 1) /
              ∏ k ∈ Finset.Icc 1 n, ((k : ℂ) / n + t - w))) / P n t =
        -(2 * Real.pi * I)⁻¹ *
          ∮ w in C(c0, R0),
            g w * ∏ k ∈ Finset.Icc 1 n, (((k : ℂ) / n + t - ρ) / ((k : ℂ) / n + t - w)) := by
      rw [mul_div_assoc, div_eq_mul_inv, mul_comm _ (P n t)⁻¹]
      congr 1
      rw [← circleIntegral.integral_const_mul]
      refine circleIntegral.integral_congr hR0.le fun w hw => ?_
      have hfac1 : (((n - 1).factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n - 1)
      have hfac2 : (1 / (n : ℂ)) ^ (n - 1) ≠ 0 :=
        pow_ne_zero _ (one_div_ne_zero (by exact_mod_cast (by omega : n ≠ 0)))
      have hprod_w_ne : ∏ k ∈ Finset.Icc 1 n, ((k : ℂ) / n + t - w) ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr fun k hk hzero => ?_
        have hlt : ‖(k : ℂ) / n + t - c0‖ < R0 := by simpa [mem_ball, dist_eq_norm] using hmem_ball k hk
        have heq : ‖w - c0‖ = R0 := by simpa [mem_sphere, dist_eq_norm] using hw
        rw [(sub_eq_zero.mp hzero).symm] at heq
        linarith
      have hprod_ρ_ne : ∏ k ∈ Finset.Icc 1 n, ((k : ℂ) / n + t - ρ) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr hden_ρ
      simp only [P, Finset.prod_div_distrib]
      field_simp [hfac1, hfac2, hprod_w_ne, hprod_ρ_ne]
    rw [hdiv_int, norm_mul, norm_neg, norm_inv]
    have h2pi : ‖(2 * Real.pi * I : ℂ)‖ = 2 * Real.pi := by
      rw [norm_mul, norm_mul, norm_I, mul_one,
          Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
      norm_num
    rw [h2pi]
    have hint_le :
        ‖∮ w in C(c0, R0),
          g w * ∏ k ∈ Finset.Icc 1 n, (((k : ℂ) / n + t - ρ) / ((k : ℂ) / n + t - w))‖ ≤
        2 * Real.pi * R0 * (Mg * ((875 : ℝ) / 895) ^ n) := by
      refine circleIntegral.norm_integral_le_of_norm_le_const hR0.le fun w hw => ?_
      rw [norm_mul, norm_prod]
      have hg_w : ‖g w‖ ≤ Mg := hMg w hw
      have hprod_le :
          ∏ k ∈ Finset.Icc 1 n, ‖((k : ℂ) / n + t - ρ) / ((k : ℂ) / n + t - w)‖ ≤
          ((875 : ℝ) / 895) ^ n := by
        have hcard : (Finset.Icc 1 n).card = n := by simp
        calc
          ∏ k ∈ Finset.Icc 1 n, ‖((k : ℂ) / n + t - ρ) / ((k : ℂ) / n + t - w)‖
            ≤ ∏ _k ∈ Finset.Icc 1 n, ((875 : ℝ) / 895) := by
              refine Finset.prod_le_prod (fun k _ => norm_nonneg _) fun k hk => ?_
              rw [norm_div]
              have ⟨hc_le, hρ_le⟩ := grid_point_bounds hρ_near hn ht hk
              have hw_dist : ‖w - c0‖ = R0 := by simpa [mem_sphere, dist_eq_norm] using hw
              have hden_ge : (895 : ℝ) / 1000 ≤ ‖(k : ℂ) / n + t - w‖ := by
                have htri : ‖w - c0‖ ≤ ‖w - ((k : ℂ) / n + t)‖ + ‖(k : ℂ) / n + t - c0‖ :=
                  norm_sub_le_norm_sub_add_norm_sub w ((k : ℂ) / n + t) c0
                rw [norm_sub_rev w ((k : ℂ) / n + t), hw_dist] at htri
                norm_num [R0] at htri hc_le ⊢
                linarith
              calc
                ‖(k : ℂ) / n + t - ρ‖ / ‖(k : ℂ) / n + t - w‖
                  ≤ (875 / 1000) / (895 / 1000) :=
                    div_le_div₀ (by norm_num) hρ_le (by norm_num) hden_ge
                _ = 875 / 895 := by norm_num
          _ = ((875 : ℝ) / 895) ^ n := by rw [Finset.prod_const, hcard]
      exact mul_le_mul hg_w hprod_le (Finset.prod_nonneg fun _ _ => norm_nonneg _) hMg_nonneg
    have h2pi_pos : 0 < 2 * Real.pi := by positivity
    calc
      (2 * Real.pi)⁻¹ *
          ‖∮ w in C(c0, R0),
            g w * ∏ k ∈ Finset.Icc 1 n, (((k : ℂ) / n + t - ρ) / ((k : ℂ) / n + t - w))‖
        ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * R0 * (Mg * ((875 : ℝ) / 895) ^ n)) :=
          mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr h2pi_pos.le)
      _ = R0 * Mg * ((875 : ℝ) / 895) ^ n := by field_simp [h2pi_pos.ne']
  -- Now deduce Tendsto for altSum n s0 / P n s0 and altSum n (s0 + 1/n) / P n (s0 + 1/n)
  have hpow_zero : Tendsto (fun n : ℕ => R0 * Mg * ((875 : ℝ) / 895) ^ n) atTop (nhds 0) := by
    have h1 : Tendsto (fun n : ℕ => ((875 : ℝ) / 895) ^ n) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa using h1.const_mul (R0 * Mg)
  have hratio_s0 : Tendsto (fun n => altSum n s0 / P n s0) atTop (nhds (q ρ)⁻¹) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero_norm' (a := fun n => R0 * Mg * ((875 : ℝ) / 895) ^ n) ?_ hpow_zero
    filter_upwards [eventually_ge_atTop 200] with n hn
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact (halt_rel n hn s0 (Or.inl rfl)).2
  have hratio_s1 :
      Tendsto (fun n => altSum n (s0 + 1 / (n : ℂ)) / P n (s0 + 1 / (n : ℂ))) atTop (nhds (q ρ)⁻¹) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero_norm' (a := fun n => R0 * Mg * ((875 : ℝ) / 895) ^ n) ?_ hpow_zero
    filter_upwards [eventually_ge_atTop 200] with n hn
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact (halt_rel n hn (s0 + 1 / (n : ℂ)) (Or.inr rfl)).2
  -- Telescoping ratio P n s0 / P n (s0 + 1/n) = (s0 + 1 + 1/n - ρ) / (s0 + 1/n - ρ)
  have hP_ratio_eq : ∀ᶠ n in atTop,
      P n s0 / P n (s0 + 1 / (n : ℂ)) = (s0 + 1 + 1 / (n : ℂ) - ρ) / (s0 + 1 / (n : ℂ) - ρ) := by
    filter_upwards [eventually_ge_atTop 200] with n hn
    have hfac_ne : (((n - 1).factorial : ℕ) : ℂ) * (1 / (n : ℂ)) ^ (n - 1) ≠ 0 :=
      mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero (n - 1))
        (pow_ne_zero _ (one_div_ne_zero (by exact_mod_cast (by omega : n ≠ 0))))
    have hP0_ne := (halt_rel n hn s0 (Or.inl rfl)).1
    have hP1_ne := (halt_rel n hn (s0 + 1 / (n : ℂ)) (Or.inr rfl)).1
    have hprod0_ne : ∏ k ∈ Finset.Icc 1 n, ((k : ℂ) / n + s0 - ρ) ≠ 0 := by
      intro h0; exact hP0_ne (by dsimp only [P]; rw [h0, div_zero])
    have hprod1_ne : ∏ k ∈ Finset.Icc 1 n, ((k : ℂ) / n + (s0 + 1 / (n : ℂ)) - ρ) ≠ 0 := by
      intro h0; exact hP1_ne (by dsimp only [P]; rw [h0, div_zero])
    -- Rewrite both products via Finset.Icc 2 n
    have hprod0 :
        ∏ k ∈ Finset.Icc 1 n, ((k : ℂ) / n + s0 - ρ) =
        (s0 + 1 / (n : ℂ) - ρ) * ∏ k ∈ Finset.Icc 2 n, ((k : ℂ) / n + s0 - ρ) := by
      have hset : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hset, Finset.prod_insert (by simp)]
      ring_nf
    have hprod1 :
        ∏ k ∈ Finset.Icc 1 n, ((k : ℂ) / n + (s0 + 1 / (n : ℂ)) - ρ) =
        (∏ k ∈ Finset.Icc 2 n, ((k : ℂ) / n + s0 - ρ)) * (s0 + 1 + 1 / (n : ℂ) - ρ) := by
      have hshift :
          ∏ k ∈ Finset.Icc 1 n, ((k : ℂ) / n + (s0 + 1 / (n : ℂ)) - ρ) =
          ∏ k ∈ Finset.Icc 2 (n + 1), ((k : ℂ) / n + s0 - ρ) := by
        refine Finset.prod_nbij' (fun k => k + 1) (fun j => j - 1) ?_ ?_ ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
        · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
        · intro k _; omega
        · intro j hj; simp only [Finset.mem_Icc] at hj; omega
        · intro k _; push_cast; ring
      have hset : Finset.Icc 2 (n + 1) = insert (n + 1) (Finset.Icc 2 n) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hshift, hset, Finset.prod_insert (by simp), mul_comm]
      congr 1
      have hn_ne : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      push_cast
      field_simp [hn_ne]
      ring
    have hmid_ne : ∏ k ∈ Finset.Icc 2 n, ((k : ℂ) / n + s0 - ρ) ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hprod0; exact hprod0_ne hprod0
    have hden_ne : s0 + 1 / (n : ℂ) - ρ ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hprod0; exact hprod0_ne hprod0
    simp only [P]
    rw [div_div_div_eq, mul_comm _ (∏ k ∈ Finset.Icc 1 n, ((k : ℂ) / n + (s0 + 1 / (n : ℂ)) - ρ)),
        mul_div_mul_right _ _ hfac_ne, hprod0, hprod1]
    field_simp [hmid_ne, hden_ne]
  have hinv_n : Tendsto (fun n : ℕ => 1 / (n : ℂ)) atTop (nhds 0) := by
    simpa [one_div] using tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)) |>.ofReal
  have hs0_ne_ρ : s0 - ρ ≠ 0 := by
    intro h
    have h2 : s0 = ρ := sub_eq_zero.mp h
    have him : ρ.im = 14 := by rw [← h2]; simp [s0]
    have h1 := Complex.abs_im_le_norm (ρ - (1 / 2 + 14135 / 1000 * I))
    rw [show (ρ - (1 / 2 + 14135 / 1000 * I)).im = ρ.im - 14135 / 1000 by simp, him] at h1
    rw [abs_le] at h1
    linarith [h1.1, hρ_near]
  have hP_ratio_lim :
      Tendsto (fun n : ℕ => P n s0 / P n (s0 + 1 / (n : ℂ))) atTop (nhds ((s0 + 1 - ρ) / (s0 - ρ))) := by
    refine Tendsto.congr' (EventuallyEq.symm hP_ratio_eq) ?_
    have hnum : Tendsto (fun n : ℕ => s0 + 1 + 1 / (n : ℂ) - ρ) atTop (nhds (s0 + 1 - ρ)) := by
      simpa using ((tendsto_const_nhds.add hinv_n).sub tendsto_const_nhds)
    have hden : Tendsto (fun n : ℕ => s0 + 1 / (n : ℂ) - ρ) atTop (nhds (s0 - ρ)) := by
      simpa using ((tendsto_const_nhds.add hinv_n).sub tendsto_const_nhds)
    exact hnum.div hden hs0_ne_ρ
  have halt_ratio_lim :
      Tendsto (fun n : ℕ => altSum n s0 / altSum n (s0 + 1 / (n : ℂ))) atTop
        (nhds ((s0 + 1 - ρ) / (s0 - ρ))) := by
    have heq :
        (fun n => (altSum n s0 / P n s0) / (altSum n (s0 + 1 / (n : ℂ)) / P n (s0 + 1 / (n : ℂ))) *
          (P n s0 / P n (s0 + 1 / (n : ℂ)))) =ᶠ[atTop]
        (fun n => altSum n s0 / altSum n (s0 + 1 / (n : ℂ))) := by
      filter_upwards [eventually_ge_atTop 200] with n hn
      have hP0 := (halt_rel n hn s0 (Or.inl rfl)).1
      have hP1 := (halt_rel n hn (s0 + 1 / (n : ℂ)) (Or.inr rfl)).1
      field_simp [hP0, hP1]
    refine Tendsto.congr' heq ?_
    have h1 := (hratio_s0.div hratio_s1 (inv_ne_zero hc1_ne)).mul hP_ratio_lim
    simpa [div_self (inv_ne_zero hc1_ne)] using h1
  have h1sub :
      Tendsto (fun n : ℕ => 1 - altSum n s0 / altSum n (s0 + 1 / (n : ℂ))) atTop
        (nhds (1 / (ρ - s0))) := by
    have hval : 1 - (s0 + 1 - ρ) / (s0 - ρ) = 1 / (ρ - s0) := by
      have hρs0 : ρ - s0 ≠ 0 := by intro h; exact hs0_ne_ρ (by linear_combination -h)
      field_simp [hs0_ne_ρ, hρs0]
      ring
    rw [← hval]
    exact tendsto_const_nhds.sub halt_ratio_lim
  have hρs0_ne : (1 : ℂ) / (ρ - s0) ≠ 0 :=
    one_div_ne_zero (fun h => hs0_ne_ρ (by linear_combination -h))
  have hz_lim :
      Tendsto z atTop (nhds ((1 / (ρ - s0))⁻¹ + 0 + s0)) := by
    unfold z
    exact ((h1sub.inv₀ hρs0_ne).add hinv_n).add tendsto_const_nhds
  simpa using hz_lim




/-!
## Block B: Functional equation symmetry and Euler-Maclaurin (k = 4, M = 10) for `riemannZeta`

All analytic continuations are proved on the convex open set
  `U_em := {s : ℂ | -3 < s.re ∧ 1 < s.im}`
which contains both `2 + 14*I` (in the half-plane `1 < Re s`) and `closedBall (5/6 + 14*I) 1.4`,
and avoids `s = 1` (and `starRingEnd ℂ s = 1`).
-/

private def U_em : Set ℂ := {s : ℂ | -3 < s.re ∧ 1 < s.im}

private lemma isOpen_U_em : IsOpen U_em :=
  (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_const continuous_im)

private lemma convex_U_em : Convex ℝ U_em := by
  intro x hx y hy a b ha hb hab
  refine ⟨?_, ?_⟩
  · simp only [Complex.real_smul, add_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    have hx' : -3 < x.re := hx.1
    have hy' : -3 < y.re := hy.1
    have h1 : a * (-3) + b * (-3) = -3 := by linarith
    have h2 : a * (-3) + b * (-3) < a * x.re + b * y.re := by
      rcases ha.eq_or_lt with rfl | ha'
      · have hb1 : b = 1 := by linarith
        subst hb1; linarith
      · have hxa : a * (-3) < a * x.re := mul_lt_mul_of_pos_left hx' ha'
        have hyb : b * (-3) ≤ b * y.re := mul_le_mul_of_nonneg_left hy'.le hb
        linarith
    linarith
  · simp only [Complex.real_smul, add_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
    have hx' : 1 < x.im := hx.2
    have hy' : 1 < y.im := hy.2
    have h1 : a * 1 + b * 1 = 1 := by linarith
    have h2 : a * 1 + b * 1 < a * x.im + b * y.im := by
      rcases ha.eq_or_lt with rfl | ha'
      · have hb1 : b = 1 := by linarith
        subst hb1; linarith
      · have hxa : a * 1 < a * x.im := mul_lt_mul_of_pos_left hx' ha'
        have hyb : b * 1 ≤ b * y.im := mul_le_mul_of_nonneg_left hy'.le hb
        linarith
    linarith

private lemma isPreconnected_U_em : IsPreconnected U_em := convex_U_em.isPreconnected

private lemma mem_U_em_base : (2 + 14 * I : ℂ) ∈ U_em := by
  constructor
  · simp; norm_num
  · simp

private lemma ne_one_of_mem_U_em {s : ℂ} (hs : s ∈ U_em) : s ≠ 1 := by
  intro h
  have : s.im = 0 := by rw [h]; simp
  linarith [hs.2]

private lemma conj_ne_one_of_mem_U_em {s : ℂ} (hs : s ∈ U_em) : starRingEnd ℂ s ≠ 1 := by
  intro h
  have : (starRingEnd ℂ s).im = 0 := by rw [h]; simp
  simp only [conj_im] at this
  linarith [hs.2]

/-- Conjugation symmetry of `riemannZeta` on `U_em`. -/
lemma riemannZeta_conj_of_mem_U_em {s : ℂ} (hs : s ∈ U_em) :
    riemannZeta (starRingEnd ℂ s) = starRingEnd ℂ (riemannZeta s) := by
  let g : ℂ → ℂ := fun w => starRingEnd ℂ (riemannZeta (starRingEnd ℂ w))
  have hg_diff : DifferentiableOn ℂ g U_em := by
    intro w hw
    have hd := (differentiableAt_riemannZeta (conj_ne_one_of_mem_U_em hw)).hasDerivAt
    have hdg : HasDerivAt g (starRingEnd ℂ (deriv riemannZeta (starRingEnd ℂ w))) w := by
      rw [hasDerivAt_iff_tendsto_slope_zero] at hd ⊢
      have hconj_cont : Continuous (starRingEnd ℂ) := Complex.continuous_conj
      have hcomp : Tendsto (fun t : ℂ => starRingEnd ℂ
          ((starRingEnd ℂ t)⁻¹ • (riemannZeta (starRingEnd ℂ w + starRingEnd ℂ t) -
            riemannZeta (starRingEnd ℂ w)))) (𝓝[≠] 0)
          (𝓝 (starRingEnd ℂ (deriv riemannZeta (starRingEnd ℂ w)))) := by
        refine (hconj_cont.continuousAt.tendsto).comp ?_
        refine hd.comp ?_
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · simpa using (hconj_cont.continuousAt (x := (0 : ℂ))).tendsto.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with t ht
          simp only [mem_compl_iff, mem_singleton_iff] at ht ⊢
          intro h0
          apply ht
          have := congrArg (starRingEnd ℂ) h0
          simpa using this
      refine hcomp.congr fun t => ?_
      simp only [g, smul_eq_mul, map_mul, map_inv₀, map_sub, map_add, RingHomCompTriple.comp_apply,
        RingHom.id_apply]
    exact hdg.differentiableAt.differentiableWithinAt
  have hg_an : AnalyticOnNhd ℂ g U_em := hg_diff.analyticOnNhd isOpen_U_em
  have hζ_diff : DifferentiableOn ℂ riemannZeta U_em :=
    fun w hw => (differentiableAt_riemannZeta (ne_one_of_mem_U_em hw)).differentiableWithinAt
  have hζ_an : AnalyticOnNhd ℂ riemannZeta U_em := hζ_diff.analyticOnNhd isOpen_U_em
  have hev : g =ᶠ[𝓝 (2 + 14 * I)] riemannZeta := by
    have hopen : IsOpen {w : ℂ | 1 < w.re} := isOpen_lt continuous_const continuous_re
    have hmem : (2 + 14 * I : ℂ) ∈ {w : ℂ | 1 < w.re} := by simp
    filter_upwards [hopen.mem_nhds hmem] with w hw
    have hw' : 1 < (starRingEnd ℂ w).re := by simpa using hw
    have h1 := zeta_eq_tsum_one_div_nat_cpow hw
    have h2 := zeta_eq_tsum_one_div_nat_cpow hw'
    simp only [g, h2, h1, Complex.conj_tsum]
    congr 1
    ext n
    by_cases hn : n = 0
    · subst hn
      have hw0 : w ≠ 0 := by intro h; rw [h] at hw; simp at hw; linarith
      have hw0' : starRingEnd ℂ w ≠ 0 := by intro h; rw [h] at hw'; simp at hw'; linarith
      simp [Complex.zero_cpow hw0, Complex.zero_cpow hw0']
    · have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
      have hcp : starRingEnd ℂ ((n : ℂ) ^ (starRingEnd ℂ w)) = (n : ℂ) ^ w := by
        rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hn),
            Complex.cpow_def_of_ne_zero (by exact_mod_cast hn),
            ← Complex.exp_conj, map_mul, starRingEnd_self_apply]
        congr 2
        have hlog : Complex.log (n : ℂ) = ((Real.log (n : ℝ) : ℝ) : ℂ) := by
          rw [← Complex.ofReal_natCast, Complex.ofReal_log hnpos.le]
        rw [hlog, Complex.conj_ofReal]
      simp only [map_div₀, map_one, hcp]
  have heq : g s = riemannZeta s :=
    hg_an.eqOn_of_preconnected_of_eventuallyEq hζ_an isPreconnected_U_em mem_U_em_base hev hs
  have hres := congrArg (starRingEnd ℂ) heq
  simpa only [g, starRingEnd_self_apply] using hres

/-- If `ρ ∈ U_em` has `0 < ρ.re < 1` and `riemannZeta ρ = 0`, then `riemannZeta (1 - conj ρ) = 0`. -/
lemma riemannZeta_zero_symm {ρ : ℂ} (hρU : ρ ∈ U_em) (hre0 : 0 < ρ.re) (hre1 : ρ.re < 1)
    (hζ : riemannZeta ρ = 0) :
    riemannZeta (1 - starRingEnd ℂ ρ) = 0 := by
  have hconj : riemannZeta (starRingEnd ℂ ρ) = 0 := by
    rw [riemannZeta_conj_of_mem_U_em hρU, hζ, map_zero]
  set w : ℂ := starRingEnd ℂ ρ
  have hw_re0 : 0 < w.re := by simpa [w] using hre0
  have hw_re1 : w.re < 1 := by simpa [w] using hre1
  have hw_ne0 : w ≠ 0 := by intro h; rw [h] at hw_re0; simp at hw_re0
  have h1w_ne0 : 1 - w ≠ 0 := by
    intro h
    have : w.re = 1 := by
      have := sub_eq_zero.mp h
      rw [← this]; simp
    linarith
  have hcomp_w : completedRiemannZeta w = 0 := by
    rw [riemannZeta_def_of_ne_zero hw_ne0] at hconj
    have hgam : Complex.Gammaℝ w ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hw_re0
    exact (div_eq_zero_iff.mp hconj).resolve_right hgam
  have hcomp_1w : completedRiemannZeta (1 - w) = 0 := by
    rw [completedRiemannZeta_one_sub, hcomp_w]
  rw [riemannZeta_def_of_ne_zero h1w_ne0, hcomp_1w, zero_div]

/-! ### Euler-Maclaurin `k = 4` for `riemannZeta` -/

private noncomputable def p1 (u : ℝ) : ℝ := u - 1 / 2
private noncomputable def p2 (u : ℝ) : ℝ := u ^ 2 / 2 - u / 2 + 1 / 12
private noncomputable def p3 (u : ℝ) : ℝ := u ^ 3 / 6 - u ^ 2 / 4 + u / 12
private noncomputable def p4 (u : ℝ) : ℝ := u ^ 4 / 24 - u ^ 3 / 12 + u ^ 2 / 24 - 1 / 720

private lemma abs_p4_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) : |p4 u| ≤ 1 / 720 := by
  unfold p4
  have hfact : u ^ 4 / 24 - u ^ 3 / 12 + u ^ 2 / 24 = (u * (1 - u)) ^ 2 / 24 := by ring
  rw [hfact, abs_le]
  have h1 : 0 ≤ u * (1 - u) := mul_nonneg hu0 (sub_nonneg.mpr hu1)
  have h2 : u * (1 - u) ≤ 1 / 4 := by nlinarith [sq_nonneg (u - 1 / 2)]
  have h3 : (u * (1 - u)) ^ 2 ≤ 1 / 16 := by nlinarith
  have h4 : 0 ≤ (u * (1 - u)) ^ 2 := sq_nonneg _
  constructor <;> linarith

private lemma hasDerivAt_const_cpow_fun {c : ℂ} (hc : c ≠ 0) {f : ℂ → ℂ} {f' z : ℂ}
    (hf : HasDerivAt f f' z) :
    HasDerivAt (fun w => c ^ f w) (Complex.log c * f' * c ^ f z) z := by
  have heq : (fun w => c ^ f w) = (fun w => Complex.exp (Complex.log c * f w)) := by
    ext w; exact Complex.cpow_def_of_ne_zero hc (f w)
  rw [heq]
  have h1 := (hf.const_mul (Complex.log c)).cexp
  refine h1.congr_deriv ?_
  rw [← Complex.cpow_def_of_ne_zero hc (f z)]
  ring

private lemma hasDerivAt_cpow_shift (n : ℕ) (hn : 1 ≤ n) (a : ℂ) (u : ℝ) (hu : 0 ≤ u) :
    HasDerivAt (fun x : ℝ => (((n : ℝ) + x : ℝ) : ℂ) ^ a)
      (a * (((n : ℝ) + u : ℝ) : ℂ) ^ (a - 1)) u := by
  have hpos : (0 : ℝ) < (n : ℝ) + u := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hne : (((n : ℝ) + u : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  have hlog : HasDerivAt (fun x : ℝ => ((Real.log ((n : ℝ) + x) : ℝ) : ℂ))
      ((((n : ℝ) + u : ℝ) : ℂ)⁻¹) u := by
    have h1 : HasDerivAt (fun x : ℝ => Real.log ((n : ℝ) + x)) (((n : ℝ) + u)⁻¹) u := by
      have hadd : HasDerivAt (fun x : ℝ => (n : ℝ) + x) 1 u := by
        simpa using (hasDerivAt_id u).const_add (n : ℝ)
      simpa [div_eq_inv_mul] using hadd.log hpos.ne'
    simpa [ofReal_inv] using h1.ofReal_comp
  have hexp : HasDerivAt (fun x : ℝ => Complex.exp (((Real.log ((n : ℝ) + x) : ℝ) : ℂ) * a))
      (Complex.exp (((Real.log ((n : ℝ) + u) : ℝ) : ℂ) * a) * ((((n : ℝ) + u : ℝ) : ℂ)⁻¹ * a)) u :=
    (hlog.mul_const a).cexp
  have hev : (fun x : ℝ => (((n : ℝ) + x : ℝ) : ℂ) ^ a) =ᶠ[𝓝 u]
      (fun x : ℝ => Complex.exp (((Real.log ((n : ℝ) + x) : ℝ) : ℂ) * a)) := by
    have hopen : IsOpen {x : ℝ | 0 < (n : ℝ) + x} :=
      isOpen_lt continuous_const (continuous_const.add continuous_id)
    filter_upwards [hopen.mem_nhds hpos] with x hx
    have hxne : (((n : ℝ) + x : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
    rw [Complex.cpow_def_of_ne_zero hxne, Complex.ofReal_log hx.le]
  refine (hexp.congr_of_eventuallyEq hev).congr_deriv ?_
  have hcp : Complex.exp (((Real.log ((n : ℝ) + u) : ℝ) : ℂ) * a) = (((n : ℝ) + u : ℝ) : ℂ) ^ a := by
    rw [Complex.cpow_def_of_ne_zero hne, Complex.ofReal_log hpos.le]
  rw [hcp, show a - 1 = a + (-1) by ring, Complex.cpow_add _ _ hne, Complex.cpow_neg_one]
  ring

/-- Single-interval Euler-Maclaurin identity of order 4 on `[0, 1]` for `g(u) = (n + u)^{-s}`. -/
private lemma em4_unit_interval (n : ℕ) (hn : 1 ≤ n) (s : ℂ) :
    (∫ u : ℝ in (0 : ℝ)..1, (((n : ℝ) + u : ℝ) : ℂ) ^ (-s)) -
      s * (s + 1) * (s + 2) * (s + 3) *
        (∫ u : ℝ in (0 : ℝ)..1, (p4 u : ℂ) * (((n : ℝ) + u : ℝ) : ℂ) ^ (-s - 4)) =
    ((1 : ℂ) / 2) * ((n : ℂ) ^ (-s) + ((n + 1 : ℕ) : ℂ) ^ (-s)) +
      (s / 12) * (((n + 1 : ℕ) : ℂ) ^ (-s - 1) - (n : ℂ) ^ (-s - 1)) -
      (s * (s + 1) * (s + 2) / 720) * (((n + 1 : ℕ) : ℂ) ^ (-s - 3) - (n : ℂ) ^ (-s - 3)) := by
  let g0 : ℝ → ℂ := fun u => (((n : ℝ) + u : ℝ) : ℂ) ^ (-s)
  let g1 : ℝ → ℂ := fun u => -s * (((n : ℝ) + u : ℝ) : ℂ) ^ (-s - 1)
  let g2 : ℝ → ℂ := fun u => s * (s + 1) * (((n : ℝ) + u : ℝ) : ℂ) ^ (-s - 2)
  let g3 : ℝ → ℂ := fun u => -s * (s + 1) * (s + 2) * (((n : ℝ) + u : ℝ) : ℂ) ^ (-s - 3)
  let g4 : ℝ → ℂ := fun u => s * (s + 1) * (s + 2) * (s + 3) * (((n : ℝ) + u : ℝ) : ℂ) ^ (-s - 4)
  let H : ℝ → ℂ := fun u =>
    (p1 u : ℂ) * g0 u - (p2 u : ℂ) * g1 u + (p3 u : ℂ) * g2 u - (p4 u : ℂ) * g3 u
  have hH_deriv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt H (g0 u - (p4 u : ℂ) * g4 u) u := by
    intro u hu
    rw [Set.uIcc_of_le zero_le_one] at hu
    have hu0 : 0 ≤ u := hu.1
    have hp1 : HasDerivAt (fun x : ℝ => (p1 x : ℂ)) 1 u := by
      have : HasDerivAt p1 1 u := by
        unfold p1; simpa using (hasDerivAt_id u).sub_const (1 / 2 : ℝ)
      simpa using this.ofReal_comp
    have hp2 : HasDerivAt (fun x : ℝ => (p2 x : ℂ)) (p1 u : ℂ) u := by
      have : HasDerivAt p2 (p1 u) u := by
        unfold p2 p1
        have h1 := ((hasDerivAt_pow 2 u).div_const 2).sub ((hasDerivAt_id u).div_const 2)
        have h2 := h1.add_const (1 / 12 : ℝ)
        exact h2.congr_deriv (by ring)
      exact this.ofReal_comp
    have hp3 : HasDerivAt (fun x : ℝ => (p3 x : ℂ)) (p2 u : ℂ) u := by
      have : HasDerivAt p3 (p2 u) u := by
        unfold p3 p2
        have h1 := (((hasDerivAt_pow 3 u).div_const 6).sub ((hasDerivAt_pow 2 u).div_const 4)).add
          ((hasDerivAt_id u).div_const 12)
        exact h1.congr_deriv (by ring)
      exact this.ofReal_comp
    have hp4 : HasDerivAt (fun x : ℝ => (p4 x : ℂ)) (p3 u : ℂ) u := by
      have : HasDerivAt p4 (p3 u) u := by
        unfold p4 p3
        have h1 := ((((hasDerivAt_pow 4 u).div_const 24).sub ((hasDerivAt_pow 3 u).div_const 12)).add
          ((hasDerivAt_pow 2 u).div_const 24)).sub_const (1 / 720 : ℝ)
        exact h1.congr_deriv (by ring)
      exact this.ofReal_comp
    have hg0 : HasDerivAt g0 (g1 u) u := by
      simpa [g0, g1] using hasDerivAt_cpow_shift n hn (-s) u hu0
    have hg1 : HasDerivAt g1 (g2 u) u := by
      have h1 := (hasDerivAt_cpow_shift n hn (-s - 1) u hu0).const_mul (-s)
      refine h1.congr_deriv ?_
      simp only [g2]
      have hexp : -s - 1 - 1 = -s - 2 := by ring
      rw [hexp]; ring
    have hg2 : HasDerivAt g2 (g3 u) u := by
      have h1 := (hasDerivAt_cpow_shift n hn (-s - 2) u hu0).const_mul (s * (s + 1))
      refine h1.congr_deriv ?_
      simp only [g3]
      have hexp : -s - 2 - 1 = -s - 3 := by ring
      rw [hexp]; ring
    have hg3 : HasDerivAt g3 (g4 u) u := by
      have h1 := (hasDerivAt_cpow_shift n hn (-s - 3) u hu0).const_mul (-s * (s + 1) * (s + 2))
      refine h1.congr_deriv ?_
      simp only [g4]
      have hexp : -s - 3 - 1 = -s - 4 := by ring
      rw [hexp]; ring
    have hcomb := (((hp1.mul hg0).sub (hp2.mul hg1)).add (hp3.mul hg2)).sub (hp4.mul hg3)
    exact hcomb.congr_deriv (by ring)
  have hcont_g0 : ContinuousOn g0 (Set.uIcc 0 1) := by
    intro u hu
    rw [Set.uIcc_of_le zero_le_one] at hu
    exact (hasDerivAt_cpow_shift n hn (-s) u hu.1).continuousAt.continuousWithinAt
  have hcont_g4 : ContinuousOn (fun u => (p4 u : ℂ) * g4 u) (Set.uIcc 0 1) := by
    refine ContinuousOn.mul ?_ ?_
    · exact (Complex.continuous_ofReal.comp (by unfold p4; fun_prop)).continuousOn
    · intro u hu
      rw [Set.uIcc_of_le zero_le_one] at hu
      exact ((hasDerivAt_cpow_shift n hn (-s - 4) u hu.1).continuousAt.const_mul _).continuousWithinAt
  have hint_g0 : IntervalIntegrable g0 MeasureTheory.volume 0 1 :=
    hcont_g0.intervalIntegrable
  have hint_g4 : IntervalIntegrable (fun u => (p4 u : ℂ) * g4 u) MeasureTheory.volume 0 1 :=
    hcont_g4.intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hH_deriv (hint_g0.sub hint_g4)
  have hsub : ∫ u in (0 : ℝ)..1, (g0 u - (p4 u : ℂ) * g4 u) =
      (∫ u in (0 : ℝ)..1, g0 u) -
        s * (s + 1) * (s + 2) * (s + 3) *
          ∫ u in (0 : ℝ)..1, (p4 u : ℂ) * (((n : ℝ) + u : ℝ) : ℂ) ^ (-s - 4) := by
    rw [intervalIntegral.integral_sub hint_g0 hint_g4]
    congr 1
    rw [← intervalIntegral.integral_const_mul]
    congr 1; ext u; simp only [g4]; ring
  rw [← hsub, hftc]
  simp only [H, p1, p2, p3, p4, g0, g1, g2, g3]
  have hcast0 : (((n : ℝ) + (0 : ℝ) : ℝ) : ℂ) = (n : ℂ) := by simp
  have hcast1 : (((n : ℝ) + (1 : ℝ) : ℝ) : ℂ) = ((n + 1 : ℕ) : ℂ) := by push_cast; ring
  rw [hcast0, hcast1]
  push_cast
  ring

/-- Exact integral of `(n + u)^{-s}` over `[0, 1]` when `s ≠ 1`. -/
private lemma integral_cpow_unit (n : ℕ) (hn : 1 ≤ n) {s : ℂ} (hs : s ≠ 1) :
    ∫ u : ℝ in (0 : ℝ)..1, (((n : ℝ) + u : ℝ) : ℂ) ^ (-s) =
    ((n : ℂ) ^ (1 - s) - ((n + 1 : ℕ) : ℂ) ^ (1 - s)) / (s - 1) := by
  have hne : (1 : ℂ) - s ≠ 0 := by intro h; exact hs (by linear_combination -h)
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ => (((n : ℝ) + x : ℝ) : ℂ) ^ (1 - s) / (1 - s))
        ((((n : ℝ) + u : ℝ) : ℂ) ^ (-s)) u := by
    intro u hu
    rw [Set.uIcc_of_le zero_le_one] at hu
    have h1 := (hasDerivAt_cpow_shift n hn (1 - s) u hu.1).div_const (1 - s)
    refine h1.congr_deriv ?_
    rw [mul_div_cancel_left₀ _ hne]
    congr 1
    ring
  have hcont : ContinuousOn (fun u : ℝ => (((n : ℝ) + u : ℝ) : ℂ) ^ (-s)) (Set.uIcc 0 1) := by
    intro u hu
    rw [Set.uIcc_of_le zero_le_one] at hu
    exact (hasDerivAt_cpow_shift n hn (-s) u hu.1).continuousAt.continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  have hcast0 : (((n : ℝ) + (0 : ℝ) : ℝ) : ℂ) = (n : ℂ) := by simp
  have hcast1 : (((n : ℝ) + (1 : ℝ) : ℝ) : ℂ) = ((n + 1 : ℕ) : ℂ) := by push_cast; ring
  rw [hcast0, hcast1]
  have hne' : s - 1 ≠ 0 := sub_ne_zero.mpr hs
  field_simp [hne, hne']
  ring

/-- The Euler-Maclaurin `k = 4` remainder term for index `n`. -/
noncomputable def em4Term (n : ℕ) (s : ℂ) : ℂ :=
  ∫ u : ℝ in (0 : ℝ)..1, (p4 u : ℂ) * (((n : ℝ) + u : ℝ) : ℂ) ^ (-s - 4)

/-- Pointwise norm bound on `em4Term n s` for `n ≥ 1` and `s.re > -3`. -/
lemma norm_em4Term_le (n : ℕ) (hn : 1 ≤ n) (s : ℂ) (hs : -3 < s.re) :
    ‖em4Term n s‖ ≤ (1 / 720 : ℝ) * (n : ℝ) ^ (-(s.re + 4)) := by
  unfold em4Term
  have h1 : ‖∫ u : ℝ in (0 : ℝ)..1, (p4 u : ℂ) * (((n : ℝ) + u : ℝ) : ℂ) ^ (-s - 4)‖ ≤
      ((1 / 720 : ℝ) * (n : ℝ) ^ (-(s.re + 4))) * |(1 : ℝ) - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => ?_
    rw [Set.uIoc_of_le zero_le_one] at hu
    have hu0 : 0 ≤ u := hu.1.le
    have hu1 : u ≤ 1 := hu.2
    have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
    have hupos : (0 : ℝ) < (n : ℝ) + u := by linarith
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_cpow_eq_rpow_re_of_pos hupos]
    have hre : (-s - 4).re = -(s.re + 4) := by simp; ring
    rw [hre]
    have hexp_neg : -(s.re + 4) ≤ 0 := by linarith
    have hrpow_le : ((n : ℝ) + u) ^ (-(s.re + 4)) ≤ (n : ℝ) ^ (-(s.re + 4)) :=
      Real.rpow_le_rpow_of_nonpos hnpos (by linarith) hexp_neg
    exact mul_le_mul (abs_p4_le hu0 hu1) hrpow_le (by positivity) (by norm_num)
  simpa using h1

/-- Summability of `em4Term n s` on `Re(s) > -3`. -/
lemma summable_em4Term (M : ℕ) (hM : 1 ≤ M) {s : ℂ} (hs : -3 < s.re) :
    Summable (fun k : ℕ => em4Term (M + k) s) := by
  have hp : 1 < s.re + 4 := by linarith
  have hsum_real : Summable (fun k : ℕ => (1 / 720 : ℝ) * ((M + k : ℕ) : ℝ) ^ (-(s.re + 4))) := by
    have hbase : Summable (fun n : ℕ => ((n : ℝ) ^ (s.re + 4))⁻¹) :=
      Real.summable_nat_rpow_inv.mpr hp
    have hshift : Summable (fun k : ℕ => (((M + k : ℕ) : ℝ) ^ (s.re + 4))⁻¹) :=
      ((summable_nat_add_iff M).mpr hbase).congr fun k => by rw [add_comm]
    refine (hshift.mul_left (1 / 720 : ℝ)).congr fun k => ?_
    rw [Real.rpow_neg (by positivity)]
  refine Summable.of_norm_bounded hsum_real fun k => ?_
  exact norm_em4Term_le (M + k) (by omega) s hs

/-- Tail bound `∑_{k=0}^∞ (M + k)^{-α} ≤ (M - 1)^{1 - α} / (α - 1)` for `M ≥ 2` and `α > 1`. -/
lemma tsum_rpow_tail_le (M : ℕ) (hM : 2 ≤ M) {α : ℝ} (hα : 1 < α) :
    ∑' k : ℕ, ((M + k : ℕ) : ℝ) ^ (-α) ≤ ((M - 1 : ℕ) : ℝ) ^ (1 - α) / (α - 1) := by
  have hsum : Summable (fun k : ℕ => ((M + k : ℕ) : ℝ) ^ (-α)) := by
    have hbase := Real.summable_nat_rpow_inv.mpr hα
    refine ((summable_nat_add_iff M).mpr hbase).congr fun k => ?_
    rw [add_comm, Real.rpow_neg (by positivity)]
  refine hsum.tsum_le_of_sum_range_le fun N => ?_
  -- Each term (M + k)^{-α} ≤ ∫_{M + k - 1}^{M + k} x^{-α} dx = ((M+k-1)^{1-α} - (M+k)^{1-α}) / (α - 1)
  have hterm : ∀ k : ℕ, ((M + k : ℕ) : ℝ) ^ (-α) ≤
      (((M + k - 1 : ℕ) : ℝ) ^ (1 - α) - ((M + k : ℕ) : ℝ) ^ (1 - α)) / (α - 1) := by
    intro k
    have hm1 : (0 : ℝ) < ((M + k - 1 : ℕ) : ℝ) := by
      have : 1 ≤ M + k - 1 := by omega
      positivity
    have hmk : ((M + k : ℕ) : ℝ) = ((M + k - 1 : ℕ) : ℝ) + 1 := by
      have : M + k = (M + k - 1) + 1 := by omega
      exact_mod_cast this
    -- By MVT on f(x) = x^{1-α}/(1-α) on [a, a+1], f(a+1) - f(a) = c^{-α} ≥ (a+1)^{-α}
    let a : ℝ := ((M + k - 1 : ℕ) : ℝ)
    have hderiv : ∀ x ∈ Set.Icc a (a + 1),
        HasDerivAt (fun t : ℝ => t ^ (1 - α) / (1 - α)) (x ^ (-α)) x := by
      intro x hx
      have hxpos : 0 < x := lt_of_lt_of_le hm1 hx.1
      have h1 := (Real.hasDerivAt_rpow_const (Or.inl hxpos.ne') (p := 1 - α)).div_const (1 - α)
      have hne : 1 - α ≠ 0 := by linarith
      refine h1.congr_deriv ?_
      rw [mul_div_cancel_left₀ _ hne]
      congr 1
      ring
    have hmvt := exists_hasDerivAt_eq_slope (fun t : ℝ => t ^ (1 - α) / (1 - α))
      (fun x => x ^ (-α)) (by linarith : a < a + 1)
      (fun x hx => (hderiv x hx).continuousAt.continuousWithinAt)
      (fun x hx => hderiv x (Set.Ioo_subset_Icc_self hx))
    obtain ⟨c, hc, hslope⟩ := hmvt
    have hstep : ((a + 1) ^ (1 - α) / (1 - α) - a ^ (1 - α) / (1 - α)) / (a + 1 - a) =
        (a ^ (1 - α) - (a + 1) ^ (1 - α)) / (α - 1) := by
      have hne1 : 1 - α ≠ 0 := by linarith
      have hne2 : α - 1 ≠ 0 := by linarith
      field_simp [hne1, hne2]
      ring
    rw [hstep] at hslope
    rw [hmk, ← hslope]
    exact Real.rpow_le_rpow_of_nonpos (lt_trans hm1 hc.1) hc.2.le (by linarith)
  calc
    ∑ k ∈ Finset.range N, ((M + k : ℕ) : ℝ) ^ (-α)
      ≤ ∑ k ∈ Finset.range N,
          (((M + k - 1 : ℕ) : ℝ) ^ (1 - α) - ((M + k : ℕ) : ℝ) ^ (1 - α)) / (α - 1) :=
        Finset.sum_le_sum fun k _ => hterm k
    _ = ((((M - 1 : ℕ) : ℝ) ^ (1 - α) - ((M + N - 1 : ℕ) : ℝ) ^ (1 - α)) / (α - 1)) := by
        rw [← Finset.sum_div]
        congr 1
        have htele :
            ∑ k ∈ Finset.range N,
              (((M + k - 1 : ℕ) : ℝ) ^ (1 - α) - ((M + k : ℕ) : ℝ) ^ (1 - α)) =
            ((M - 1 : ℕ) : ℝ) ^ (1 - α) - ((M + N - 1 : ℕ) : ℝ) ^ (1 - α) := by
          induction N with
          | zero => simp
          | succ n ih =>
            rw [Finset.sum_range_succ, ih]
            have heq : M + (n + 1) - 1 = M + n := by omega
            rw [heq]
            ring
        exact htele
    _ ≤ ((M - 1 : ℕ) : ℝ) ^ (1 - α) / (α - 1) := by
        refine div_le_div_of_nonneg_right ?_ (by linarith)
        have : 0 ≤ ((M + N - 1 : ℕ) : ℝ) ^ (1 - α) := by positivity
        linarith

/-- Analyticity of the Euler-Maclaurin remainder `s ↦ ∑' k, em4Term (M + k) s` on `U_em`. -/
private lemma differentiableOn_em4_tsum (M : ℕ) (hM : 2 ≤ M) :
    DifferentiableOn ℂ (fun s => ∑' k : ℕ, em4Term (M + k) s) U_em := by
  -- Use differentiableOn_tsum_of_summable_norm on local balls inside U_em
  intro s0 hs0
  have hre0 : -3 < s0.re := hs0.1
  let δ : ℝ := (s0.re + 3) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  let σ : ℝ := s0.re - δ
  have hσ : -3 < σ := by dsimp only [σ, δ]; linarith
  have hball_sub : ball s0 δ ⊆ {s : ℂ | σ < s.re} := by
    intro s hs
    rw [mem_ball, dist_eq_norm] at hs
    have hre : |s.re - s0.re| < δ :=
      lt_of_le_of_lt (by simpa using Complex.abs_re_le_norm (s - s0)) hs
    have hre' := (abs_lt.mp hre).1
    change σ < s.re
    dsimp only [σ]
    linarith
  have hdiff_term : ∀ k : ℕ, DifferentiableOn ℂ (fun s => em4Term (M + k) s) (ball s0 δ) := by
    intro k w _
    -- Differentiate under the integral sign on compact [0, 1]
    have hpos : ∀ u ∈ Set.Icc (0 : ℝ) 1, (0 : ℝ) < ((M + k : ℕ) : ℝ) + u := by
      intro u hu
      have : (2 : ℝ) ≤ ((M + k : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ M + k)
      linarith [hu.1]
    have hd : HasDerivAt (fun z : ℂ => em4Term (M + k) z)
        (∫ u : ℝ in (0 : ℝ)..1,
          (p4 u : ℂ) * (-Complex.log ((((M + k : ℕ) : ℝ) + u : ℝ) : ℂ) *
            ((((M + k : ℕ) : ℝ) + u : ℝ) : ℂ) ^ (-w - 4))) w := by
      unfold em4Term
      -- Use intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      let F : ℂ → ℝ → ℂ := fun z u => (p4 u : ℂ) * ((((M + k : ℕ) : ℝ) + u : ℝ) : ℂ) ^ (-z - 4)
      let F' : ℂ → ℝ → ℂ := fun z u =>
        (p4 u : ℂ) * (-Complex.log ((((M + k : ℕ) : ℝ) + u : ℝ) : ℂ) *
          ((((M + k : ℕ) : ℝ) + u : ℝ) : ℂ) ^ (-z - 4))
      let B : ℝ := |Real.log (((M + k : ℕ) : ℝ) + 1)| *
        (((M + k : ℕ) : ℝ) + 1) ^ (|w.re| + 5)
      have hmain := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (F := F) (F' := F') (bound := fun _ => B) (s := ball w 1) (a := (0 : ℝ)) (b := (1 : ℝ))
        (μ := MeasureTheory.volume)
        (hs := ball_mem_nhds w zero_lt_one)
        (hF_meas := by
          filter_upwards with z
          refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_uIoc
          refine ContinuousOn.mul ?_ ?_
          · exact (Complex.continuous_ofReal.comp (by unfold p4; fun_prop)).continuousOn
          · intro u hu
            rw [Set.uIoc_of_le zero_le_one] at hu
            exact (hasDerivAt_cpow_shift (M + k) (by omega) (-z - 4) u hu.1.le).continuousAt.continuousWithinAt)
        (hF_int := by
          refine ContinuousOn.intervalIntegrable ?_
          refine ContinuousOn.mul ?_ ?_
          · exact (Complex.continuous_ofReal.comp (by unfold p4; fun_prop)).continuousOn
          · intro u hu
            rw [Set.uIcc_of_le zero_le_one] at hu
            exact (hasDerivAt_cpow_shift (M + k) (by omega) (-w - 4) u hu.1).continuousAt.continuousWithinAt)
        (hF'_meas := by
          refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_uIoc
          refine ContinuousOn.mul ?_ (ContinuousOn.mul ?_ ?_)
          · exact (Complex.continuous_ofReal.comp (by unfold p4; fun_prop)).continuousOn
          · intro u hu
            rw [Set.uIoc_of_le zero_le_one] at hu
            have hupos : (0 : ℝ) < ((M + k : ℕ) : ℝ) + u := hpos u ⟨hu.1.le, hu.2⟩
            have hcont_log : ContinuousAt (fun x : ℝ => -((Real.log (((M + k : ℕ) : ℝ) + x) : ℝ) : ℂ)) u :=
              (Complex.continuous_ofReal.continuousAt.comp
                ((Real.continuousAt_log hupos.ne').comp (continuous_const.add continuous_id).continuousAt)).neg
            have hev_log : (fun x : ℝ => -Complex.log ((((M + k : ℕ) : ℝ) + x : ℝ) : ℂ)) =ᶠ[𝓝 u]
                (fun x : ℝ => -((Real.log (((M + k : ℕ) : ℝ) + x) : ℝ) : ℂ)) := by
              have hopen : IsOpen {x : ℝ | 0 < ((M + k : ℕ) : ℝ) + x} :=
                isOpen_lt continuous_const (continuous_const.add continuous_id)
              filter_upwards [hopen.mem_nhds hupos] with x hx
              rw [Complex.ofReal_log hx.le]
            exact (hcont_log.congr hev_log.symm).continuousWithinAt
          · intro u hu
            rw [Set.uIoc_of_le zero_le_one] at hu
            exact (hasDerivAt_cpow_shift (M + k) (by omega) (-w - 4) u hu.1.le).continuousAt.continuousWithinAt)
        (h_bound := by
          filter_upwards with u hu z hz
          rw [Set.uIoc_of_le zero_le_one] at hu
          have hu0 : 0 ≤ u := hu.1.le
          have hu1 : u ≤ 1 := hu.2
          have hupos : (0 : ℝ) < ((M + k : ℕ) : ℝ) + u := hpos u ⟨hu0, hu1⟩
          have huge1 : (1 : ℝ) ≤ ((M + k : ℕ) : ℝ) + u := by
            have : (2 : ℝ) ≤ ((M + k : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ M + k)
            linarith
          have hule : ((M + k : ℕ) : ℝ) + u ≤ ((M + k : ℕ) : ℝ) + 1 := by linarith
          simp only [F', norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
              Complex.norm_cpow_eq_rpow_re_of_pos hupos]
          have hp4_le : |p4 u| ≤ 1 := le_trans (abs_p4_le hu0 hu1) (by norm_num)
          have hlog_eq : ‖Complex.log ((((M + k : ℕ) : ℝ) + u : ℝ) : ℂ)‖ =
              |Real.log (((M + k : ℕ) : ℝ) + u)| := by
            rw [← Complex.ofReal_log hupos.le, Complex.norm_real, Real.norm_eq_abs]
          rw [hlog_eq]
          have hlog_nonneg : 0 ≤ Real.log (((M + k : ℕ) : ℝ) + u) := Real.log_nonneg huge1
          have hlog_le : |Real.log (((M + k : ℕ) : ℝ) + u)| ≤
              |Real.log (((M + k : ℕ) : ℝ) + 1)| := by
            rw [abs_of_nonneg hlog_nonneg, abs_of_nonneg (Real.log_nonneg (by linarith))]
            exact Real.log_le_log hupos hule
          have hzre : (-z - 4).re ≤ |w.re| + 5 := by
            rw [mem_ball, dist_eq_norm] at hz
            have h1 : |z.re - w.re| ≤ 1 := le_trans (by simpa using Complex.abs_re_le_norm (z - w)) hz.le
            have h2 := (abs_le.mp h1).1
            simp only [sub_re, neg_re]
            have : -w.re ≤ |w.re| := neg_le_abs w.re
            norm_num
            linarith
          have hrpow_le : (((M + k : ℕ) : ℝ) + u) ^ (-z - 4).re ≤
              (((M + k : ℕ) : ℝ) + 1) ^ (|w.re| + 5) := by
            calc
              (((M + k : ℕ) : ℝ) + u) ^ (-z - 4).re
                ≤ (((M + k : ℕ) : ℝ) + u) ^ (|w.re| + 5) :=
                  Real.rpow_le_rpow_of_exponent_le huge1 hzre
              _ ≤ (((M + k : ℕ) : ℝ) + 1) ^ (|w.re| + 5) :=
                  Real.rpow_le_rpow hupos.le hule (by positivity)
          calc
            |p4 u| * (|Real.log (((M + k : ℕ) : ℝ) + u)| *
                (((M + k : ℕ) : ℝ) + u) ^ (-z - 4).re)
              ≤ 1 * (|Real.log (((M + k : ℕ) : ℝ) + 1)| *
                (((M + k : ℕ) : ℝ) + 1) ^ (|w.re| + 5)) := by
                refine mul_le_mul hp4_le ?_ (by positivity) (by norm_num)
                exact mul_le_mul hlog_le hrpow_le (by positivity) (abs_nonneg _)
            _ = B := by ring)
        (bound_integrable := intervalIntegrable_const)
        (h_diff := by
          filter_upwards with u hu z _
          rw [Set.uIoc_of_le zero_le_one] at hu
          have hupos : (0 : ℝ) < ((M + k : ℕ) : ℝ) + u := hpos u ⟨hu.1.le, hu.2⟩
          have hne : ((((M + k : ℕ) : ℝ) + u : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hupos.ne'
          have h1 : HasDerivAt (fun z : ℂ => -z - 4) (-1) z := by
            simpa using (hasDerivAt_id z).neg.sub_const 4
          have h2 := (hasDerivAt_const_cpow_fun hne h1).const_mul (p4 u : ℂ)
          refine h2.congr_deriv ?_
          simp only [F']
          ring)
      exact hmain.2
    exact hd.differentiableAt.differentiableWithinAt
  have hbound_sum : Summable (fun k : ℕ => (1 / 720 : ℝ) * ((M + k : ℕ) : ℝ) ^ (-(σ + 4))) := by
    have hp : 1 < σ + 4 := by linarith
    have hbase := Real.summable_nat_rpow_inv.mpr hp
    refine (((summable_nat_add_iff M).mpr hbase).mul_left (1 / 720 : ℝ)).congr fun k => ?_
    rw [add_comm, Real.rpow_neg (by positivity)]
  have hdiff_ball : DifferentiableOn ℂ (fun s => ∑' k : ℕ, em4Term (M + k) s) (ball s0 δ) := by
    refine differentiableOn_tsum_of_summable_norm hbound_sum hdiff_term isOpen_ball fun k w hw => ?_
    have hw_re : σ < w.re := hball_sub hw
    have h1 := norm_em4Term_le (M + k) (by omega) w (lt_trans hσ hw_re)
    refine le_trans h1 ?_
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have hge1 : (1 : ℝ) ≤ ((M + k : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ M + k)
    exact Real.rpow_le_rpow_of_exponent_le hge1 (by linarith)
  exact (hdiff_ball.differentiableAt (ball_mem_nhds s0 hδ)).differentiableWithinAt

/-- Euler-Maclaurin `k = 4` formula for `riemannZeta s` for all `s ∈ U_em` and `M ≥ 2`. -/
theorem riemannZeta_eq_em4 (M : ℕ) (hM : 2 ≤ M) {s : ℂ} (hs : s ∈ U_em) :
    riemannZeta s =
      (∑ n ∈ Finset.Ico 1 M, (n : ℂ) ^ (-s)) +
      (M : ℂ) ^ (1 - s) / (s - 1) +
      ((1 : ℂ) / 2) * (M : ℂ) ^ (-s) +
      (s / 12) * (M : ℂ) ^ (-s - 1) -
      (s * (s + 1) * (s + 2) / 720) * (M : ℂ) ^ (-s - 3) -
      s * (s + 1) * (s + 2) * (s + 3) * (∑' k : ℕ, em4Term (M + k) s) := by
  let RHS : ℂ → ℂ := fun w =>
    (∑ n ∈ Finset.Ico 1 M, (n : ℂ) ^ (-w)) +
    (M : ℂ) ^ (1 - w) / (w - 1) +
    ((1 : ℂ) / 2) * (M : ℂ) ^ (-w) +
    (w / 12) * (M : ℂ) ^ (-w - 1) -
    (w * (w + 1) * (w + 2) / 720) * (M : ℂ) ^ (-w - 3) -
    w * (w + 1) * (w + 2) * (w + 3) * (∑' k : ℕ, em4Term (M + k) w)
  have hM_ne : (M : ℂ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  have hRHS_diff : DifferentiableOn ℂ RHS U_em := by
    have h1 : DifferentiableOn ℂ (fun w => ∑ n ∈ Finset.Ico 1 M, (n : ℂ) ^ (-w)) U_em := by
      refine DifferentiableOn.fun_sum fun n hn => ?_
      have hn_ne : (n : ℂ) ≠ 0 := by
        rw [Finset.mem_Ico] at hn
        exact_mod_cast (by omega : n ≠ 0)
      intro w _
      exact (hasDerivAt_const_cpow_fun hn_ne (hasDerivAt_id w).neg).differentiableAt.differentiableWithinAt
    have h2 : DifferentiableOn ℂ (fun w => (M : ℂ) ^ (1 - w) / (w - 1)) U_em := by
      refine DifferentiableOn.div ?_ (differentiableOn_id.sub (differentiableOn_const 1)) ?_
      · intro w _
        exact (hasDerivAt_const_cpow_fun hM_ne
          ((hasDerivAt_id w).const_sub 1)).differentiableAt.differentiableWithinAt
      · intro w hw; exact sub_ne_zero.mpr (ne_one_of_mem_U_em hw)
    have h3 : DifferentiableOn ℂ (fun w => ((1 : ℂ) / 2) * (M : ℂ) ^ (-w)) U_em := by
      intro w _
      exact ((hasDerivAt_const_cpow_fun hM_ne
        (hasDerivAt_id w).neg).const_mul _).differentiableAt.differentiableWithinAt
    have h4 : DifferentiableOn ℂ (fun w => (w / 12) * (M : ℂ) ^ (-w - 1)) U_em := by
      refine (differentiableOn_id.div_const 12).mul ?_
      intro w _
      exact (hasDerivAt_const_cpow_fun hM_ne
        ((hasDerivAt_id w).neg.sub_const 1)).differentiableAt.differentiableWithinAt
    have h5 : DifferentiableOn ℂ (fun w => (w * (w + 1) * (w + 2) / 720) * (M : ℂ) ^ (-w - 3)) U_em := by
      refine ((((differentiableOn_id.mul (differentiableOn_id.add (differentiableOn_const 1))).mul
        (differentiableOn_id.add (differentiableOn_const 2))).div_const 720)).mul ?_
      intro w _
      exact (hasDerivAt_const_cpow_fun hM_ne
        ((hasDerivAt_id w).neg.sub_const 3)).differentiableAt.differentiableWithinAt
    have h6 : DifferentiableOn ℂ
        (fun w => w * (w + 1) * (w + 2) * (w + 3) * (∑' k : ℕ, em4Term (M + k) w)) U_em := by
      refine (((differentiableOn_id.mul (differentiableOn_id.add (differentiableOn_const 1))).mul
        (differentiableOn_id.add (differentiableOn_const 2))).mul
        (differentiableOn_id.add (differentiableOn_const 3))).mul (differentiableOn_em4_tsum M hM)
    exact ((((h1.add h2).add h3).add h4).sub h5).sub h6
  have hζ_diff : DifferentiableOn ℂ riemannZeta U_em :=
    fun w hw => (differentiableAt_riemannZeta (ne_one_of_mem_U_em hw)).differentiableWithinAt
  have hζ_an : AnalyticOnNhd ℂ riemannZeta U_em := hζ_diff.analyticOnNhd isOpen_U_em
  have hRHS_an : AnalyticOnNhd ℂ RHS U_em := hRHS_diff.analyticOnNhd isOpen_U_em
  have hev : riemannZeta =ᶠ[𝓝 (2 + 14 * I)] RHS := by
    have hopen : IsOpen {w : ℂ | 1 < w.re} := isOpen_lt continuous_const continuous_re
    filter_upwards [hopen.mem_nhds (by simp : (2 + 14 * I : ℂ) ∈ {w : ℂ | 1 < w.re})] with w hw
    have hw_ne1 : w ≠ 1 := by intro h; rw [h] at hw; simp at hw
    -- For Re w > 1, prove riemannZeta w = RHS w by taking N → ∞ in telescoping sum!
    have hsum_zeta : HasSum (fun n : ℕ => 1 / (n : ℂ) ^ w) (riemannZeta w) := by
      rw [zeta_eq_tsum_one_div_nat_cpow hw]
      exact (Complex.summable_one_div_nat_cpow.mpr hw).hasSum
    have hsum_em : HasSum (fun k : ℕ => em4Term (M + k) w) (∑' k : ℕ, em4Term (M + k) w) :=
      (summable_em4Term M (by omega) (by linarith)).hasSum
    -- Finite telescoping identity for any N ≥ 0:
    have hfinite : ∀ N : ℕ,
        (∑ n ∈ Finset.Ico 1 (M + N), (n : ℂ) ^ (-w)) =
        (∑ n ∈ Finset.Ico 1 M, (n : ℂ) ^ (-w)) +
        ((M : ℂ) ^ (1 - w) - ((M + N : ℕ) : ℂ) ^ (1 - w)) / (w - 1) +
        ((1 : ℂ) / 2) * ((M : ℂ) ^ (-w) - ((M + N : ℕ) : ℂ) ^ (-w)) +
        (w / 12) * ((M : ℂ) ^ (-w - 1) - ((M + N : ℕ) : ℂ) ^ (-w - 1)) -
        (w * (w + 1) * (w + 2) / 720) * ((M : ℂ) ^ (-w - 3) - ((M + N : ℕ) : ℂ) ^ (-w - 3)) -
        w * (w + 1) * (w + 2) * (w + 3) * (∑ k ∈ Finset.range N, em4Term (M + k) w) := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        have hIco : Finset.Ico 1 (M + (N + 1)) = insert (M + N) (Finset.Ico 1 (M + N)) := by
          ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hIco, Finset.sum_insert (by simp), ih, Finset.sum_range_succ]
        have hunit := em4_unit_interval (M + N) (by omega) w
        have hint := integral_cpow_unit (M + N) (by omega) hw_ne1
        rw [hint] at hunit
        have hunit' :
            (((M + N : ℕ) : ℂ) ^ (1 - w) - ((M + N + 1 : ℕ) : ℂ) ^ (1 - w)) / (w - 1) -
              w * (w + 1) * (w + 2) * (w + 3) * em4Term (M + N) w =
            ((1 : ℂ) / 2) * (((M + N : ℕ) : ℂ) ^ (-w) + ((M + N + 1 : ℕ) : ℂ) ^ (-w)) +
              (w / 12) * (((M + N + 1 : ℕ) : ℂ) ^ (-w - 1) - ((M + N : ℕ) : ℂ) ^ (-w - 1)) -
              (w * (w + 1) * (w + 2) / 720) * (((M + N + 1 : ℕ) : ℂ) ^ (-w - 3) - ((M + N : ℕ) : ℂ) ^ (-w - 3)) :=
          hunit
        have hMNs : M + (N + 1) = (M + N) + 1 := by omega
        rw [hMNs]
        linear_combination -hunit'
    -- Take limit N → ∞ on both sides!
    have hLHS_lim : Tendsto (fun N : ℕ => ∑ n ∈ Finset.Ico 1 (M + N), (n : ℂ) ^ (-w))
        atTop (nhds (riemannZeta w)) := by
      have h1 : Tendsto (fun m : ℕ => ∑ n ∈ Finset.range m, 1 / (n : ℂ) ^ w)
          atTop (nhds (riemannZeta w)) := hsum_zeta.tendsto_sum_nat
      have h2 := h1.comp (tendsto_add_atTop_nat M)
      refine h2.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N _
      change ∑ n ∈ Finset.range (N + M), 1 / (n : ℂ) ^ w = ∑ n ∈ Finset.Ico 1 (M + N), (n : ℂ) ^ (-w)
      rw [add_comm N M]
      have hsplit : Finset.range (M + N) = insert 0 (Finset.Ico 1 (M + N)) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have hw0 : w ≠ 0 := by intro h; rw [h] at hw; simp at hw; linarith
      simp only [Nat.cast_zero, Complex.zero_cpow hw0, div_zero, zero_add]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [Finset.mem_Ico] at hn
      rw [Complex.cpow_neg, one_div]
    have hpow_zero : ∀ a : ℂ, a.re < 0 →
        Tendsto (fun N : ℕ => ((M + N : ℕ) : ℂ) ^ a) atTop (nhds 0) := by
      intro a ha
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hreal : Tendsto (fun N : ℕ => ((M + N : ℕ) : ℝ) ^ a.re) atTop (nhds 0) := by
        have hbase := tendsto_rpow_neg_atTop (show 0 < -a.re by linarith)
        have hcomp := hbase.comp (tendsto_natCast_atTop_atTop (R := ℝ) |>.comp (tendsto_add_atTop_nat M))
        refine hcomp.congr fun N => ?_
        simp [Function.comp, add_comm, neg_neg]
      refine hreal.congr fun N => ?_
      have hpos : (0 : ℝ) < ((M + N : ℕ) : ℝ) := by positivity
      simpa using (Complex.norm_cpow_eq_rpow_re_of_pos hpos a).symm
    have hlim1 : Tendsto (fun N : ℕ => ((M + N : ℕ) : ℂ) ^ (1 - w)) atTop (nhds 0) :=
      hpow_zero (1 - w) (by simp; linarith)
    have hlim2 : Tendsto (fun N : ℕ => ((M + N : ℕ) : ℂ) ^ (-w)) atTop (nhds 0) :=
      hpow_zero (-w) (by simp; linarith)
    have hlim3 : Tendsto (fun N : ℕ => ((M + N : ℕ) : ℂ) ^ (-w - 1)) atTop (nhds 0) :=
      hpow_zero (-w - 1) (by simp; linarith)
    have hlim4 : Tendsto (fun N : ℕ => ((M + N : ℕ) : ℂ) ^ (-w - 3)) atTop (nhds 0) :=
      hpow_zero (-w - 3) (by simp; linarith)
    have hlim_em : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, em4Term (M + k) w)
        atTop (nhds (∑' k : ℕ, em4Term (M + k) w)) := hsum_em.tendsto_sum_nat
    have hRHS_lim : Tendsto (fun N : ℕ => ∑ n ∈ Finset.Ico 1 (M + N), (n : ℂ) ^ (-w))
        atTop (nhds (RHS w)) := by
      simp_rw [hfinite]
      have ht1 : Tendsto (fun N : ℕ => ((M : ℂ) ^ (1 - w) - ((M + N : ℕ) : ℂ) ^ (1 - w)) / (w - 1))
          atTop (nhds ((M : ℂ) ^ (1 - w) / (w - 1))) := by
        simpa using (tendsto_const_nhds.sub hlim1).div_const (w - 1)
      have ht2 : Tendsto (fun N : ℕ => ((1 : ℂ) / 2) * ((M : ℂ) ^ (-w) - ((M + N : ℕ) : ℂ) ^ (-w)))
          atTop (nhds (((1 : ℂ) / 2) * (M : ℂ) ^ (-w))) := by
        simpa using (tendsto_const_nhds.sub hlim2).const_mul ((1 : ℂ) / 2)
      have ht3 : Tendsto (fun N : ℕ => (w / 12) * ((M : ℂ) ^ (-w - 1) - ((M + N : ℕ) : ℂ) ^ (-w - 1)))
          atTop (nhds ((w / 12) * (M : ℂ) ^ (-w - 1))) := by
        simpa using (tendsto_const_nhds.sub hlim3).const_mul (w / 12)
      have ht4 : Tendsto (fun N : ℕ =>
          (w * (w + 1) * (w + 2) / 720) * ((M : ℂ) ^ (-w - 3) - ((M + N : ℕ) : ℂ) ^ (-w - 3)))
          atTop (nhds ((w * (w + 1) * (w + 2) / 720) * (M : ℂ) ^ (-w - 3))) := by
        simpa using (tendsto_const_nhds.sub hlim4).const_mul (w * (w + 1) * (w + 2) / 720)
      have ht5 : Tendsto (fun N : ℕ =>
          w * (w + 1) * (w + 2) * (w + 3) * (∑ k ∈ Finset.range N, em4Term (M + k) w))
          atTop (nhds (w * (w + 1) * (w + 2) * (w + 3) * (∑' k : ℕ, em4Term (M + k) w))) :=
        hlim_em.const_mul _
      exact ((((tendsto_const_nhds.add ht1).add ht2).add ht3).sub ht4).sub ht5
    exact tendsto_nhds_unique hLHS_lim hRHS_lim
  exact hζ_an.eqOn_of_preconnected_of_eventuallyEq hRHS_an isPreconnected_U_em mem_U_em_base hev hs




/-!
## Block C: Computable Gaussian-rational (`QC`) polynomial arithmetic & certified `riemannZeta` approximation
-/

abbrev QC := ℚ × ℚ

private def qcAdd (a b : QC) : QC := (a.1 + b.1, a.2 + b.2)
private def qcSub (a b : QC) : QC := (a.1 - b.1, a.2 - b.2)
private def qcMul (a b : QC) : QC := (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)
private def qcScale (s : ℚ) (a : QC) : QC := (s * a.1, s * a.2)
private def qcNormSq (a : QC) : ℚ := a.1 * a.1 + a.2 * a.2
private def qcInv (a : QC) : QC :=
  let d := a.1 * a.1 + a.2 * a.2
  (a.1 / d, -a.2 / d)

private noncomputable def toC (a : QC) : ℂ := (a.1 : ℂ) + (a.2 : ℂ) * I

private lemma toC_zero : toC (0, 0) = 0 := by simp [toC]
private lemma toC_one : toC (1, 0) = 1 := by simp [toC]

private lemma toC_add (a b : QC) : toC (qcAdd a b) = toC a + toC b := by
  simp only [toC, qcAdd, Rat.cast_add]; ring

private lemma toC_sub (a b : QC) : toC (qcSub a b) = toC a - toC b := by
  simp only [toC, qcSub, Rat.cast_sub]; ring

private lemma toC_mul (a b : QC) : toC (qcMul a b) = toC a * toC b := by
  simp only [toC, qcMul, Rat.cast_sub, Rat.cast_add, Rat.cast_mul]
  linear_combination -(a.2 : ℂ) * (b.2 : ℂ) * Complex.I_sq

private lemma toC_scale (s : ℚ) (a : QC) : toC (qcScale s a) = (s : ℂ) * toC a := by
  simp only [toC, qcScale, Rat.cast_mul]; ring

private lemma norm_toC_le_of_sq (a : QC) (r : ℚ) (hr : 0 ≤ r) (hsq : qcNormSq a ≤ r * r) :
    ‖toC a‖ ≤ (r : ℝ) := by
  rw [Complex.norm_def]
  refine Real.sqrt_le_iff.mpr ⟨by exact_mod_cast hr, ?_⟩
  rw [Complex.normSq_apply]
  have hre : (toC a).re = (a.1 : ℝ) := by simp [toC]
  have him : (toC a).im = (a.2 : ℝ) := by simp [toC]
  rw [hre, him]
  have hcast : ((qcNormSq a : ℚ) : ℝ) ≤ ((r * r : ℚ) : ℝ) := by exact_mod_cast hsq
  simpa [qcNormSq, sq] using hcast

private lemma norm_toC_ge_of_sq (a : QC) (r : ℚ) (hsq : r * r ≤ qcNormSq a) :
    (r : ℝ) ≤ ‖toC a‖ := by
  rw [Complex.norm_def]
  refine Real.le_sqrt_of_sq_le ?_
  rw [Complex.normSq_apply]
  have hre : (toC a).re = (a.1 : ℝ) := by simp [toC]
  have him : (toC a).im = (a.2 : ℝ) := by simp [toC]
  rw [hre, him]
  have hcast : ((r * r : ℚ) : ℝ) ≤ ((qcNormSq a : ℚ) : ℝ) := by exact_mod_cast hsq
  simpa [qcNormSq, sq] using hcast

/-! ### Computable polynomials over `QC` -/

private def polyAdd : List QC → List QC → List QC
  | [], bs => bs
  | as, [] => as
  | a :: as, b :: bs => qcAdd a b :: polyAdd as bs

private def polyMapMul (c : QC) : List QC → List QC
  | [] => []
  | a :: as => qcMul c a :: polyMapMul c as

private def polyMul : List QC → List QC → List QC
  | [], _ => []
  | a :: as, bs => polyAdd (polyMapMul a bs) ((0, 0) :: polyMul as bs)

private noncomputable def evalPoly : List QC → ℂ → ℂ
  | [], _ => 0
  | a :: as, z => toC a + z * evalPoly as z

private lemma evalPoly_add (A B : List QC) (z : ℂ) :
    evalPoly (polyAdd A B) z = evalPoly A z + evalPoly B z := by
  induction A generalizing B with
  | nil => simp [polyAdd, evalPoly]
  | cons a as ih =>
    cases B with
    | nil => simp [polyAdd, evalPoly]
    | cons b bs =>
      simp only [polyAdd, evalPoly, toC_add, ih bs]
      ring

private lemma evalPoly_mapMul (c : QC) (B : List QC) (z : ℂ) :
    evalPoly (polyMapMul c B) z = toC c * evalPoly B z := by
  induction B with
  | nil => simp [polyMapMul, evalPoly]
  | cons b bs ih =>
    simp only [polyMapMul, evalPoly, toC_mul, ih]
    ring

private lemma evalPoly_mul (A B : List QC) (z : ℂ) :
    evalPoly (polyMul A B) z = evalPoly A z * evalPoly B z := by
  induction A with
  | nil => simp [polyMul, evalPoly]
  | cons a as ih =>
    simp only [polyMul, evalPoly_add, evalPoly_mapMul, evalPoly, toC_zero, zero_add, ih]
    ring

private def polySub : List QC → List QC → List QC
  | [], bs => bs.map (fun b => qcSub (0, 0) b)
  | as, [] => as
  | a :: as, b :: bs => qcSub a b :: polySub as bs

private lemma evalPoly_neg (B : List QC) (z : ℂ) :
    evalPoly (B.map (fun b => qcSub (0, 0) b)) z = -evalPoly B z := by
  induction B with
  | nil => simp [evalPoly]
  | cons b bs ih =>
    simp only [List.map_cons, evalPoly, toC_sub, toC_zero, zero_sub, ih]
    ring

private lemma evalPoly_sub (A B : List QC) (z : ℂ) :
    evalPoly (polySub A B) z = evalPoly A z - evalPoly B z := by
  induction A generalizing B with
  | nil => simp [polySub, evalPoly, evalPoly_neg]
  | cons a as ih =>
    cases B with
    | nil => simp [polySub, evalPoly]
    | cons b bs =>
      simp only [polySub, evalPoly, toC_sub, ih bs]
      ring

private lemma evalPoly_append (A B : List QC) (z : ℂ) :
    evalPoly (A ++ B) z = evalPoly A z + z ^ A.length * evalPoly B z := by
  induction A with
  | nil => simp [evalPoly]
  | cons a as ih =>
    simp only [List.cons_append, List.length_cons, evalPoly, ih, pow_succ']
    ring

private lemma evalPoly_take_drop (P : List QC) (n : ℕ) (z : ℂ) :
    evalPoly P z = evalPoly (P.take n) z + z ^ (P.take n).length * evalPoly (P.drop n) z := by
  conv_lhs => rw [← List.take_append_drop n P]
  exact evalPoly_append (P.take n) (P.drop n) z

/-- Computable checker for coefficient-wise norm bounds `|p_i| ≤ b_i`. -/
private def checkBounds : List QC → List ℚ → Bool
  | [], [] => true
  | p :: ps, b :: bs => decide (0 ≤ b ∧ qcNormSq p ≤ b * b) && checkBounds ps bs
  | _, _ => false

/-- Horner evaluation of `∑ b_i r^i` in `ℚ`. -/
private def evalBounds : List ℚ → ℚ → ℚ
  | [], _ => 0
  | b :: bs, r => b + r * evalBounds bs r

private lemma norm_evalPoly_le_of_checkBounds (P : List QC) (B : List ℚ) (r : ℚ) (hr : 0 ≤ r)
    (hchk : checkBounds P B = true) {z : ℂ} (hz : ‖z‖ ≤ (r : ℝ)) :
    ‖evalPoly P z‖ ≤ (evalBounds B r : ℝ) := by
  induction P generalizing B with
  | nil =>
    cases B with
    | nil => simp [evalPoly, evalBounds]
    | cons _ _ => simp [checkBounds] at hchk
  | cons p ps ih =>
    cases B with
    | nil => simp [checkBounds] at hchk
    | cons b bs =>
      simp only [checkBounds, Bool.and_eq_true, decide_eq_true_eq] at hchk
      obtain ⟨⟨hb0, hsq⟩, hrest⟩ := hchk
      have hp : ‖toC p‖ ≤ (b : ℝ) := norm_toC_le_of_sq p b hb0 hsq
      have hps : ‖evalPoly ps z‖ ≤ (evalBounds bs r : ℝ) := ih bs hrest
      have hne0 : 0 ≤ (evalBounds bs r : ℝ) := le_trans (norm_nonneg _) hps
      simp only [evalPoly, evalBounds, Rat.cast_add, Rat.cast_mul]
      calc
        ‖toC p + z * evalPoly ps z‖
          ≤ ‖toC p‖ + ‖z * evalPoly ps z‖ := norm_add_le _ _
        _ = ‖toC p‖ + ‖z‖ * ‖evalPoly ps z‖ := by rw [norm_mul]
        _ ≤ (b : ℝ) + (r : ℝ) * (evalBounds bs r : ℝ) :=
            add_le_add hp (mul_le_mul hz hps (norm_nonneg _) (by exact_mod_cast hr))

/-- Evaluation of Taylor polynomial `∑_{m=0}^{K-1} a_m z^m` built as a list. -/
private def expPolyListAux (ell : ℚ) : ℕ → ℕ → ℚ → List QC
  | 0, _, _ => []
  | k + 1, m, cur => (cur, 0) :: expPolyListAux ell k (m + 1) (cur * (-ell) / (m + 1 : ℚ))

private def expPolyList (ell : ℚ) (K : ℕ) : List QC := expPolyListAux ell K 0 1

private lemma evalPoly_expPolyListAux (ell : ℚ) (K m : ℕ) (cur : ℚ) (z : ℂ) :
    evalPoly (expPolyListAux ell K m cur) z =
      ∑ j ∈ Finset.range K, (cur : ℂ) * ((-ell : ℂ) * z) ^ j *
        ((m.factorial : ℕ) : ℂ) / (((m + j).factorial : ℕ) : ℂ) := by
  induction K generalizing m cur with
  | zero => simp [expPolyListAux, evalPoly]
  | succ k ih =>
    rw [expPolyListAux, evalPoly, Finset.sum_range_succ']
    have h0 : toC (cur, 0) = (cur : ℂ) * ((-ell : ℂ) * z) ^ 0 * ((m.factorial : ℕ) : ℂ) /
        (((m + 0).factorial : ℕ) : ℂ) := by
      have hm : ((m.factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
      simp only [toC, Rat.cast_zero, zero_mul, add_zero, pow_zero, mul_one, add_zero]
      exact (mul_div_cancel_right₀ (cur : ℂ) hm).symm
    rw [h0, ih (m + 1) (cur * (-ell) / (m + 1 : ℚ)), Finset.mul_sum, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have hm1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    rw [show m + (j + 1) = m + 1 + j by omega, Nat.factorial_succ m, pow_succ']
    push_cast
    field_simp [hm1]

private lemma evalPoly_expPolyList (ell : ℚ) (K : ℕ) (z : ℂ) :
    evalPoly (expPolyList ell K) z =
      ∑ j ∈ Finset.range K, ((-(ell : ℂ)) * z) ^ j / (j.factorial : ℂ) := by
  rw [expPolyList, evalPoly_expPolyListAux]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp

/-- Geometric polynomial `a * ∑_{m=0}^{K-1} (-a * z)^m` approximating `1 / (w0 + z)` where `a = w0⁻¹`. -/
private def geomPolyListAux (neg_a : QC) : ℕ → QC → List QC
  | 0, _ => []
  | k + 1, cur => cur :: geomPolyListAux neg_a k (qcMul cur neg_a)

private def geomPolyList (w0 : QC) (K : ℕ) : List QC :=
  let a := qcInv w0
  geomPolyListAux (qcSub (0, 0) a) K a

private lemma toC_qcInv (a : QC) (ha : a ≠ (0, 0)) : toC (qcInv a) = (toC a)⁻¹ := by
  have hd : a.1 * a.1 + a.2 * a.2 ≠ 0 := by
    intro h0
    apply ha
    have h1 : a.1 = 0 := by nlinarith
    have h2 : a.2 = 0 := by nlinarith
    exact Prod.ext h1 h2
  have hne : toC a ≠ 0 := by
    intro h0
    have hre : (toC a).re = 0 := by rw [h0]; simp
    have him : (toC a).im = 0 := by rw [h0]; simp
    simp only [toC, add_re, ratCast_re, mul_re, I_re, mul_zero, ratCast_im, I_im, mul_one, sub_zero,
      add_zero, add_im, mul_im, zero_add] at hre him
    have h1 : a.1 = 0 := by exact_mod_cast hre
    have h2 : a.2 = 0 := by exact_mod_cast him
    exact ha (Prod.ext h1 h2)
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← toC_mul, ← toC_one]
  congr 1
  simp only [qcInv, qcMul]
  ext
  · dsimp only
    rw [show a.1 / (a.1 * a.1 + a.2 * a.2) * a.1 - -a.2 / (a.1 * a.1 + a.2 * a.2) * a.2 =
        (a.1 * a.1 + a.2 * a.2) / (a.1 * a.1 + a.2 * a.2) by ring]
    exact div_self hd
  · dsimp only
    ring

private lemma evalPoly_geomPolyListAux (neg_a : QC) (K : ℕ) (cur : QC) (z : ℂ) :
    evalPoly (geomPolyListAux neg_a K cur) z =
      toC cur * ∑ j ∈ Finset.range K, (toC neg_a * z) ^ j := by
  induction K generalizing cur with
  | zero => simp [geomPolyListAux, evalPoly]
  | succ k ih =>
    rw [geomPolyListAux, evalPoly, ih (qcMul cur neg_a), toC_mul, Finset.sum_range_succ']
    rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    have h0 : toC cur * (toC neg_a * z) ^ 0 = toC cur := by simp
    rw [h0, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_succ']
    ring

private lemma geom_identity (w0 : QC) (hw0 : w0 ≠ (0, 0)) (K : ℕ) (z : ℂ) (hden : toC w0 + z ≠ 0) :
    (toC w0 + z)⁻¹ - evalPoly (geomPolyList w0 K) z =
      (-z / toC w0) ^ K / (toC w0 + z) := by
  have hw0C : toC w0 ≠ 0 := by
    intro h0
    have hre : (toC w0).re = 0 := by rw [h0]; simp
    have him : (toC w0).im = 0 := by rw [h0]; simp
    simp only [toC, add_re, ratCast_re, mul_re, I_re, mul_zero, ratCast_im, I_im, mul_one, sub_zero,
      add_zero, add_im, mul_im, zero_add] at hre him
    exact hw0 (Prod.ext (by exact_mod_cast hre) (by exact_mod_cast him))
  rw [geomPolyList, evalPoly_geomPolyListAux, toC_sub, toC_zero, zero_sub, toC_qcInv w0 hw0]
  have hr : (-(toC w0)⁻¹) * z = -z / toC w0 := by ring
  rw [hr]
  have h1r : 1 - (-z / toC w0) = (toC w0 + z) / toC w0 := by field_simp [hw0C]; ring
  have hgeom : (∑ j ∈ Finset.range K, (-z / toC w0) ^ j) * (1 - (-z / toC w0)) =
      1 - (-z / toC w0) ^ K := by
    have := geom_sum_mul (-z / toC w0) K
    linear_combination -this
  rw [h1r] at hgeom
  have hmul : ((toC w0 + z)⁻¹ - (toC w0)⁻¹ * ∑ j ∈ Finset.range K, (-z / toC w0) ^ j) * (toC w0 + z) =
      (-z / toC w0) ^ K := by
    rw [sub_mul, inv_mul_cancel₀ hden]
    have hstep : (toC w0)⁻¹ * (∑ j ∈ Finset.range K, (-z / toC w0) ^ j) * (toC w0 + z) =
        (∑ j ∈ Finset.range K, (-z / toC w0) ^ j) * ((toC w0 + z) / toC w0) := by
      field_simp [hw0C]
    rw [hstep, hgeom]
    ring
  exact (eq_div_iff hden).mpr hmul

/-! ### Exact rational logs for `n = 2..10` -/

private def L2 : ℚ := ((433217 : ℚ) / 625000)
private def L3 : ℚ := ((10986123 : ℚ) / 10000000)
private def L5 : ℚ := ((16094379 : ℚ) / 10000000)
private def L7 : ℚ := ((19459101 : ℚ) / 10000000)
private def L4 : ℚ := 2 * L2
private def L6 : ℚ := L2 + L3
private def L8 : ℚ := 3 * L2
private def L9 : ℚ := 2 * L3
private def L10 : ℚ := L2 + L5

private lemma log_2_approx : |Real.log 2 - (L2 : ℝ)| ≤ 1 / 10 ^ 7 := by
  have h := Real.log_two_near_10
  have h2 : |(287209 / 414355 : ℝ) - (L2 : ℝ)| ≤ 1 / 10 ^ 7 - 1 / 10 ^ 10 := by
    norm_num [L2]
  calc |Real.log 2 - (L2 : ℝ)|
      = |(Real.log 2 - 287209 / 414355) + (287209 / 414355 - (L2 : ℝ))| := by ring_nf
    _ ≤ |Real.log 2 - 287209 / 414355| + |287209 / 414355 - (L2 : ℝ)| := abs_add_le _ _
    _ ≤ 1 / 10 ^ 10 + (1 / 10 ^ 7 - 1 / 10 ^ 10) := add_le_add h h2
    _ = 1 / 10 ^ 7 := by ring

private lemma log_3_approx : |Real.log 3 - (L3 : ℝ)| ≤ 1 / 10 ^ 7 := by
  have h := Real.log_three_near_10
  have h2 : |(109861228867 / 100000000000 : ℝ) - (L3 : ℝ)| ≤ 1 / 10 ^ 7 - 1 / 10 ^ 10 := by
    norm_num [L3]
  calc |Real.log 3 - (L3 : ℝ)|
      = |(Real.log 3 - 109861228867 / 100000000000) + (109861228867 / 100000000000 - (L3 : ℝ))| := by ring_nf
    _ ≤ |Real.log 3 - 109861228867 / 100000000000| + |109861228867 / 100000000000 - (L3 : ℝ)| := abs_add_le _ _
    _ ≤ 1 / 10 ^ 10 + (1 / 10 ^ 7 - 1 / 10 ^ 10) := add_le_add h h2
    _ = 1 / 10 ^ 7 := by ring

private lemma log_5_approx : |Real.log 5 - (L5 : ℝ)| ≤ 1 / 10 ^ 7 := by
  have h := Real.log_five_near_10
  have h2 : |(160943791243 / 100000000000 : ℝ) - (L5 : ℝ)| ≤ 1 / 10 ^ 7 - 1 / 10 ^ 10 := by
    norm_num [L5]
  calc |Real.log 5 - (L5 : ℝ)|
      = |(Real.log 5 - 160943791243 / 100000000000) + (160943791243 / 100000000000 - (L5 : ℝ))| := by ring_nf
    _ ≤ |Real.log 5 - 160943791243 / 100000000000| + |160943791243 / 100000000000 - (L5 : ℝ)| := abs_add_le _ _
    _ ≤ 1 / 10 ^ 10 + (1 / 10 ^ 7 - 1 / 10 ^ 10) := add_le_add h h2
    _ = 1 / 10 ^ 7 := by ring

private lemma log_7_approx : |Real.log 7 - (L7 : ℝ)| ≤ 1 / 10 ^ 7 := by
  -- log 7 = 3 * log 2 + log (1 - 1/8)
  have h7 : Real.log 7 = 3 * Real.log 2 + Real.log (1 - (1 / 8 : ℝ)) := by
    have h8 : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]; ring
    rw [← h8, ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have hser := Real.abs_log_sub_add_sum_range_le (x := (1 / 8 : ℝ)) (by norm_num) 10
  have h2 := Real.log_two_near_10
  let s10 : ℝ := ∑ i ∈ Finset.range 10, ((1 / 8 : ℝ) ^ (i + 1) / ((i + 1 : ℕ) : ℝ))
  have hs10 : |Real.log (1 - (1 / 8 : ℝ)) + s10| ≤ (1 / 8 : ℝ) ^ 11 / (1 - 1 / 8) := by
    rw [add_comm]
    simpa [s10, abs_of_pos (show (0 : ℝ) < 1 / 8 by norm_num)] using hser
  have hnum : |3 * (287209 / 414355 : ℝ) - s10 - (L7 : ℝ)| ≤
      1 / 10 ^ 7 - 3 * (1 / 10 ^ 10) - (1 / 8 : ℝ) ^ 11 / (1 - 1 / 8) := by
    norm_num [s10, L7, Finset.sum_range_succ]
  rw [h7]
  have hdecomp : 3 * Real.log 2 + Real.log (1 - (1 / 8 : ℝ)) - (L7 : ℝ) =
      3 * (Real.log 2 - 287209 / 414355) + (Real.log (1 - (1 / 8 : ℝ)) + s10) +
      (3 * (287209 / 414355) - s10 - (L7 : ℝ)) := by ring
  rw [hdecomp]
  calc
    |3 * (Real.log 2 - 287209 / 414355) + (Real.log (1 - 1 / 8) + s10) +
        (3 * (287209 / 414355) - s10 - (L7 : ℝ))|
      ≤ |3 * (Real.log 2 - 287209 / 414355) + (Real.log (1 - 1 / 8) + s10)| +
          |3 * (287209 / 414355) - s10 - (L7 : ℝ)| := abs_add_le _ _
    _ ≤ |3 * (Real.log 2 - 287209 / 414355)| + |Real.log (1 - 1 / 8) + s10| +
          |3 * (287209 / 414355) - s10 - (L7 : ℝ)| := by
          gcongr; exact abs_add_le _ _
    _ = 3 * |Real.log 2 - 287209 / 414355| + |Real.log (1 - 1 / 8) + s10| +
          |3 * (287209 / 414355) - s10 - (L7 : ℝ)| := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    _ ≤ 3 * (1 / 10 ^ 10) + (1 / 8 : ℝ) ^ 11 / (1 - 1 / 8) +
          (1 / 10 ^ 7 - 3 * (1 / 10 ^ 10) - (1 / 8 : ℝ) ^ 11 / (1 - 1 / 8)) := by
          linarith
    _ = 1 / 10 ^ 7 := by ring

private lemma log_4_approx : |Real.log 4 - (L4 : ℝ)| ≤ 2 / 10 ^ 7 := by
  rw [Real.log_four_eq]
  simp only [L4, Rat.cast_mul, Rat.cast_ofNat]
  rw [show 2 * Real.log 2 - 2 * (L2 : ℝ) = 2 * (Real.log 2 - (L2 : ℝ)) by ring, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith [log_2_approx]

private lemma log_6_approx : |Real.log 6 - (L6 : ℝ)| ≤ 2 / 10 ^ 7 := by
  have h6 : Real.log 6 = Real.log 2 + Real.log 3 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  rw [h6]; simp only [L6, Rat.cast_add]
  calc |Real.log 2 + Real.log 3 - ((L2 : ℝ) + (L3 : ℝ))|
      = |(Real.log 2 - (L2 : ℝ)) + (Real.log 3 - (L3 : ℝ))| := by ring_nf
    _ ≤ |Real.log 2 - (L2 : ℝ)| + |Real.log 3 - (L3 : ℝ)| := abs_add_le _ _
    _ ≤ 2 / 10 ^ 7 := by linarith [log_2_approx, log_3_approx]

private lemma log_8_approx : |Real.log 8 - (L8 : ℝ)| ≤ 3 / 10 ^ 7 := by
  have h8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]; ring
  rw [h8]; simp only [L8, Rat.cast_mul, Rat.cast_ofNat]
  rw [show 3 * Real.log 2 - 3 * (L2 : ℝ) = 3 * (Real.log 2 - (L2 : ℝ)) by ring, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  linarith [log_2_approx]

private lemma log_9_approx : |Real.log 9 - (L9 : ℝ)| ≤ 2 / 10 ^ 7 := by
  have h9 : Real.log 9 = 2 * Real.log 3 := by
    rw [show (9 : ℝ) = 3 ^ (2 : ℕ) by norm_num, Real.log_pow]; ring
  rw [h9]; simp only [L9, Rat.cast_mul, Rat.cast_ofNat]
  rw [show 2 * Real.log 3 - 2 * (L3 : ℝ) = 2 * (Real.log 3 - (L3 : ℝ)) by ring, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith [log_3_approx]

private lemma log_10_approx : |Real.log 10 - (L10 : ℝ)| ≤ 2 / 10 ^ 7 := by
  rw [Real.log_ten_eq]; simp only [L10, Rat.cast_add]
  calc |Real.log 2 + Real.log 5 - ((L2 : ℝ) + (L5 : ℝ))|
      = |(Real.log 2 - (L2 : ℝ)) + (Real.log 5 - (L5 : ℝ))| := by ring_nf
    _ ≤ |Real.log 2 - (L2 : ℝ)| + |Real.log 5 - (L5 : ℝ)| := abs_add_le _ _
    _ ≤ 2 / 10 ^ 7 := by linarith [log_2_approx, log_5_approx]

/-! ### Prime power `p ^ (-c0)` certification via 6 squarings -/

private def c0Q : QC := ((5 : ℚ) / 6, (14 : ℚ))

private def qcTaylorExpAux (u : QC) : ℕ → ℕ → QC → QC → QC
  | 0, _, _, acc => acc
  | k + 1, m, term, acc =>
      qcTaylorExpAux u k (m + 1) (qcScale ((1 : ℚ) / (m + 1 : ℚ)) (qcMul term u)) (qcAdd acc term)

private def qcTaylorExp (u : QC) (K : ℕ) : QC := qcTaylorExpAux u K 0 (1, 0) (0, 0)

private lemma toC_qcTaylorExpAux (u : QC) (K m : ℕ) (term acc : QC) :
    toC (qcTaylorExpAux u K m term acc) =
      toC acc + toC term * ∑ j ∈ Finset.range K,
        (toC u) ^ j * ((m.factorial : ℕ) : ℂ) / (((m + j).factorial : ℕ) : ℂ) := by
  induction K generalizing m term acc with
  | zero => simp [qcTaylorExpAux]
  | succ k ih =>
    rw [qcTaylorExpAux, ih, toC_add, toC_scale, toC_mul, Finset.sum_range_succ']
    rw [mul_add]
    have h0 : toC term * ((toC u) ^ 0 * ((m.factorial : ℕ) : ℂ) / (((m + 0).factorial : ℕ) : ℂ)) =
        toC term := by
      have hm : ((m.factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
      simp only [pow_zero, one_mul, add_zero]
      rw [div_self hm, mul_one]
    rw [h0]
    have hsum :
        ((1 / (m + 1 : ℚ) : ℚ) : ℂ) * (toC term * toC u) *
          ∑ j ∈ Finset.range k, (toC u) ^ j * (((m + 1).factorial : ℕ) : ℂ) /
            (((m + 1 + j).factorial : ℕ) : ℂ) =
        toC term * ∑ j ∈ Finset.range k,
          (toC u) ^ (j + 1) * ((m.factorial : ℕ) : ℂ) /
            (((m + (j + 1)).factorial : ℕ) : ℂ) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hm1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
      rw [show m + (j + 1) = m + 1 + j by omega, Nat.factorial_succ m, pow_succ']
      push_cast
      field_simp [hm1]
    rw [hsum]
    ring

private lemma toC_qcTaylorExp (u : QC) (K : ℕ) :
    toC (qcTaylorExp u K) = ∑ j ∈ Finset.range K, (toC u) ^ j / (j.factorial : ℂ) := by
  rw [qcTaylorExp, toC_qcTaylorExpAux, toC_zero, toC_one, zero_add, one_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp

private def checkChain (Lp : ℚ) (ch : Fin 7 → QC) : Bool :=
  let u := qcScale (-Lp / 64) c0Q
  let t := qcTaylorExp u 10
  decide (qcNormSq (qcSub t (ch 0)) ≤ (1 / 10 ^ 7) ^ 2) &&
  decide (qcNormSq (qcSub (qcMul (ch 0) (ch 0)) (ch 1)) ≤ (1 / 10 ^ 7) ^ 2) &&
  decide (qcNormSq (qcSub (qcMul (ch 1) (ch 1)) (ch 2)) ≤ (1 / 10 ^ 7) ^ 2) &&
  decide (qcNormSq (qcSub (qcMul (ch 2) (ch 2)) (ch 3)) ≤ (1 / 10 ^ 7) ^ 2) &&
  decide (qcNormSq (qcSub (qcMul (ch 3) (ch 3)) (ch 4)) ≤ (1 / 10 ^ 7) ^ 2) &&
  decide (qcNormSq (qcSub (qcMul (ch 4) (ch 4)) (ch 5)) ≤ (1 / 10 ^ 7) ^ 2) &&
  decide (qcNormSq (qcSub (qcMul (ch 5) (ch 5)) (ch 6)) ≤ (1 / 10 ^ 7) ^ 2) &&
  decide (qcNormSq (ch 0) ≤ (101 / 100) ^ 2) &&
  decide (qcNormSq (ch 1) ≤ (101 / 100) ^ 2) &&
  decide (qcNormSq (ch 2) ≤ (101 / 100) ^ 2) &&
  decide (qcNormSq (ch 3) ≤ (101 / 100) ^ 2) &&
  decide (qcNormSq (ch 4) ≤ (101 / 100) ^ 2) &&
  decide (qcNormSq (ch 5) ≤ (101 / 100) ^ 2) &&
  decide (qcNormSq (ch 6) ≤ (101 / 100) ^ 2)

/-- Helper: `‖exp a - exp b‖ ≤ ‖a - b‖` whenever `a.re ≤ 0` and `b.re ≤ 0`. -/
private lemma norm_cexp_sub_le_of_re_nonpos {a b : ℂ} (ha : a.re ≤ 0) (hb : b.re ≤ 0) :
    ‖Complex.exp a - Complex.exp b‖ ≤ ‖a - b‖ := by
  have hconv : Convex ℝ {z : ℂ | z.re ≤ 0} := by
    intro x hx y hy s t hs ht _
    change (s • x + t • y).re ≤ 0
    simp only [Complex.real_smul, add_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    have hx' : x.re ≤ 0 := hx
    have hy' : y.re ≤ 0 := hy
    nlinarith
  have hbound : ∀ z ∈ {z : ℂ | z.re ≤ 0}, ‖deriv Complex.exp z‖ ≤ 1 := by
    intro z hz
    rw [Complex.deriv_exp, Complex.norm_exp]
    exact Real.exp_le_one_iff.mpr hz
  have hlip := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => (Complex.hasDerivAt_exp z).hasDerivWithinAt)
    (fun z hz => by simpa [Complex.deriv_exp] using hbound z hz) hb ha
  simpa using hlip

/-- Helper: one squaring error propagation step when `‖a‖ ≤ 1` and `‖r‖ ≤ 101/100`. -/
private lemma sq_err_step {a r r' : ℂ} {e : ℝ} (ha : ‖a‖ ≤ 1) (hr : ‖r‖ ≤ 101 / 100)
    (he : ‖a - r‖ ≤ e) (hround : ‖r * r - r'‖ ≤ 1 / 10 ^ 7) :
    ‖a * a - r'‖ ≤ (201 / 100) * e + 1 / 10 ^ 7 := by
  have h1 : a * a - r * r = (a + r) * (a - r) := by ring
  calc
    ‖a * a - r'‖ = ‖(a * a - r * r) + (r * r - r')‖ := by ring_nf
    _ ≤ ‖a * a - r * r‖ + ‖r * r - r'‖ := norm_add_le _ _
    _ = ‖a + r‖ * ‖a - r‖ + ‖r * r - r'‖ := by rw [h1, norm_mul]
    _ ≤ (‖a‖ + ‖r‖) * e + 1 / 10 ^ 7 := by
        have hadd : ‖a + r‖ ≤ ‖a‖ + ‖r‖ := norm_add_le _ _
        have hmul : ‖a + r‖ * ‖a - r‖ ≤ (‖a‖ + ‖r‖) * e :=
          mul_le_mul hadd he (norm_nonneg _) (by linarith [norm_nonneg a, norm_nonneg r])
        linarith
    _ ≤ (201 / 100) * e + 1 / 10 ^ 7 := by
        have he0 : 0 ≤ e := le_trans (norm_nonneg _) he
        nlinarith

/-- Generic prime power `p ^ (-c0)` certification via `checkChain`. -/
private lemma prime_cpow_approx (p : ℕ) (hp : 2 ≤ p) (Lp : ℚ) (ch : Fin 7 → QC)
    (hLp0 : 0 ≤ Lp) (hLp2 : Lp ≤ 2) (hlog : |Real.log p - (Lp : ℝ)| ≤ 1 / 10 ^ 7)
    (hchk : checkChain Lp ch = true) :
    ‖(p : ℂ) ^ (-(toC c0Q)) - toC (ch 6)‖ ≤ 3 / 10 ^ 5 := by
  simp only [checkChain, Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, hn0⟩, hn1⟩, hn2⟩, hn3⟩, hn4⟩, hn5⟩, _⟩
  let u_exact : ℂ := (((-(Real.log (p : ℝ) / 64)) : ℝ) : ℂ) * toC c0Q
  let uQ : QC := qcScale (-Lp / 64) c0Q
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hp_ne : (p : ℂ) ≠ 0 := by exact_mod_cast hp_pos.ne'
  have hc0_norm : ‖toC c0Q‖ ≤ 15 := by
    have : qcNormSq c0Q ≤ 15 * 15 := by norm_num [qcNormSq, c0Q]
    simpa using norm_toC_le_of_sq c0Q 15 (by norm_num) this
  have huQ_norm : ‖toC uQ‖ ≤ 1 / 2 := by
    rw [toC_scale, norm_mul]
    have h1 : ‖((-Lp / 64 : ℚ) : ℂ)‖ ≤ 2 / 64 := by
      have h0' : (0 : ℝ) ≤ (Lp : ℝ) := by exact_mod_cast hLp0
      have h2' : (Lp : ℝ) ≤ 2 := by exact_mod_cast hLp2
      have habs : |-(Lp : ℝ) / 64| ≤ 2 / 64 := by
        rw [abs_le]; constructor <;> linarith
      simpa [Complex.norm_real, abs_div, abs_neg] using habs
    nlinarith [norm_nonneg (toC c0Q)]
  -- Step 0: bound ‖exp u_exact - toC (ch 0)‖ ≤ 2 / 10^7
  have hre_exact : u_exact.re ≤ 0 := by
    have hlog0 : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
    have hc0re : (toC c0Q).re = 5 / 6 := by simp [c0Q, toC]
    have hc0im : (toC c0Q).im = 14 := by simp [c0Q, toC]
    have : u_exact.re = -(Real.log (p : ℝ) / 64) * (5 / 6) := by
      simp only [u_exact, mul_re, ofReal_re, ofReal_im, hc0re, hc0im]; ring
    rw [this]; nlinarith
  have hre_uQ : (toC uQ).re ≤ 0 := by
    have h0' : (0 : ℝ) ≤ (Lp : ℝ) := by exact_mod_cast hLp0
    have : (toC uQ).re = -((Lp : ℝ) / 64) * (5 / 6) := by
      simp [uQ, qcScale, c0Q, toC]; ring
    rw [this]; nlinarith
  have hu_diff : ‖u_exact - toC uQ‖ ≤ 15 / (64 * 10 ^ 7) := by
    have heq : u_exact - toC uQ = ((((Lp : ℝ) - Real.log p : ℝ) : ℂ) / 64) * toC c0Q := by
      simp only [u_exact, uQ, toC_scale]
      push_cast; ring
    rw [heq, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
    have h64 : ‖(64 : ℂ)‖ = 64 := by norm_num
    rw [h64]
    have hdiv : |Real.log p - (Lp : ℝ)| / 64 ≤ (1 / 10 ^ 7) / 64 :=
      div_le_div_of_nonneg_right hlog (by norm_num)
    calc
      (|Real.log p - (Lp : ℝ)| / 64) * ‖toC c0Q‖
        ≤ ((1 / 10 ^ 7) / 64) * 15 :=
          mul_le_mul hdiv hc0_norm (norm_nonneg _) (by positivity)
      _ = 15 / (64 * 10 ^ 7) := by ring
  have htay : ‖Complex.exp (toC uQ) - toC (qcTaylorExp uQ 10)‖ ≤ 1 / 10 ^ 8 := by
    rw [toC_qcTaylorExp]
    have hcond : ‖toC uQ‖ / ((10 : ℕ).succ : ℝ) ≤ 1 / 2 := by
      have : ‖toC uQ‖ ≤ 1 / 2 := huQ_norm
      norm_num; linarith
    have hb := Complex.exp_bound' (x := toC uQ) (n := 10) hcond
    have hpow : ‖toC uQ‖ ^ 10 ≤ (1 / 2 : ℝ) ^ 10 :=
      pow_le_pow_left₀ (norm_nonneg _) huQ_norm 10
    have hnum : (1 / 2 : ℝ) ^ 10 / (Nat.factorial 10 : ℝ) * 2 ≤ 1 / 10 ^ 8 := by
      norm_num [Nat.factorial]
    linarith [show ‖toC uQ‖ ^ 10 / (Nat.factorial 10 : ℝ) * 2 ≤ (1 / 2 : ℝ) ^ 10 / (Nat.factorial 10 : ℝ) * 2 by gcongr]
  have hr0 : ‖toC (qcTaylorExp uQ 10) - toC (ch 0)‖ ≤ 1 / 10 ^ 7 := by
    rw [← toC_sub]
    have hsq : qcNormSq (qcSub (qcTaylorExp uQ 10) (ch 0)) ≤ (1 / 10 ^ 7) * (1 / 10 ^ 7) := by
      simpa [sq] using h0
    have hle := norm_toC_le_of_sq _ (1 / 10 ^ 7) (by norm_num) hsq
    push_cast at hle; exact hle
  have he0 : ‖Complex.exp u_exact - toC (ch 0)‖ ≤ 2 / 10 ^ 7 := by
    have hexp_diff : ‖Complex.exp u_exact - Complex.exp (toC uQ)‖ ≤ 15 / (64 * 10 ^ 7) :=
      le_trans (norm_cexp_sub_le_of_re_nonpos hre_exact hre_uQ) hu_diff
    calc
      ‖Complex.exp u_exact - toC (ch 0)‖
        = ‖(Complex.exp u_exact - Complex.exp (toC uQ)) +
            (Complex.exp (toC uQ) - toC (qcTaylorExp uQ 10)) +
            (toC (qcTaylorExp uQ 10) - toC (ch 0))‖ := by ring_nf
      _ ≤ ‖Complex.exp u_exact - Complex.exp (toC uQ)‖ +
            ‖Complex.exp (toC uQ) - toC (qcTaylorExp uQ 10)‖ +
            ‖toC (qcTaylorExp uQ 10) - toC (ch 0)‖ := by
            grw [norm_add_le, norm_add_le]
      _ ≤ 15 / (64 * 10 ^ 7) + 1 / 10 ^ 8 + 1 / 10 ^ 7 := by linarith
      _ ≤ 2 / 10 ^ 7 := by norm_num
  -- Bound ‖exp u_exact‖ ≤ 1, hence all iterated squares have norm ≤ 1
  have ha0 : ‖Complex.exp u_exact‖ ≤ 1 := by
    rw [Complex.norm_exp]; exact Real.exp_le_one_iff.mpr hre_exact
  let a0 := Complex.exp u_exact
  let a1 := a0 * a0
  let a2 := a1 * a1
  let a3 := a2 * a2
  let a4 := a3 * a3
  let a5 := a4 * a4
  let a6 := a5 * a5
  have ha1 : ‖a1‖ ≤ 1 := by simp only [a1, norm_mul]; nlinarith [norm_nonneg a0]
  have ha2 : ‖a2‖ ≤ 1 := by simp only [a2, norm_mul]; nlinarith [norm_nonneg a1]
  have ha3 : ‖a3‖ ≤ 1 := by simp only [a3, norm_mul]; nlinarith [norm_nonneg a2]
  have ha4 : ‖a4‖ ≤ 1 := by simp only [a4, norm_mul]; nlinarith [norm_nonneg a3]
  have ha5 : ‖a5‖ ≤ 1 := by simp only [a5, norm_mul]; nlinarith [norm_nonneg a4]
  have hcn : ∀ (q : QC), qcNormSq q ≤ (101 / 100) ^ 2 → ‖toC q‖ ≤ 101 / 100 := fun q hq => by
    have hle := norm_toC_le_of_sq q (101 / 100) (by norm_num) (by simpa [sq] using hq)
    push_cast at hle; exact hle
  have hcr : ∀ (q1 q2 : QC), qcNormSq (qcSub (qcMul q1 q1) q2) ≤ (1 / 10 ^ 7) ^ 2 →
      ‖toC q1 * toC q1 - toC q2‖ ≤ 1 / 10 ^ 7 := fun q1 q2 hq => by
    rw [← toC_mul, ← toC_sub]
    have hle := norm_toC_le_of_sq _ (1 / 10 ^ 7) (by norm_num) (by simpa [sq] using hq)
    push_cast at hle; exact hle
  have he1 := sq_err_step ha0 (hcn _ hn0) he0 (hcr _ _ h1)
  have he2 := sq_err_step ha1 (hcn _ hn1) he1 (hcr _ _ h2)
  have he3 := sq_err_step ha2 (hcn _ hn2) he2 (hcr _ _ h3)
  have he4 := sq_err_step ha3 (hcn _ hn3) he3 (hcr _ _ h4)
  have he5 := sq_err_step ha4 (hcn _ hn4) he4 (hcr _ _ h5)
  have he6 := sq_err_step ha5 (hcn _ hn5) he5 (hcr _ _ h6)
  have ha6_eq : a6 = (p : ℂ) ^ (-(toC c0Q)) := by
    have hpow64 : a6 = a0 ^ 64 := by simp only [a6, a5, a4, a3, a2, a1]; ring
    rw [hpow64, Complex.cpow_def_of_ne_zero hp_ne, ← Complex.exp_nat_mul]
    congr 1
    have hlogC : Complex.log (p : ℂ) = (Real.log p : ℂ) := by
      rw [← Complex.ofReal_natCast, Complex.ofReal_log hp_pos.le]
    rw [hlogC]
    simp only [u_exact]
    push_cast
    ring
  rw [← ha6_eq]
  linarith

/-! ### Explicit rational data from Python certificate -/

private def chain2 : Fin 7 → QC := ![(((9796451 : ℚ) / 10000000), ((-299377 : ℚ) / 2000000)), (((9372979 : ℚ) / 10000000), ((-91651 : ℚ) / 312500)), (((7925123 : ℚ) / 10000000), ((-43983 : ℚ) / 80000)), (((651619 : ℚ) / 2000000), ((-8714267 : ℚ) / 10000000)), (((-6532327 : ℚ) / 10000000), ((-2839191 : ℚ) / 5000000)), (((1042727 : ℚ) / 10000000), ((741861 : ℚ) / 1000000)), (((-5394849 : ℚ) / 10000000), ((1547117 : ℚ) / 10000000))]
private def chain3 : Fin 7 → QC := ![(((9574667 : ℚ) / 10000000), ((-2346343 : ℚ) / 10000000)), (((2154223 : ℚ) / 2500000), ((-4493091 : ℚ) / 10000000)), (((675787 : ℚ) / 1250000), ((-120989 : ℚ) / 156250)), (((-153653 : ℚ) / 500000), ((-837251 : ℚ) / 1000000)), (((-6065523 : ℚ) / 10000000), ((1029169 : ℚ) / 2000000)), (((206217 : ℚ) / 2000000), ((-390153 : ℚ) / 625000)), (((-1895251 : ℚ) / 5000000), ((-1287299 : ℚ) / 10000000))]
private def chain5 : Fin 7 → QC := ![(((4595983 : ℚ) / 5000000), ((-844213 : ℚ) / 2500000)), (((7308911 : ℚ) / 10000000), ((-3103991 : ℚ) / 5000000)), (((744057 : ℚ) / 5000000), ((-4537359 : ℚ) / 5000000)), (((-4006801 : ℚ) / 5000000), ((-2700843 : ℚ) / 10000000)), (((2846163 : ℚ) / 5000000), ((541087 : ℚ) / 1250000)), (((1366497 : ℚ) / 10000000), ((492807 : ℚ) / 1000000)), (((-35029 : ℚ) / 156250), ((1346839 : ℚ) / 10000000))]
private def chain7 : Fin 7 → QC := ![(((8879767 : ℚ) / 10000000), ((-201299 : ℚ) / 500000)), (((250567 : ℚ) / 400000), ((-7149953 : ℚ) / 10000000)), (((-594097 : ℚ) / 5000000), ((-8957711 : ℚ) / 10000000)), (((-3941439 : ℚ) / 5000000), ((21287 : ℚ) / 100000)), (((144021 : ℚ) / 250000), ((-419507 : ℚ) / 1250000)), (((2192417 : ℚ) / 10000000), ((-193337 : ℚ) / 500000)), (((-1014499 : ℚ) / 10000000), ((-1695501 : ℚ) / 10000000))]

private def npow2 : QC := chain2 6
private def npow3 : QC := chain3 6
private def npow4 : QC := (((66777 : ℚ) / 250000), ((-166929 : ℚ) / 1000000))
private def npow5 : QC := chain5 6
private def npow6 : QC := (((28051 : ℚ) / 125000), ((2701 : ℚ) / 250000))
private def npow7 : QC := chain7 6
private def npow8 : QC := (((-4731 : ℚ) / 40000), ((6569 : ℚ) / 50000))
private def npow9 : QC := (((31777 : ℚ) / 250000), ((9759 : ℚ) / 100000))
private def npow10 : QC := (((25027 : ℚ) / 250000), ((-6709 : ℚ) / 62500))

private lemma pow2_approx : ‖(2 : ℂ) ^ (-(toC c0Q)) - toC npow2‖ ≤ 3 / 10 ^ 5 :=
  prime_cpow_approx 2 (by omega) L2 chain2 (by norm_num [L2]) (by norm_num [L2]) log_2_approx (by decide +kernel)

private lemma pow3_approx : ‖(3 : ℂ) ^ (-(toC c0Q)) - toC npow3‖ ≤ 3 / 10 ^ 5 :=
  prime_cpow_approx 3 (by omega) L3 chain3 (by norm_num [L3]) (by norm_num [L3]) log_3_approx (by decide +kernel)

private lemma pow5_approx : ‖(5 : ℂ) ^ (-(toC c0Q)) - toC npow5‖ ≤ 3 / 10 ^ 5 :=
  prime_cpow_approx 5 (by omega) L5 chain5 (by norm_num [L5]) (by norm_num [L5]) log_5_approx (by decide +kernel)

private lemma pow7_approx : ‖(7 : ℂ) ^ (-(toC c0Q)) - toC npow7‖ ≤ 3 / 10 ^ 5 :=
  prime_cpow_approx 7 (by omega) L7 chain7 (by norm_num [L7]) (by norm_num [L7]) log_7_approx (by decide +kernel)


/-!
## Block D: Polynomial approximation of `riemannZeta`, Banach fixed point, critical-line symmetry,
Maximum Modulus Principle, and final proof of `OMA.S_mo_375886.main`.
-/

private lemma toC_c0Q : toC c0Q = c0 := by
  simp [c0Q, c0, toC]

private lemma norm_nat_cpow_neg_c0_le_one (n : ℕ) (hn : 1 ≤ n) :
    ‖(n : ℂ) ^ (-c0)‖ ≤ 1 := by
  have hpos : (0 : ℝ) < (n : ℝ) := by positivity
  have hge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hpos]
  have hre : (-c0).re = -(5 / 6 : ℝ) := by simp [c0]
  rw [hre]
  exact Real.rpow_le_one_of_one_le_of_nonpos hge1 (by norm_num)

private lemma mul_cpow_approx {a b ra rb rc : ℂ} {ea eb : ℝ}
    (ha : ‖a‖ ≤ 1) (hrb : ‖rb‖ ≤ 101 / 100)
    (hea : ‖a - ra‖ ≤ ea) (heb : ‖b - rb‖ ≤ eb) (hrc : ‖ra * rb - rc‖ ≤ 1 / 10 ^ 6) :
    ‖a * b - rc‖ ≤ (101 / 100) * ea + eb + 1 / 10 ^ 6 := by
  have hdecomp : a * b - rc = a * (b - rb) + (a - ra) * rb + (ra * rb - rc) := by ring
  rw [hdecomp]
  have he1 : ‖a * (b - rb)‖ ≤ eb := by
    rw [norm_mul]
    calc ‖a‖ * ‖b - rb‖ ≤ 1 * eb := mul_le_mul ha heb (norm_nonneg _) (by norm_num)
      _ = eb := one_mul _
  have he2 : ‖(a - ra) * rb‖ ≤ (101 / 100) * ea := by
    rw [norm_mul]
    calc ‖a - ra‖ * ‖rb‖ ≤ ea * (101 / 100) :=
          mul_le_mul hea hrb (norm_nonneg _) (le_trans (norm_nonneg _) hea)
      _ = (101 / 100) * ea := mul_comm _ _
  calc
    ‖a * (b - rb) + (a - ra) * rb + (ra * rb - rc)‖
      ≤ ‖a * (b - rb)‖ + ‖(a - ra) * rb‖ + ‖ra * rb - rc‖ := by grw [norm_add_le, norm_add_le]
    _ ≤ eb + (101 / 100) * ea + 1 / 10 ^ 6 := by linarith
    _ = (101 / 100) * ea + eb + 1 / 10 ^ 6 := by ring

private lemma nat_mul_cpow (m k : ℕ) (s : ℂ) :
    (((m * k : ℕ) : ℂ)) ^ s = (m : ℂ) ^ s * (k : ℂ) ^ s := by
  have hm : (0 : ℝ) ≤ (m : ℝ) := by positivity
  have hk : (0 : ℝ) ≤ (k : ℝ) := by positivity
  rw [Nat.cast_mul]
  simpa using Complex.mul_cpow_ofReal_nonneg hm hk s

private lemma norm_toC_qc_le_101 (q : QC) (h : qcNormSq q ≤ (101 / 100) ^ 2) :
    ‖toC q‖ ≤ 101 / 100 := by
  have hle := norm_toC_le_of_sq q (101 / 100) (by norm_num) (by simpa [sq] using h)
  push_cast at hle; exact hle

private lemma norm_qc_mul_sub_le (q1 q2 q3 : QC)
    (h : qcNormSq (qcSub (qcMul q1 q2) q3) ≤ (1 / 10 ^ 6) ^ 2) :
    ‖toC q1 * toC q2 - toC q3‖ ≤ 1 / 10 ^ 6 := by
  rw [← toC_mul, ← toC_sub]
  have hle := norm_toC_le_of_sq _ (1 / 10 ^ 6) (by norm_num) (by simpa [sq] using h)
  push_cast at hle; exact hle

private lemma pow4_approx : ‖(4 : ℂ) ^ (-c0) - toC npow4‖ ≤ 7 / 10 ^ 5 := by
  have h4 : (4 : ℂ) ^ (-c0) = (2 : ℂ) ^ (-c0) * (2 : ℂ) ^ (-c0) := by
    simpa using nat_mul_cpow 2 2 (-c0)
  rw [h4]
  have h2 := pow2_approx; rw [toC_c0Q] at h2
  have hrb := norm_toC_qc_le_101 npow2 (by decide +kernel)
  have hrc := norm_qc_mul_sub_le npow2 npow2 npow4 (by decide +kernel)
  have h := mul_cpow_approx (norm_nat_cpow_neg_c0_le_one 2 (by omega)) hrb h2 h2 hrc
  linarith

private lemma pow6_approx : ‖(6 : ℂ) ^ (-c0) - toC npow6‖ ≤ 7 / 10 ^ 5 := by
  have h6 : (6 : ℂ) ^ (-c0) = (2 : ℂ) ^ (-c0) * (3 : ℂ) ^ (-c0) := by
    simpa using nat_mul_cpow 2 3 (-c0)
  rw [h6]
  have h2 := pow2_approx; have h3 := pow3_approx; rw [toC_c0Q] at h2 h3
  have hrb := norm_toC_qc_le_101 npow3 (by decide +kernel)
  have hrc := norm_qc_mul_sub_le npow2 npow3 npow6 (by decide +kernel)
  have h := mul_cpow_approx (norm_nat_cpow_neg_c0_le_one 2 (by omega)) hrb h2 h3 hrc
  linarith

private lemma pow8_approx : ‖(8 : ℂ) ^ (-c0) - toC npow8‖ ≤ 11 / 10 ^ 5 := by
  have h8 : (8 : ℂ) ^ (-c0) = (4 : ℂ) ^ (-c0) * (2 : ℂ) ^ (-c0) := by
    simpa using nat_mul_cpow 4 2 (-c0)
  rw [h8]
  have h4 := pow4_approx; have h2 := pow2_approx; rw [toC_c0Q] at h2
  have hrb := norm_toC_qc_le_101 npow2 (by decide +kernel)
  have hrc := norm_qc_mul_sub_le npow4 npow2 npow8 (by decide +kernel)
  have h := mul_cpow_approx (norm_nat_cpow_neg_c0_le_one 4 (by omega)) hrb h4 h2 hrc
  linarith

private lemma pow9_approx : ‖(9 : ℂ) ^ (-c0) - toC npow9‖ ≤ 7 / 10 ^ 5 := by
  have h9 : (9 : ℂ) ^ (-c0) = (3 : ℂ) ^ (-c0) * (3 : ℂ) ^ (-c0) := by
    simpa using nat_mul_cpow 3 3 (-c0)
  rw [h9]
  have h3 := pow3_approx; rw [toC_c0Q] at h3
  have hrb := norm_toC_qc_le_101 npow3 (by decide +kernel)
  have hrc := norm_qc_mul_sub_le npow3 npow3 npow9 (by decide +kernel)
  have h := mul_cpow_approx (norm_nat_cpow_neg_c0_le_one 3 (by omega)) hrb h3 h3 hrc
  linarith

private lemma pow10_approx : ‖(10 : ℂ) ^ (-c0) - toC npow10‖ ≤ 7 / 10 ^ 5 := by
  have h10 : (10 : ℂ) ^ (-c0) = (2 : ℂ) ^ (-c0) * (5 : ℂ) ^ (-c0) := by
    simpa using nat_mul_cpow 2 5 (-c0)
  rw [h10]
  have h2 := pow2_approx; have h5 := pow5_approx; rw [toC_c0Q] at h2 h5
  have hrb := norm_toC_qc_le_101 npow5 (by decide +kernel)
  have hrc := norm_qc_mul_sub_le npow2 npow5 npow10 (by decide +kernel)
  have h := mul_cpow_approx (norm_nat_cpow_neg_c0_le_one 2 (by omega)) hrb h2 h5 hrc
  linarith

/-- Generic term approximation for `n ^ (-(c0 + z))` with `2 ≤ n ≤ 10` and `‖z‖ ≤ r ≤ 14/10`. -/
private lemma term_cpow_approx (n : ℕ) (hn2 : 2 ≤ n) (hn10 : n ≤ 10) (Ln : ℚ) (npow : QC)
    (r M10 : ℝ) (hr0 : 0 ≤ r) (hr : r ≤ 14 / 10) (hM10 : (10 : ℝ) ^ r ≤ M10)
    (hLn0 : 0 ≤ Ln) (hLn24 : Ln ≤ 24 / 10)
    (hlog : |Real.log n - (Ln : ℝ)| ≤ 3 / 10 ^ 7)
    (hnpow : ‖(n : ℂ) ^ (-c0) - toC npow‖ ≤ 11 / 10 ^ 5)
    (hnpow_le : ‖toC npow‖ ≤ 101 / 100)
    {z : ℂ} (hz : ‖z‖ ≤ r) :
    ‖(n : ℂ) ^ (-(c0 + z)) - toC npow * evalPoly (expPolyList Ln 13) z‖ ≤
      (11 / 10 ^ 5) * M10 + (101 / 100) * (2 * M10 * (3 / 10 ^ 7 * r) +
        (24 / 10 * r) ^ 13 / (Nat.factorial 13 : ℝ) * 2) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
  have hne : (n : ℂ) ≠ 0 := by exact_mod_cast hnpos.ne'
  have hlogC : Complex.log (n : ℂ) = (Real.log n : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_log hnpos.le]
  let a : ℂ := -((Real.log n : ℂ)) * z
  let b : ℂ := -((Ln : ℂ)) * z
  have hsplit : (n : ℂ) ^ (-(c0 + z)) = (n : ℂ) ^ (-c0) * Complex.exp a := by
    rw [show -(c0 + z) = -c0 + (-z) by ring, Complex.cpow_add _ _ hne]
    congr 1
    rw [Complex.cpow_def_of_ne_zero hne, hlogC]
    congr 1; ring
  have hM10_pos : 0 ≤ M10 := le_trans (by positivity) hM10
  have hexp_a : ‖Complex.exp a‖ ≤ M10 := by
    rw [Complex.norm_exp]
    have hre_le : a.re ≤ r * Real.log n := by
      have hlog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
      have h1 : a.re ≤ ‖a‖ := Complex.re_le_norm a
      have h2 : ‖a‖ = Real.log (n : ℝ) * ‖z‖ := by
        simp only [a, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hlog0]
      nlinarith
    have h3 : Real.exp a.re ≤ (n : ℝ) ^ r := by
      calc Real.exp a.re ≤ Real.exp (r * Real.log n) := Real.exp_le_exp.mpr hre_le
        _ = Real.exp (Real.log n * r) := by ring_nf
        _ = (n : ℝ) ^ r := (Real.rpow_def_of_pos hnpos r).symm
    have h4 : (n : ℝ) ^ r ≤ (10 : ℝ) ^ r :=
      Real.rpow_le_rpow hnpos.le (by exact_mod_cast hn10) hr0
    linarith
  have hdiff_ab : ‖Complex.exp a - Complex.exp b‖ ≤ 2 * M10 * (3 / 10 ^ 7 * r) := by
    have hfac : Complex.exp a - Complex.exp b = Complex.exp a * (1 - Complex.exp (b - a)) := by
      rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; ring
    have hd : ‖b - a‖ ≤ 3 / 10 ^ 7 * r := by
      have heq : b - a = (((Real.log n - (Ln : ℝ)) : ℝ) : ℂ) * z := by
        simp only [a, b]; push_cast; ring
      rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul hlog hz (norm_nonneg _) (by positivity)
    have hd1 : ‖b - a‖ ≤ 1 := by linarith
    have hexp1 : ‖Complex.exp (b - a) - 1‖ ≤ 2 * ‖b - a‖ := by
      have hb := Complex.exp_bound hd1 (n := 1) (by omega)
      simp only [Finset.sum_range_one, pow_zero, Nat.factorial, Nat.cast_one, div_one,
        pow_one, Nat.succ_eq_add_one, zero_add, Nat.reduceAdd, mul_one, inv_one, Nat.cast_ofNat] at hb
      linarith
    rw [hfac, norm_mul, norm_sub_rev]
    calc
      ‖Complex.exp a‖ * ‖Complex.exp (b - a) - 1‖
        ≤ M10 * (2 * (3 / 10 ^ 7 * r)) :=
          mul_le_mul hexp_a (by linarith) (norm_nonneg _) hM10_pos
      _ = 2 * M10 * (3 / 10 ^ 7 * r) := by ring
  have htay : ‖Complex.exp b - evalPoly (expPolyList Ln 13) z‖ ≤
      (24 / 10 * r) ^ 13 / (Nat.factorial 13 : ℝ) * 2 := by
    rw [evalPoly_expPolyList]
    have hb_norm : ‖b‖ ≤ 24 / 10 * r := by
      have hLn0' : (0 : ℝ) ≤ (Ln : ℝ) := by exact_mod_cast hLn0
      have hLn24' : (Ln : ℝ) ≤ 24 / 10 := by
        have h : ((Ln : ℚ) : ℝ) ≤ ((24 / 10 : ℚ) : ℝ) := Rat.cast_le.mpr hLn24
        push_cast at h; exact h
      have heq : ‖b‖ = (Ln : ℝ) * ‖z‖ := by
        simp only [b, norm_mul, norm_neg, Complex.norm_ratCast, abs_of_nonneg hLn0']
      rw [heq]
      exact mul_le_mul hLn24' hz (norm_nonneg _) (by norm_num)
    have hcond : ‖b‖ / ((13 : ℕ).succ : ℝ) ≤ 1 / 2 := by
      have : ‖b‖ ≤ 24 / 10 * (14 / 10) := by nlinarith
      norm_num; linarith
    have hbound := Complex.exp_bound' (x := b) (n := 13) hcond
    have hpow : ‖b‖ ^ 13 ≤ (24 / 10 * r) ^ 13 :=
      pow_le_pow_left₀ (norm_nonneg _) hb_norm 13
    have hdiv : ‖b‖ ^ 13 / (Nat.factorial 13 : ℝ) * 2 ≤
        (24 / 10 * r) ^ 13 / (Nat.factorial 13 : ℝ) * 2 := by gcongr
    exact le_trans hbound hdiv
  rw [hsplit]
  have hdecomp : (n : ℂ) ^ (-c0) * Complex.exp a - toC npow * evalPoly (expPolyList Ln 13) z =
      ((n : ℂ) ^ (-c0) - toC npow) * Complex.exp a +
      toC npow * ((Complex.exp a - Complex.exp b) + (Complex.exp b - evalPoly (expPolyList Ln 13) z)) := by
    ring
  rw [hdecomp]
  calc
    ‖((n : ℂ) ^ (-c0) - toC npow) * Complex.exp a +
        toC npow * ((Complex.exp a - Complex.exp b) + (Complex.exp b - evalPoly (expPolyList Ln 13) z))‖
      ≤ ‖((n : ℂ) ^ (-c0) - toC npow) * Complex.exp a‖ +
          ‖toC npow * ((Complex.exp a - Complex.exp b) + (Complex.exp b - evalPoly (expPolyList Ln 13) z))‖ :=
        norm_add_le _ _
    _ = ‖(n : ℂ) ^ (-c0) - toC npow‖ * ‖Complex.exp a‖ +
          ‖toC npow‖ * ‖(Complex.exp a - Complex.exp b) + (Complex.exp b - evalPoly (expPolyList Ln 13) z)‖ := by
        rw [norm_mul, norm_mul]
    _ ≤ (11 / 10 ^ 5) * M10 +
          (101 / 100) * (2 * M10 * (3 / 10 ^ 7 * r) + (24 / 10 * r) ^ 13 / (Nat.factorial 13 : ℝ) * 2) := by
        refine add_le_add (mul_le_mul hnpow hexp_a (norm_nonneg _) (by positivity)) ?_
        refine mul_le_mul hnpow_le ?_ (norm_nonneg _) (by norm_num)
        exact le_trans (norm_add_le _ _) (add_le_add hdiff_ab htay)

/-! ### Full polynomial `P_exact`, `P_round`, `h2Q`, and rational `decide +kernel` checks -/

private def P_sum9 : List QC :=
  polyAdd [(1, 0)]
  (polyAdd (polyMapMul npow2 (expPolyList L2 13))
  (polyAdd (polyMapMul npow3 (expPolyList L3 13))
  (polyAdd (polyMapMul npow4 (expPolyList L4 13))
  (polyAdd (polyMapMul npow5 (expPolyList L5 13))
  (polyAdd (polyMapMul npow6 (expPolyList L6 13))
  (polyAdd (polyMapMul npow7 (expPolyList L7 13))
  (polyAdd (polyMapMul npow8 (expPolyList L8 13))
           (polyMapMul npow9 (expPolyList L9 13)))))))))

private def tenPoly : List QC := polyMapMul npow10 (expPolyList L10 13)

private def c0m1Q : QC := qcSub c0Q (1, 0)

private def F_poly : List QC :=
  let g := polyMapMul (10, 0) (geomPolyList c0m1Q 13)
  let p_half : List QC := [((1 : ℚ) / 2, 0)]
  let p_lin : List QC := [qcScale (1 / 120) c0Q, (1 / 120, 0)]
  let pw : List QC := [c0Q, (1, 0)]
  let pw1 : List QC := [qcAdd c0Q (1, 0), (1, 0)]
  let pw2 : List QC := [qcAdd c0Q (2, 0), (1, 0)]
  let pw3 : List QC := polyMul (polyMul pw pw1) pw2
  let p_cub : List QC := polyMapMul (-1 / 720000, 0) pw3
  polyAdd g (polyAdd p_half (polyAdd p_lin p_cub))

private def prod10 : List QC := polyMul tenPoly F_poly
private def P_exact : List QC := polyAdd P_sum9 (prod10.take 13)

private def P_round : List QC :=
  [(((60619 : ℚ) / 250000), ((-49157 : ℚ) / 1000000)),
   (((5803 : ℚ) / 10000), ((25129 : ℚ) / 200000)),
   (((-55553 : ℚ) / 250000), ((-4743 : ℚ) / 50000)),
   (((55339 : ℚ) / 1000000), ((20369 : ℚ) / 500000)),
   (((-1917 : ℚ) / 200000), ((-12103 : ℚ) / 1000000)),
   (((43 : ℚ) / 40000), ((2719 : ℚ) / 1000000)),
   (((-1 : ℚ) / 31250), ((-121 : ℚ) / 250000)),
   (((-9 : ℚ) / 500000), ((7 : ℚ) / 100000)),
   (((1 : ℚ) / 200000), ((-1 : ℚ) / 125000)),
   (((-1 : ℚ) / 1000000), ((1 : ℚ) / 1000000)),
   ((0 : ℚ), (0 : ℚ)), ((0 : ℚ), (0 : ℚ)), ((0 : ℚ), (0 : ℚ))]

private def b_tail : List ℚ :=
  [((1 : ℚ) / 2500000), ((1 : ℚ) / 10000000), ((1 : ℚ) / 10000000), ((1 : ℚ) / 10000000),
   ((1 : ℚ) / 10000000), ((1 : ℚ) / 10000000), ((1 : ℚ) / 10000000), ((1 : ℚ) / 10000000),
   ((1 : ℚ) / 10000000), ((1 : ℚ) / 10000000), ((1 : ℚ) / 10000000), ((1 : ℚ) / 10000000)]

private def rho0Q : QC := ((1 : ℚ) / 2, (14134725 : ℚ) / 1000000)
private noncomputable def rho0 : ℂ := toC rho0Q

private def h2Q : List QC :=
  [(((1428 : ℚ) / 1000), ((-266 : ℚ) / 1000)),
   (((566 : ℚ) / 1000), ((11 : ℚ) / 1000)),
   (((63 : ℚ) / 1000), ((9 : ℚ) / 1000))]

private def diffPoly : List QC :=
  polySub (polyMul P_round h2Q) [qcSub c0Q rho0Q, (1, 0)]

private def b_diff : List ℚ :=
  [((1 : ℚ) / 6250), ((1 : ℚ) / 6250), ((17 : ℚ) / 50000), ((73 : ℚ) / 100000),
   ((127 : ℚ) / 100000), ((31 : ℚ) / 100000), ((1 : ℚ) / 10000), ((3 : ℚ) / 100000),
   ((1 : ℚ) / 100000), ((1 : ℚ) / 100000), ((1 : ℚ) / 100000), ((1 : ℚ) / 100000),
   (0 : ℚ), (0 : ℚ), (0 : ℚ)]

private lemma check_P_round :
    checkBounds (polySub P_exact P_round) (List.replicate 13 ((1 : ℚ) / 10 ^ 5)) = true := by
  decide +kernel

private lemma check_prod10_tail : checkBounds (prod10.drop 13) b_tail = true := by
  decide +kernel

private lemma check_diffPoly : checkBounds diffPoly b_diff = true := by
  decide +kernel

private lemma prod10_take_len : (prod10.take 13).length = 13 := by
  decide +kernel

private lemma evalPoly_F_poly (z : ℂ) :
    evalPoly F_poly z =
      10 * evalPoly (geomPolyList c0m1Q 13) z + 1 / 2 + (c0 + z) / 120 -
      (c0 + z) * (c0 + z + 1) * (c0 + z + 2) / 720000 := by
  simp only [F_poly, evalPoly_add, evalPoly_mapMul, evalPoly_mul, evalPoly, toC_scale, toC_add,
    toC_c0Q]
  simp only [toC, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero, Rat.cast_div, Rat.cast_neg]
  ring

private lemma rpow_ten_small : (10 : ℝ) ^ (42 / 100 : ℝ) ≤ 32 / 10 := by
  have h1 : (10 : ℝ) ^ (42 / 100 : ℝ) ≤ (10 : ℝ) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have h2 : (10 : ℝ) ^ (1 / 2 : ℝ) ≤ 32 / 10 := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  linarith

private lemma rpow_ten_large : (10 : ℝ) ^ (14 / 10 : ℝ) ≤ 32 := by
  have h1 : (10 : ℝ) ^ (14 / 10 : ℝ) ≤ (10 : ℝ) ^ (3 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have h2 : (10 : ℝ) ^ (3 / 2 : ℝ) ≤ 32 := by
    have hpow : ((10 : ℝ) ^ (3 / 2 : ℝ)) ^ (2 : ℕ) ≤ (32 : ℝ) ^ (2 : ℕ) := by
      rw [← Real.rpow_natCast ((10 : ℝ) ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul (by norm_num)]
      norm_num
    nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 10) (3 / 2 : ℝ)]
  linarith

private lemma rpow_nine_two_fifths : (24 / 10 : ℝ) ≤ (9 : ℝ) ^ (2 / 5 : ℝ) := by
  have h5 : ((24 / 10 : ℝ) ^ (5 : ℕ)) ≤ ((9 : ℝ) ^ (2 / 5 : ℝ)) ^ (5 : ℕ) := by
    rw [← Real.rpow_natCast ((9 : ℝ) ^ (2 / 5 : ℝ)) 5, ← Real.rpow_mul (by norm_num)]
    norm_num
  by_contra hlt
  push Not at hlt
  have hstrict : ((9 : ℝ) ^ (2 / 5 : ℝ)) ^ (5 : ℕ) < (24 / 10 : ℝ) ^ (5 : ℕ) :=
    pow_lt_pow_left₀ hlt (Real.rpow_nonneg (by norm_num) _) (by norm_num)
  linarith

/-- Unified bound on `‖riemannZeta (c0 + z) - evalPoly P_round z‖` given radius `r`, `M10 ≥ 10^r`,
and Euler-Maclaurin remainder bound `E_rem`. -/
private lemma zeta_sub_P_round_le {z : ℂ} {r : ℚ} {M10 E_term E_rem : ℝ}
    (hr0 : 0 ≤ r) (hr : (r : ℝ) ≤ 14 / 10) (hz : ‖z‖ ≤ (r : ℝ))
    (hU : c0 + z ∈ U_em)
    (hM10 : (10 : ℝ) ^ (r : ℝ) ≤ M10)
    (hEterm : (11 / 10 ^ 5) * M10 + (101 / 100) * (2 * M10 * (3 / 10 ^ 7 * (r : ℝ)) +
        (24 / 10 * (r : ℝ)) ^ 13 / (Nat.factorial 13 : ℝ) * 2) ≤ E_term)
    (hErem : ‖(c0 + z) * (c0 + z + 1) * (c0 + z + 2) * (c0 + z + 3) *
        (∑' k : ℕ, em4Term (10 + k) (c0 + z))‖ ≤ E_rem) :
    ‖riemannZeta (c0 + z) - evalPoly P_round z‖ ≤
      8 * E_term + 2 * E_term + (M10 + E_term) * (1 / 10 ^ 10) +
      (r : ℝ) ^ 13 * (evalBounds b_tail r : ℝ) +
      (evalBounds (List.replicate 13 ((1 : ℚ) / 10 ^ 5)) r : ℝ) + E_rem := by
  have hr0R : (0 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr0
  have hEterm0 : 0 ≤ E_term := by
    have hM10_0 : 0 ≤ M10 := le_trans (by positivity) hM10
    have : 0 ≤ (11 / 10 ^ 5) * M10 + (101 / 100) * (2 * M10 * (3 / 10 ^ 7 * (r : ℝ)) +
        (24 / 10 * (r : ℝ)) ^ 13 / (Nat.factorial 13 : ℝ) * 2) := by positivity
    linarith
  -- Apply Euler-Maclaurin k = 4, M = 10
  have hem := riemannZeta_eq_em4 10 (by omega) hU
  set w : ℂ := c0 + z
  -- Rewrite the M = 10 boundary terms as 10 ^ (-w) * F_exact
  let F_exact : ℂ := 10 / (w - 1) + 1 / 2 + w / 120 - w * (w + 1) * (w + 2) / 720000
  have h10_ne : (10 : ℂ) ≠ 0 := by norm_num
  have h10_terms :
      (10 : ℂ) ^ (1 - w) / (w - 1) + ((1 : ℂ) / 2) * (10 : ℂ) ^ (-w) +
        (w / 12) * (10 : ℂ) ^ (-w - 1) - (w * (w + 1) * (w + 2) / 720) * (10 : ℂ) ^ (-w - 3) =
      (10 : ℂ) ^ (-w) * F_exact := by
    have h1 : (10 : ℂ) ^ (1 - w) = 10 * (10 : ℂ) ^ (-w) := by
      rw [show 1 - w = 1 + (-w) by ring, Complex.cpow_add _ _ h10_ne, Complex.cpow_one]
    have h2 : (10 : ℂ) ^ (-w - 1) = (10 : ℂ) ^ (-w) / 10 := by
      rw [show -w - 1 = (-w) + (-1) by ring, Complex.cpow_add _ _ h10_ne, Complex.cpow_neg_one, div_eq_mul_inv]
    have h3 : (10 : ℂ) ^ (-w - 3) = (10 : ℂ) ^ (-w) / 1000 := by
      rw [show -w - 3 = (-w) + (-3) by ring, Complex.cpow_add _ _ h10_ne]
      have h10m3 : (10 : ℂ) ^ (-3 : ℂ) = 1 / 1000 := by
        rw [Complex.cpow_neg, show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
        norm_num
      rw [h10m3]
      ring
    rw [h1, h2, h3]
    simp only [F_exact]
    ring
  -- Term bounds for n = 2..10
  have ht2 : ‖(2 : ℂ) ^ (-w) - toC npow2 * evalPoly (expPolyList L2 13) z‖ ≤ E_term :=
    le_trans (term_cpow_approx 2 (by omega) (by omega) L2 npow2 r M10 hr0R hr hM10
      (by norm_num [L2]) (by norm_num [L2]) (by linarith [log_2_approx])
      (by have := pow2_approx; rw [toC_c0Q] at this; linarith)
      (norm_toC_qc_le_101 npow2 (by decide +kernel)) hz) hEterm
  have ht3 : ‖(3 : ℂ) ^ (-w) - toC npow3 * evalPoly (expPolyList L3 13) z‖ ≤ E_term :=
    le_trans (term_cpow_approx 3 (by omega) (by omega) L3 npow3 r M10 hr0R hr hM10
      (by norm_num [L3]) (by norm_num [L3]) (by linarith [log_3_approx])
      (by have := pow3_approx; rw [toC_c0Q] at this; linarith)
      (norm_toC_qc_le_101 npow3 (by decide +kernel)) hz) hEterm
  have ht4 : ‖(4 : ℂ) ^ (-w) - toC npow4 * evalPoly (expPolyList L4 13) z‖ ≤ E_term :=
    le_trans (term_cpow_approx 4 (by omega) (by omega) L4 npow4 r M10 hr0R hr hM10
      (by norm_num [L4, L2]) (by norm_num [L4, L2]) (by linarith [log_4_approx])
      (by linarith [pow4_approx])
      (norm_toC_qc_le_101 npow4 (by decide +kernel)) hz) hEterm
  have ht5 : ‖(5 : ℂ) ^ (-w) - toC npow5 * evalPoly (expPolyList L5 13) z‖ ≤ E_term :=
    le_trans (term_cpow_approx 5 (by omega) (by omega) L5 npow5 r M10 hr0R hr hM10
      (by norm_num [L5]) (by norm_num [L5]) (by linarith [log_5_approx])
      (by have := pow5_approx; rw [toC_c0Q] at this; linarith)
      (norm_toC_qc_le_101 npow5 (by decide +kernel)) hz) hEterm
  have ht6 : ‖(6 : ℂ) ^ (-w) - toC npow6 * evalPoly (expPolyList L6 13) z‖ ≤ E_term :=
    le_trans (term_cpow_approx 6 (by omega) (by omega) L6 npow6 r M10 hr0R hr hM10
      (by norm_num [L6, L2, L3]) (by norm_num [L6, L2, L3]) (by linarith [log_6_approx])
      (by linarith [pow6_approx])
      (norm_toC_qc_le_101 npow6 (by decide +kernel)) hz) hEterm
  have ht7 : ‖(7 : ℂ) ^ (-w) - toC npow7 * evalPoly (expPolyList L7 13) z‖ ≤ E_term :=
    le_trans (term_cpow_approx 7 (by omega) (by omega) L7 npow7 r M10 hr0R hr hM10
      (by norm_num [L7]) (by norm_num [L7]) (by linarith [log_7_approx])
      (by have := pow7_approx; rw [toC_c0Q] at this; linarith)
      (norm_toC_qc_le_101 npow7 (by decide +kernel)) hz) hEterm
  have ht8 : ‖(8 : ℂ) ^ (-w) - toC npow8 * evalPoly (expPolyList L8 13) z‖ ≤ E_term :=
    le_trans (term_cpow_approx 8 (by omega) (by omega) L8 npow8 r M10 hr0R hr hM10
      (by norm_num [L8, L2]) (by norm_num [L8, L2]) (by linarith [log_8_approx])
      (by linarith [pow8_approx])
      (norm_toC_qc_le_101 npow8 (by decide +kernel)) hz) hEterm
  have ht9 : ‖(9 : ℂ) ^ (-w) - toC npow9 * evalPoly (expPolyList L9 13) z‖ ≤ E_term :=
    le_trans (term_cpow_approx 9 (by omega) (by omega) L9 npow9 r M10 hr0R hr hM10
      (by norm_num [L9, L3]) (by norm_num [L9, L3]) (by linarith [log_9_approx])
      (by linarith [pow9_approx])
      (norm_toC_qc_le_101 npow9 (by decide +kernel)) hz) hEterm
  have ht10 : ‖(10 : ℂ) ^ (-w) - evalPoly tenPoly z‖ ≤ E_term := by
    rw [tenPoly, evalPoly_mapMul]
    exact le_trans (term_cpow_approx 10 (by omega) (by omega) L10 npow10 r M10 hr0R hr hM10
      (by norm_num [L10, L2, L5]) (by norm_num [L10, L2, L5]) (by linarith [log_10_approx])
      (by linarith [pow10_approx])
      (norm_toC_qc_le_101 npow10 (by decide +kernel)) hz) hEterm
  -- Sum n = 1..9 difference
  have hsum9_diff : ‖(∑ n ∈ Finset.Ico (1 : ℕ) 10, (n : ℂ) ^ (-w)) - evalPoly P_sum9 z‖ ≤ 8 * E_term := by
    have hIco : ∑ n ∈ Finset.Ico (1 : ℕ) 10, (n : ℂ) ^ (-w) =
        1 + (2 : ℂ) ^ (-w) + (3 : ℂ) ^ (-w) + (4 : ℂ) ^ (-w) + (5 : ℂ) ^ (-w) +
        (6 : ℂ) ^ (-w) + (7 : ℂ) ^ (-w) + (8 : ℂ) ^ (-w) + (9 : ℂ) ^ (-w) := by
      have hset : Finset.Ico (1 : ℕ) 10 = {1, 2, 3, 4, 5, 6, 7, 8, 9} := by decide
      rw [hset]; simp [Finset.sum_insert, Finset.sum_singleton]; ring
    have hev9 : evalPoly P_sum9 z =
        1 + toC npow2 * evalPoly (expPolyList L2 13) z +
            toC npow3 * evalPoly (expPolyList L3 13) z +
            toC npow4 * evalPoly (expPolyList L4 13) z +
            toC npow5 * evalPoly (expPolyList L5 13) z +
            toC npow6 * evalPoly (expPolyList L6 13) z +
            toC npow7 * evalPoly (expPolyList L7 13) z +
            toC npow8 * evalPoly (expPolyList L8 13) z +
            toC npow9 * evalPoly (expPolyList L9 13) z := by
      simp only [P_sum9, evalPoly_add, evalPoly_mapMul, evalPoly, toC_one, mul_zero, add_zero]
      ring
    rw [hIco, hev9]
    have hrearr :
        (1 + (2 : ℂ) ^ (-w) + (3 : ℂ) ^ (-w) + (4 : ℂ) ^ (-w) + (5 : ℂ) ^ (-w) +
          (6 : ℂ) ^ (-w) + (7 : ℂ) ^ (-w) + (8 : ℂ) ^ (-w) + (9 : ℂ) ^ (-w)) -
        (1 + toC npow2 * evalPoly (expPolyList L2 13) z +
          toC npow3 * evalPoly (expPolyList L3 13) z +
          toC npow4 * evalPoly (expPolyList L4 13) z +
          toC npow5 * evalPoly (expPolyList L5 13) z +
          toC npow6 * evalPoly (expPolyList L6 13) z +
          toC npow7 * evalPoly (expPolyList L7 13) z +
          toC npow8 * evalPoly (expPolyList L8 13) z +
          toC npow9 * evalPoly (expPolyList L9 13) z) =
        ((2 : ℂ) ^ (-w) - toC npow2 * evalPoly (expPolyList L2 13) z) +
        ((3 : ℂ) ^ (-w) - toC npow3 * evalPoly (expPolyList L3 13) z) +
        ((4 : ℂ) ^ (-w) - toC npow4 * evalPoly (expPolyList L4 13) z) +
        ((5 : ℂ) ^ (-w) - toC npow5 * evalPoly (expPolyList L5 13) z) +
        ((6 : ℂ) ^ (-w) - toC npow6 * evalPoly (expPolyList L6 13) z) +
        ((7 : ℂ) ^ (-w) - toC npow7 * evalPoly (expPolyList L7 13) z) +
        ((8 : ℂ) ^ (-w) - toC npow8 * evalPoly (expPolyList L8 13) z) +
        ((9 : ℂ) ^ (-w) - toC npow9 * evalPoly (expPolyList L9 13) z) := by ring
    rw [hrearr]
    grw [norm_add_le, norm_add_le, norm_add_le, norm_add_le, norm_add_le, norm_add_le, norm_add_le]
    linarith
  -- Bound ‖F_exact - evalPoly F_poly z‖ ≤ 1 / 10^10 and ‖F_exact‖ ≤ 2
  have hc0m1_norm : (14 : ℝ) ≤ ‖toC c0m1Q‖ := by
    have hsq : (14 : ℚ) * 14 ≤ qcNormSq c0m1Q := by decide +kernel
    simpa using norm_toC_ge_of_sq c0m1Q 14 hsq
  have hw_m1_eq : toC c0m1Q + z = w - 1 := by
    simp only [c0m1Q, toC_sub, toC_c0Q, toC_one, w]; ring
  have hw_m1_ge : (12 : ℝ) ≤ ‖w - 1‖ := by
    have htri : ‖toC c0m1Q‖ ≤ ‖toC c0m1Q + z‖ + ‖z‖ := by
      have := norm_sub_le (toC c0m1Q + z) z
      simpa using this
    rw [hw_m1_eq] at htri
    linarith
  have hw_m1_ne : w - 1 ≠ 0 := by intro h; rw [h, norm_zero] at hw_m1_ge; linarith
  have hF_diff : ‖F_exact - evalPoly F_poly z‖ ≤ 1 / 10 ^ 10 := by
    rw [evalPoly_F_poly]
    have hsub : F_exact - (10 * evalPoly (geomPolyList c0m1Q 13) z + 1 / 2 + (c0 + z) / 120 -
        (c0 + z) * (c0 + z + 1) * (c0 + z + 2) / 720000) =
        10 * ((toC c0m1Q + z)⁻¹ - evalPoly (geomPolyList c0m1Q 13) z) := by
      simp only [F_exact, hw_m1_eq, w, div_eq_mul_inv]; ring
    rw [hsub, geom_identity c0m1Q (by decide +kernel) 13 z (by rw [hw_m1_eq]; exact hw_m1_ne),
        norm_mul, norm_div, norm_pow, norm_div, norm_neg, hw_m1_eq]
    have h10 : ‖(10 : ℂ)‖ = 10 := by norm_num
    rw [h10]
    have hrat : ‖z‖ / ‖toC c0m1Q‖ ≤ 1 / 10 := by
      calc ‖z‖ / ‖toC c0m1Q‖ ≤ (14 / 10) / 14 :=
            div_le_div₀ (by norm_num) (le_trans hz hr) (by norm_num) hc0m1_norm
        _ = 1 / 10 := by norm_num
    have hpow : (‖z‖ / ‖toC c0m1Q‖) ^ 13 ≤ (1 / 10 : ℝ) ^ 13 :=
      pow_le_pow_left₀ (by positivity) hrat 13
    have hdiv : (‖z‖ / ‖toC c0m1Q‖) ^ 13 / ‖w - 1‖ ≤ (1 / 10 : ℝ) ^ 13 / 12 :=
      div_le_div₀ (by positivity) hpow (by norm_num) hw_m1_ge
    calc
      10 * ((‖z‖ / ‖toC c0m1Q‖) ^ 13 / ‖w - 1‖)
        ≤ 10 * ((1 / 10 : ℝ) ^ 13 / 12) := by linarith
      _ ≤ 1 / 10 ^ 10 := by norm_num
  have hF_norm : ‖F_exact‖ ≤ 2 := by
    have hc0_le : ‖c0‖ ≤ 141 / 10 := by
      rw [← toC_c0Q]
      have hsq : qcNormSq c0Q ≤ (141 / 10) * (141 / 10) := by decide +kernel
      have hle := norm_toC_le_of_sq c0Q (141 / 10) (by norm_num) hsq
      push_cast at hle; exact hle
    have hw_le : ‖w‖ ≤ 16 := by
      calc ‖c0 + z‖ ≤ ‖c0‖ + ‖z‖ := norm_add_le _ _
        _ ≤ 16 := by linarith
    have hw1_le : ‖w + 1‖ ≤ 17 := by
      calc ‖w + 1‖ ≤ ‖w‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
        _ ≤ 17 := by simp; linarith
    have hw2_le : ‖w + 2‖ ≤ 18 := by
      calc ‖w + 2‖ ≤ ‖w‖ + ‖(2 : ℂ)‖ := norm_add_le _ _
        _ ≤ 18 := by norm_num; linarith
    have h1 : ‖(10 : ℂ) / (w - 1)‖ ≤ 10 / 12 := by
      rw [norm_div, show ‖(10 : ℂ)‖ = 10 by norm_num]
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hw_m1_ge
    have h2 : ‖w / 120‖ ≤ 16 / 120 := by
      rw [norm_div, show ‖(120 : ℂ)‖ = 120 by norm_num]
      exact div_le_div_of_nonneg_right hw_le (by norm_num)
    have h3 : ‖w * (w + 1) * (w + 2) / 720000‖ ≤ 16 * 17 * 18 / 720000 := by
      rw [norm_div, norm_mul, norm_mul, show ‖(720000 : ℂ)‖ = 720000 by norm_num]
      refine div_le_div_of_nonneg_right ?_ (by norm_num)
      have h12 : ‖w‖ * ‖w + 1‖ ≤ 16 * 17 := mul_le_mul hw_le hw1_le (norm_nonneg _) (by norm_num)
      exact mul_le_mul h12 hw2_le (norm_nonneg _) (by norm_num)
    simp only [F_exact]
    calc
      ‖10 / (w - 1) + 1 / 2 + w / 120 - w * (w + 1) * (w + 2) / 720000‖
        ≤ ‖10 / (w - 1) + 1 / 2 + w / 120‖ + ‖w * (w + 1) * (w + 2) / 720000‖ := norm_sub_le _ _
      _ ≤ ‖10 / (w - 1)‖ + ‖(1 / 2 : ℂ)‖ + ‖w / 120‖ + ‖w * (w + 1) * (w + 2) / 720000‖ := by
          grw [norm_add_le, norm_add_le]
      _ ≤ 10 / 12 + 1 / 2 + 16 / 120 + 16 * 17 * 18 / 720000 := by
          have : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
          linarith
      _ ≤ 2 := by norm_num
  have h10w_le : ‖(10 : ℂ) ^ (-w)‖ ≤ M10 := by
    rw [show (10 : ℂ) = ((10 : ℝ) : ℂ) by norm_num,
        Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num)]
    have hre : (-w).re ≤ (r : ℝ) := by
      have hz_re : -z.re ≤ ‖z‖ := by
        have := (abs_le.mp (Complex.abs_re_le_norm z)).1; linarith
      have hc0_re : c0.re = 5 / 6 := by simp [c0]
      simp only [w, neg_re, add_re, hc0_re]; linarith
    exact le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hre) hM10
  have hten_le : ‖evalPoly tenPoly z‖ ≤ M10 + E_term := by
    have h := norm_sub_le ((10 : ℂ) ^ (-w)) ((10 : ℂ) ^ (-w) - evalPoly tenPoly z)
    have heq : (10 : ℂ) ^ (-w) - ((10 : ℂ) ^ (-w) - evalPoly tenPoly z) = evalPoly tenPoly z := by ring
    rw [heq] at h
    linarith
  have hprod10_diff : ‖(10 : ℂ) ^ (-w) * F_exact - evalPoly prod10 z‖ ≤
      2 * E_term + (M10 + E_term) * (1 / 10 ^ 10) := by
    rw [prod10, evalPoly_mul]
    have hdec : (10 : ℂ) ^ (-w) * F_exact - evalPoly tenPoly z * evalPoly F_poly z =
        ((10 : ℂ) ^ (-w) - evalPoly tenPoly z) * F_exact +
        evalPoly tenPoly z * (F_exact - evalPoly F_poly z) := by ring
    rw [hdec]
    calc
      ‖((10 : ℂ) ^ (-w) - evalPoly tenPoly z) * F_exact +
          evalPoly tenPoly z * (F_exact - evalPoly F_poly z)‖
        ≤ ‖(10 : ℂ) ^ (-w) - evalPoly tenPoly z‖ * ‖F_exact‖ +
          ‖evalPoly tenPoly z‖ * ‖F_exact - evalPoly F_poly z‖ := by
            grw [norm_add_le, norm_mul, norm_mul]
      _ ≤ E_term * 2 + (M10 + E_term) * (1 / 10 ^ 10) := by
            refine add_le_add (mul_le_mul ht10 hF_norm (norm_nonneg _) hEterm0)
              (mul_le_mul hten_le hF_diff (norm_nonneg _) (by linarith [norm_nonneg (evalPoly tenPoly z)]))
      _ = 2 * E_term + (M10 + E_term) * (1 / 10 ^ 10) := by ring
  have htail_le : ‖evalPoly prod10 z - evalPoly (prod10.take 13) z‖ ≤
      (r : ℝ) ^ 13 * (evalBounds b_tail r : ℝ) := by
    rw [evalPoly_take_drop prod10 13 z, prod10_take_len, add_sub_cancel_left, norm_mul, norm_pow]
    have h1 := norm_evalPoly_le_of_checkBounds (prod10.drop 13) b_tail r hr0 check_prod10_tail hz
    have h2 : ‖z‖ ^ 13 ≤ (r : ℝ) ^ 13 := pow_le_pow_left₀ (norm_nonneg _) hz 13
    exact mul_le_mul h2 h1 (norm_nonneg _) (by positivity)
  have hround_le : ‖evalPoly P_exact z - evalPoly P_round z‖ ≤
      (evalBounds (List.replicate 13 ((1 : ℚ) / 10 ^ 5)) r : ℝ) := by
    rw [← evalPoly_sub]
    exact norm_evalPoly_le_of_checkBounds _ _ r hr0 check_P_round hz
  -- Combine all 5 pieces!
  have hfull :
      riemannZeta w - evalPoly P_round z =
      ((∑ n ∈ Finset.Ico (1 : ℕ) 10, (n : ℂ) ^ (-w)) - evalPoly P_sum9 z) +
      ((10 : ℂ) ^ (-w) * F_exact - evalPoly prod10 z) +
      (evalPoly prod10 z - evalPoly (prod10.take 13) z) +
      (evalPoly P_exact z - evalPoly P_round z) -
      w * (w + 1) * (w + 2) * (w + 3) * (∑' k : ℕ, em4Term (10 + k) w) := by
    rw [hem]
    have hPex : evalPoly P_exact z = evalPoly P_sum9 z + evalPoly (prod10.take 13) z :=
      evalPoly_add _ _ _
    have h10_cast : ((10 : ℕ) : ℂ) = (10 : ℂ) := by norm_num
    rw [h10_cast]
    linear_combination h10_terms - hPex
  rw [hfull]
  calc
    ‖((∑ n ∈ Finset.Ico (1 : ℕ) 10, (n : ℂ) ^ (-w)) - evalPoly P_sum9 z) +
        ((10 : ℂ) ^ (-w) * F_exact - evalPoly prod10 z) +
        (evalPoly prod10 z - evalPoly (prod10.take 13) z) +
        (evalPoly P_exact z - evalPoly P_round z) -
        w * (w + 1) * (w + 2) * (w + 3) * (∑' k : ℕ, em4Term (10 + k) w)‖
      ≤ ‖(∑ n ∈ Finset.Ico (1 : ℕ) 10, (n : ℂ) ^ (-w)) - evalPoly P_sum9 z‖ +
        ‖(10 : ℂ) ^ (-w) * F_exact - evalPoly prod10 z‖ +
        ‖evalPoly prod10 z - evalPoly (prod10.take 13) z‖ +
        ‖evalPoly P_exact z - evalPoly P_round z‖ +
        ‖w * (w + 1) * (w + 2) * (w + 3) * (∑' k : ℕ, em4Term (10 + k) w)‖ := by
          grw [norm_sub_le, norm_add_le, norm_add_le, norm_add_le]
    _ ≤ 8 * E_term + (2 * E_term + (M10 + E_term) * (1 / 10 ^ 10)) +
        (r : ℝ) ^ 13 * (evalBounds b_tail r : ℝ) +
        (evalBounds (List.replicate 13 ((1 : ℚ) / 10 ^ 5)) r : ℝ) + E_rem := by linarith
    _ = 8 * E_term + 2 * E_term + (M10 + E_term) * (1 / 10 ^ 10) +
        (r : ℝ) ^ 13 * (evalBounds b_tail r : ℝ) +
        (evalBounds (List.replicate 13 ((1 : ℚ) / 10 ^ 5)) r : ℝ) + E_rem := by ring

/-- Helper: Euler-Maclaurin remainder norm bound on `w ∈ U_em`. -/
private lemma em4_rem_norm_le {w : ℂ} {σ B0 B1 B2 B3 P9 : ℝ}
    (hσ : -3 < σ) (hw_re : σ ≤ w.re)
    (hB0 : ‖w‖ ≤ B0) (hB1 : ‖w + 1‖ ≤ B1) (hB2 : ‖w + 2‖ ≤ B2) (hB3 : ‖w + 3‖ ≤ B3)
    (hP9_pos : 0 < P9) (hP9 : P9 ≤ (9 : ℝ) ^ (σ + 3)) :
    ‖w * (w + 1) * (w + 2) * (w + 3) * (∑' k : ℕ, em4Term (10 + k) w)‖ ≤
      B0 * B1 * B2 * B3 / (720 * (σ + 3) * P9) := by
  have hsum : Summable (fun k : ℕ => ‖em4Term (10 + k) w‖) := by
    have hbase := Real.summable_nat_rpow_inv.mpr (show 1 < w.re + 4 by linarith)
    have hdom : Summable (fun k : ℕ => (1 / 720 : ℝ) * ((10 + k : ℕ) : ℝ) ^ (-(w.re + 4))) := by
      refine (((summable_nat_add_iff 10).mpr hbase).mul_left (1 / 720 : ℝ)).congr fun k => ?_
      rw [add_comm, Real.rpow_neg (by positivity)]
    exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun k => norm_em4Term_le (10 + k) (by omega) w (by linarith)) hdom
  have hdom_σ : Summable (fun k : ℕ => (1 / 720 : ℝ) * ((10 + k : ℕ) : ℝ) ^ (-(σ + 4))) := by
    have hbase := Real.summable_nat_rpow_inv.mpr (show 1 < σ + 4 by linarith)
    refine (((summable_nat_add_iff 10).mpr hbase).mul_left (1 / 720 : ℝ)).congr fun k => ?_
    rw [add_comm, Real.rpow_neg (by positivity)]
  have htsum_le : ‖∑' k : ℕ, em4Term (10 + k) w‖ ≤ 1 / (720 * (σ + 3) * P9) := by
    have h1 : ‖∑' k : ℕ, em4Term (10 + k) w‖ ≤ ∑' k : ℕ, ‖em4Term (10 + k) w‖ :=
      norm_tsum_le_tsum_norm hsum
    have h2 : ∑' k : ℕ, ‖em4Term (10 + k) w‖ ≤
        ∑' k : ℕ, (1 / 720 : ℝ) * ((10 + k : ℕ) : ℝ) ^ (-(σ + 4)) := by
      refine hsum.tsum_le_tsum (fun k => ?_) hdom_σ
      have hk1 : (1 : ℝ) ≤ ((10 + k : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 10 + k)
      exact le_trans (norm_em4Term_le (10 + k) (by omega) w (by linarith))
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hk1 (by linarith)) (by norm_num))
    have h3 := tsum_rpow_tail_le 10 (by omega) (show 1 < σ + 4 by linarith)
    rw [tsum_mul_left] at h2
    have h9 : (9 : ℝ) ^ (-(σ + 3)) ≤ 1 / P9 := by
      rw [Real.rpow_neg (by norm_num), one_div]
      exact inv_anti₀ hP9_pos hP9
    have h4 : (1 / 720 : ℝ) * (((10 - 1 : ℕ) : ℝ) ^ (1 - (σ + 4)) / (σ + 4 - 1)) ≤
        1 / (720 * (σ + 3) * P9) := by
      have hcast : ((10 - 1 : ℕ) : ℝ) = 9 := by norm_num
      have hexp : 1 - (σ + 4) = -(σ + 3) := by ring
      have hden : σ + 4 - 1 = σ + 3 := by ring
      rw [hcast, hexp, hden]
      have hpos : 0 < σ + 3 := by linarith
      calc
        (1 / 720 : ℝ) * ((9 : ℝ) ^ (-(σ + 3)) / (σ + 3))
          ≤ (1 / 720 : ℝ) * ((1 / P9) / (σ + 3)) := by gcongr
        _ = 1 / (720 * (σ + 3) * P9) := by field_simp [hpos.ne', hP9_pos.ne']
    linarith [mul_le_mul_of_nonneg_left h3 (by norm_num : (0 : ℝ) ≤ 1 / 720)]
  have hB0_0 : 0 ≤ B0 := le_trans (norm_nonneg _) hB0
  have hB1_0 : 0 ≤ B1 := le_trans (norm_nonneg _) hB1
  have hB2_0 : 0 ≤ B2 := le_trans (norm_nonneg _) hB2
  have hB3_0 : 0 ≤ B3 := le_trans (norm_nonneg _) hB3
  have hprod : ‖w * (w + 1) * (w + 2) * (w + 3)‖ ≤ B0 * B1 * B2 * B3 := by
    rw [norm_mul, norm_mul, norm_mul]
    have h01 : ‖w‖ * ‖w + 1‖ ≤ B0 * B1 := mul_le_mul hB0 hB1 (norm_nonneg _) hB0_0
    have h012 : ‖w‖ * ‖w + 1‖ * ‖w + 2‖ ≤ B0 * B1 * B2 :=
      mul_le_mul h01 hB2 (norm_nonneg _) (mul_nonneg hB0_0 hB1_0)
    exact mul_le_mul h012 hB3 (norm_nonneg _) (mul_nonneg (mul_nonneg hB0_0 hB1_0) hB2_0)
  rw [norm_mul]
  calc
    ‖w * (w + 1) * (w + 2) * (w + 3)‖ * ‖∑' k : ℕ, em4Term (10 + k) w‖
      ≤ (B0 * B1 * B2 * B3) * (1 / (720 * (σ + 3) * P9)) :=
        mul_le_mul hprod htsum_le (norm_nonneg _)
          (mul_nonneg (mul_nonneg (mul_nonneg hB0_0 hB1_0) hB2_0) hB3_0)
    _ = B0 * B1 * B2 * B3 / (720 * (σ + 3) * P9) := by ring

/-- Fixed-point operator `T w = w - riemannZeta w * h2(w - c0)`. -/
private noncomputable def h2Fun (w : ℂ) : ℂ := evalPoly h2Q (w - c0)
private noncomputable def TFun (w : ℂ) : ℂ := w - riemannZeta w * h2Fun w

private lemma norm_h2Fun_le {w : ℂ} {r : ℚ} (hr0 : 0 ≤ r) (hw : ‖w - c0‖ ≤ (r : ℝ)) :
    ‖h2Fun w‖ ≤ 15 / 10 + (6 / 10) * (r : ℝ) + (7 / 100) * (r : ℝ) ^ 2 := by
  have hb : checkBounds h2Q [15 / 10, 6 / 10, 7 / 100] = true := by decide +kernel
  have h := norm_evalPoly_le_of_checkBounds h2Q [15 / 10, 6 / 10, 7 / 100] r hr0 hb hw
  simp only [evalBounds, Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat,
    mul_zero, add_zero] at h
  unfold h2Fun
  linarith [show (15 / 10 : ℝ) + (r : ℝ) * (6 / 10 + (r : ℝ) * (7 / 100)) =
    15 / 10 + (6 / 10) * (r : ℝ) + (7 / 100) * (r : ℝ) ^ 2 by ring]

private lemma norm_rho0_sub_c0 : ‖rho0 - c0‖ ≤ 37 / 100 := by
  rw [rho0, ← toC_c0Q, ← toC_sub]
  have hsq : qcNormSq (qcSub rho0Q c0Q) ≤ (37 / 100) * (37 / 100) := by decide +kernel
  have h := norm_toC_le_of_sq _ (37 / 100) (by norm_num) hsq
  push_cast at h; exact h

/-- Self-map bound on `closedBall rho0 (1/50)`: `‖TFun w - rho0‖ ≤ 19 / 1000`. -/
private lemma TFun_bound_small {w : ℂ} (hw : w ∈ closedBall rho0 (1 / 50)) :
    ‖TFun w - rho0‖ ≤ 19 / 1000 := by
  rw [mem_closedBall, dist_eq_norm] at hw
  set z : ℂ := w - c0
  have hw_eq : c0 + z = w := by simp [z]
  have hz_le : ‖z‖ ≤ ((42 / 100 : ℚ) : ℝ) := by
    have htri : ‖w - c0‖ ≤ ‖w - rho0‖ + ‖rho0 - c0‖ := norm_sub_le_norm_sub_add_norm_sub w rho0 c0
    push_cast
    linarith [norm_rho0_sub_c0]
  have hre : (48 / 100 : ℝ) ≤ w.re := by
    have h1 := (abs_le.mp (le_trans (Complex.abs_re_le_norm (w - rho0)) hw)).1
    have hrho_re : rho0.re = 1 / 2 := by simp [rho0, rho0Q, toC]
    simp only [sub_re, hrho_re] at h1; linarith
  have him : 14 ≤ w.im ∧ w.im ≤ 1416 / 100 := by
    have h1 := abs_le.mp (le_trans (Complex.abs_im_le_norm (w - rho0)) hw)
    have hrho_im : rho0.im = 14134725 / 1000000 := by simp [rho0, rho0Q, toC]
    simp only [sub_im, hrho_im] at h1
    constructor <;> linarith
  have hU : c0 + z ∈ U_em := by rw [hw_eq]; exact ⟨by linarith, by linarith⟩
  -- Norm bounds on w, w+1, w+2, w+3
  have hw_re_le : w.re ≤ 52 / 100 := by
    have h1 := (abs_le.mp (le_trans (Complex.abs_re_le_norm (w - rho0)) hw)).2
    have hrho_re : rho0.re = 1 / 2 := by simp [rho0, rho0Q, toC]
    simp only [sub_re, hrho_re] at h1; linarith
  have hnorm_box : ∀ (k : ℝ), 0 ≤ k → k ≤ 3 → ‖w + (k : ℂ)‖ ≤ Real.sqrt ((52 / 100 + k) ^ 2 + (1416 / 100) ^ 2) := by
    intro k hk0 _
    rw [Complex.norm_def, Complex.normSq_apply]
    refine Real.sqrt_le_sqrt ?_
    have h1 : (w + (k : ℂ)).re = w.re + k := by simp
    have h2 : (w + (k : ℂ)).im = w.im := by simp
    rw [h1, h2]
    nlinarith [hre, hw_re_le, him.1, him.2]
  have hB0 : ‖w‖ ≤ 142 / 10 := by
    have h := hnorm_box 0 (by norm_num) (by norm_num)
    simp only [ofReal_zero, add_zero] at h
    exact le_trans h (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)
  have hB1 : ‖w + 1‖ ≤ 143 / 10 := by
    have h := hnorm_box 1 (by norm_num) (by norm_num)
    simp only [ofReal_one] at h
    exact le_trans h (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)
  have hB2 : ‖w + 2‖ ≤ 144 / 10 := by
    have h := hnorm_box 2 (by norm_num) (by norm_num)
    simp only [ofReal_ofNat] at h
    exact le_trans h (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)
  have hB3 : ‖w + 3‖ ≤ 146 / 10 := by
    have h := hnorm_box 3 (by norm_num) (by norm_num)
    simp only [ofReal_ofNat] at h
    exact le_trans h (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)
  have hP9 : (729 * (24 / 10) : ℝ) ≤ (9 : ℝ) ^ ((48 / 100 : ℝ) + 3) := by
    have h1 : (9 : ℝ) ^ (3 + 2 / 5 : ℝ) ≤ (9 : ℝ) ^ ((48 / 100 : ℝ) + 3) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h2 : (9 : ℝ) ^ (3 + 2 / 5 : ℝ) = 729 * (9 : ℝ) ^ (2 / 5 : ℝ) := by
      rw [Real.rpow_add (by norm_num), show (9 : ℝ) ^ (3 : ℝ) = 729 by norm_num]
    rw [h2] at h1
    nlinarith [rpow_nine_two_fifths]
  have hErem : ‖w * (w + 1) * (w + 2) * (w + 3) * (∑' k : ℕ, em4Term (10 + k) w)‖ ≤ 1 / 100 := by
    have h := em4_rem_norm_le (σ := 48 / 100) (by norm_num) hre hB0 hB1 hB2 hB3 (by norm_num) hP9
    linarith [show (142 / 10 : ℝ) * (143 / 10) * (144 / 10) * (146 / 10) /
        (720 * (48 / 100 + 3) * (729 * (24 / 10))) ≤ 1 / 100 by norm_num]
  have hzeta_err : ‖riemannZeta w - evalPoly P_round z‖ ≤ 142 / 10000 := by
    rw [← hw_eq]
    have h := zeta_sub_P_round_le (z := z) (r := 42 / 100) (M10 := 32 / 10)
      (E_term := 4 / 10000) (E_rem := 1 / 100) (by norm_num) (by norm_num) hz_le hU
      (by simpa using rpow_ten_small)
      (by norm_num [Nat.factorial]) (by simpa [hw_eq] using hErem)
    have hbt : evalBounds b_tail (42 / 100) ≤ (1 : ℚ) / 10 ^ 6 := by decide +kernel
    have hbr : evalBounds (List.replicate 13 ((1 : ℚ) / 10 ^ 5)) (42 / 100) ≤ (2 : ℚ) / 10 ^ 5 := by decide +kernel
    have hbtR : (evalBounds b_tail (42 / 100) : ℝ) ≤ 1 / 10 ^ 6 := by
      have h1 : ((evalBounds b_tail (42 / 100) : ℚ) : ℝ) ≤ (((1 : ℚ) / 10 ^ 6 : ℚ) : ℝ) := Rat.cast_le.mpr hbt
      push_cast at h1; exact h1
    have hbrR : (evalBounds (List.replicate 13 ((1 : ℚ) / 10 ^ 5)) (42 / 100) : ℝ) ≤ 2 / 10 ^ 5 := by
      have h1 : ((evalBounds (List.replicate 13 ((1 : ℚ) / 10 ^ 5)) (42 / 100) : ℚ) : ℝ) ≤
          (((2 : ℚ) / 10 ^ 5 : ℚ) : ℝ) := Rat.cast_le.mpr hbr
      push_cast at h1; exact h1
    have hpow13 : ((42 / 100 : ℚ) : ℝ) ^ 13 ≤ 1 := by norm_num
    have hbt0 : 0 ≤ (evalBounds b_tail (42 / 100) : ℝ) := by
      have : (0 : ℚ) ≤ evalBounds b_tail (42 / 100) := by decide +kernel
      exact_mod_cast this
    have hmul : ((42 / 100 : ℚ) : ℝ) ^ 13 * (evalBounds b_tail (42 / 100) : ℝ) ≤ 1 / 10 ^ 6 := by
      nlinarith
    linarith
  have hdiff_err : ‖evalPoly P_round z * h2Fun w - (w - rho0)‖ ≤ 4 / 10000 := by
    have heq : evalPoly P_round z * h2Fun w - (w - rho0) = evalPoly diffPoly z := by
      simp only [diffPoly, evalPoly_sub, evalPoly_mul, h2Fun, evalPoly, toC_sub, toC_c0Q, toC_one,
        rho0, z]
      ring
    rw [heq]
    have h := norm_evalPoly_le_of_checkBounds diffPoly b_diff (42 / 100) (by norm_num) check_diffPoly hz_le
    have hb : evalBounds b_diff (42 / 100) ≤ (4 : ℚ) / 10000 := by decide +kernel
    have hbR : (evalBounds b_diff (42 / 100) : ℝ) ≤ 4 / 10000 := by
      have h1 : ((evalBounds b_diff (42 / 100) : ℚ) : ℝ) ≤ (((4 : ℚ) / 10000 : ℚ) : ℝ) := Rat.cast_le.mpr hb
      push_cast at h1; exact h1
    linarith
  have hh2_le : ‖h2Fun w‖ ≤ 13 / 10 := by
    let δ0Q : QC := qcSub rho0Q c0Q
    let a0Q : QC := (((1428 : ℚ) / 1000), ((-266 : ℚ) / 1000))
    let a1Q : QC := (((566 : ℚ) / 1000), ((11 : ℚ) / 1000))
    let a2Q : QC := (((63 : ℚ) / 1000), ((9 : ℚ) / 1000))
    let h2_at_rho0 : QC := qcAdd a0Q (qcMul δ0Q (qcAdd a1Q (qcMul δ0Q a2Q)))
    let h2_d1 : QC := qcAdd a1Q (qcScale 2 (qcMul δ0Q a2Q))
    have hexpand : h2Fun w = toC h2_at_rho0 + (w - rho0) * toC h2_d1 + (w - rho0) ^ 2 * toC a2Q := by
      simp only [h2Fun, h2Q, evalPoly, h2_at_rho0, h2_d1, δ0Q, a0Q, a1Q, a2Q, toC_add, toC_mul,
        toC_scale, toC_sub, toC_c0Q, rho0]
      ring
    have h0_le : ‖toC h2_at_rho0‖ ≤ 128 / 100 := by
      have hsq : qcNormSq h2_at_rho0 ≤ (128 / 100) * (128 / 100) := by
        norm_num [h2_at_rho0, a0Q, a1Q, a2Q, δ0Q, qcAdd, qcMul, qcSub, qcNormSq, rho0Q, c0Q]
      have h := norm_toC_le_of_sq _ (128 / 100) (by norm_num) hsq
      push_cast at h; exact h
    have h1_le : ‖toC h2_d1‖ ≤ 65 / 100 := by
      have hsq : qcNormSq h2_d1 ≤ (65 / 100) * (65 / 100) := by
        norm_num [h2_d1, a1Q, a2Q, δ0Q, qcAdd, qcScale, qcMul, qcSub, qcNormSq, rho0Q, c0Q]
      have h := norm_toC_le_of_sq _ (65 / 100) (by norm_num) hsq
      push_cast at h; exact h
    have h2_le : ‖toC a2Q‖ ≤ 7 / 100 := by
      have hsq : qcNormSq a2Q ≤ (7 / 100) * (7 / 100) := by
        norm_num [a2Q, qcNormSq]
      have h := norm_toC_le_of_sq _ (7 / 100) (by norm_num) hsq
      push_cast at h; exact h
    rw [hexpand]
    calc
      ‖toC h2_at_rho0 + (w - rho0) * toC h2_d1 + (w - rho0) ^ 2 * toC a2Q‖
        ≤ ‖toC h2_at_rho0‖ + ‖w - rho0‖ * ‖toC h2_d1‖ + ‖w - rho0‖ ^ 2 * ‖toC a2Q‖ := by
            grw [norm_add_le, norm_add_le, norm_mul, norm_mul, norm_pow]
      _ ≤ 128 / 100 + (1 / 50) * (65 / 100) + (1 / 50) ^ 2 * (7 / 100) := by
            have hpow : ‖w - rho0‖ ^ 2 ≤ (1 / 50 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hw 2
            gcongr
      _ ≤ 13 / 10 := by norm_num
  have hT_eq : TFun w - rho0 =
      -(evalPoly P_round z * h2Fun w - (w - rho0)) - (riemannZeta w - evalPoly P_round z) * h2Fun w := by
    simp only [TFun]; ring
  rw [hT_eq]
  calc
    ‖-(evalPoly P_round z * h2Fun w - (w - rho0)) - (riemannZeta w - evalPoly P_round z) * h2Fun w‖
      ≤ ‖evalPoly P_round z * h2Fun w - (w - rho0)‖ +
        ‖riemannZeta w - evalPoly P_round z‖ * ‖h2Fun w‖ := by
          grw [norm_sub_le, norm_neg, norm_mul]
    _ ≤ 4 / 10000 + (142 / 10000) * (13 / 10) := by
          gcongr
    _ ≤ 19 / 1000 := by norm_num

/-- Global bound on `closedBall c0 R0`: `‖TFun w - rho0‖ ≤ 66 / 100`. -/
private lemma TFun_bound_large {w : ℂ} (hw : w ∈ closedBall c0 R0) :
    ‖TFun w - rho0‖ ≤ 66 / 100 := by
  rw [mem_closedBall, dist_eq_norm] at hw
  set z : ℂ := w - c0
  have hw_eq : c0 + z = w := by simp [z]
  have hz_le : ‖z‖ ≤ ((14 / 10 : ℚ) : ℝ) := by simpa [R0, z] using hw
  have hre : (-57 / 100 : ℝ) ≤ w.re ∧ w.re ≤ 224 / 100 := by
    have h1 := abs_le.mp (le_trans (Complex.abs_re_le_norm (w - c0)) hw)
    have hc0_re : c0.re = 5 / 6 := by simp [c0]
    simp only [sub_re, hc0_re, R0] at h1
    constructor <;> linarith
  have him : 126 / 10 ≤ w.im ∧ w.im ≤ 154 / 10 := by
    have h1 := abs_le.mp (le_trans (Complex.abs_im_le_norm (w - c0)) hw)
    have hc0_im : c0.im = 14 := by simp [c0]
    simp only [sub_im, hc0_im, R0] at h1
    constructor <;> linarith
  have hU : c0 + z ∈ U_em := by rw [hw_eq]; exact ⟨by linarith, by linarith⟩
  have hnorm_box : ∀ (k : ℝ), 0 ≤ k → k ≤ 3 →
      ‖w + (k : ℂ)‖ ≤ Real.sqrt ((224 / 100 + k) ^ 2 + (154 / 10) ^ 2) := by
    intro k hk0 _
    rw [Complex.norm_def, Complex.normSq_apply]
    refine Real.sqrt_le_sqrt ?_
    have h1 : (w + (k : ℂ)).re = w.re + k := by simp
    have h2 : (w + (k : ℂ)).im = w.im := by simp
    rw [h1, h2]
    have habs : |w.re + k| ≤ 224 / 100 + k := by
      rw [abs_le]; constructor <;> linarith [hre.1, hre.2]
    have hsq : (w.re + k) ^ 2 ≤ (224 / 100 + k) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    nlinarith [him.1, him.2]
  have hB0 : ‖w‖ ≤ 156 / 10 := by
    have h := hnorm_box 0 (by norm_num) (by norm_num)
    simp only [ofReal_zero, add_zero] at h
    exact le_trans h (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)
  have hB1 : ‖w + 1‖ ≤ 158 / 10 := by
    have h := hnorm_box 1 (by norm_num) (by norm_num)
    simp only [ofReal_one] at h
    exact le_trans h (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)
  have hB2 : ‖w + 2‖ ≤ 160 / 10 := by
    have h := hnorm_box 2 (by norm_num) (by norm_num)
    simp only [ofReal_ofNat] at h
    exact le_trans h (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)
  have hB3 : ‖w + 3‖ ≤ 163 / 10 := by
    have h := hnorm_box 3 (by norm_num) (by norm_num)
    simp only [ofReal_ofNat] at h
    exact le_trans h (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)
  have hP9 : (81 * (24 / 10) : ℝ) ≤ (9 : ℝ) ^ ((-57 / 100 : ℝ) + 3) := by
    have h1 : (9 : ℝ) ^ (2 + 2 / 5 : ℝ) ≤ (9 : ℝ) ^ ((-57 / 100 : ℝ) + 3) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h2 : (9 : ℝ) ^ (2 + 2 / 5 : ℝ) = 81 * (9 : ℝ) ^ (2 / 5 : ℝ) := by
      rw [Real.rpow_add (by norm_num), show (9 : ℝ) ^ (2 : ℝ) = 81 by norm_num]
    rw [h2] at h1
    nlinarith [rpow_nine_two_fifths]
  have hErem : ‖w * (w + 1) * (w + 2) * (w + 3) * (∑' k : ℕ, em4Term (10 + k) w)‖ ≤ 19 / 100 := by
    have h := em4_rem_norm_le (σ := -57 / 100) (by norm_num) hre.1 hB0 hB1 hB2 hB3 (by norm_num) hP9
    linarith [show (156 / 10 : ℝ) * (158 / 10) * (160 / 10) * (163 / 10) /
        (720 * (-57 / 100 + 3) * (81 * (24 / 10))) ≤ 19 / 100 by norm_num]
  have hzeta_err : ‖riemannZeta w - evalPoly P_round z‖ ≤ 255 / 1000 := by
    rw [← hw_eq]
    have h := zeta_sub_P_round_le (z := z) (r := 14 / 10) (M10 := 32)
      (E_term := 6 / 1000) (E_rem := 19 / 100) (by norm_num) (by norm_num) hz_le hU
      (by simpa using rpow_ten_large)
      (by norm_num [Nat.factorial]) (by simpa [hw_eq] using hErem)
    have hbt : (14 / 10 : ℚ) ^ 13 * evalBounds b_tail (14 / 10) ≤ (2 : ℚ) / 1000 := by decide +kernel
    have hbr : evalBounds (List.replicate 13 ((1 : ℚ) / 10 ^ 5)) (14 / 10) ≤ (2 : ℚ) / 1000 := by decide +kernel
    have hbtR : ((14 / 10 : ℚ) : ℝ) ^ 13 * (evalBounds b_tail (14 / 10) : ℝ) ≤ 2 / 1000 := by
      have h1 : (((14 / 10 : ℚ) ^ 13 * evalBounds b_tail (14 / 10) : ℚ) : ℝ) ≤
          (((2 : ℚ) / 1000 : ℚ) : ℝ) := Rat.cast_le.mpr hbt
      push_cast at h1 ⊢; exact h1
    have hbrR : (evalBounds (List.replicate 13 ((1 : ℚ) / 10 ^ 5)) (14 / 10) : ℝ) ≤ 2 / 1000 := by
      have h1 : ((evalBounds (List.replicate 13 ((1 : ℚ) / 10 ^ 5)) (14 / 10) : ℚ) : ℝ) ≤
          (((2 : ℚ) / 1000 : ℚ) : ℝ) := Rat.cast_le.mpr hbr
      push_cast at h1; exact h1
    linarith
  have hdiff_err : ‖evalPoly P_round z * h2Fun w - (w - rho0)‖ ≤ 12 / 1000 := by
    have heq : evalPoly P_round z * h2Fun w - (w - rho0) = evalPoly diffPoly z := by
      simp only [diffPoly, evalPoly_sub, evalPoly_mul, h2Fun, evalPoly, toC_sub, toC_c0Q, toC_one,
        rho0, z]
      ring
    rw [heq]
    have h := norm_evalPoly_le_of_checkBounds diffPoly b_diff (14 / 10) (by norm_num) check_diffPoly hz_le
    have hb : evalBounds b_diff (14 / 10) ≤ (12 : ℚ) / 1000 := by decide +kernel
    have hbR : (evalBounds b_diff (14 / 10) : ℝ) ≤ 12 / 1000 := by
      have h1 : ((evalBounds b_diff (14 / 10) : ℚ) : ℝ) ≤ (((12 : ℚ) / 1000 : ℚ) : ℝ) := Rat.cast_le.mpr hb
      push_cast at h1; exact h1
    linarith
  have hh2_le : ‖h2Fun w‖ ≤ 25 / 10 := by
    have h := norm_h2Fun_le (w := w) (r := 14 / 10) (by norm_num) (by simpa [z] using hz_le)
    norm_num at h ⊢
    linarith
  have hT_eq : TFun w - rho0 =
      -(evalPoly P_round z * h2Fun w - (w - rho0)) - (riemannZeta w - evalPoly P_round z) * h2Fun w := by
    simp only [TFun]; ring
  rw [hT_eq]
  calc
    ‖-(evalPoly P_round z * h2Fun w - (w - rho0)) - (riemannZeta w - evalPoly P_round z) * h2Fun w‖
      ≤ ‖evalPoly P_round z * h2Fun w - (w - rho0)‖ +
        ‖riemannZeta w - evalPoly P_round z‖ * ‖h2Fun w‖ := by
          grw [norm_sub_le, norm_neg, norm_mul]
    _ ≤ 12 / 1000 + (255 / 1000) * (25 / 10) := by gcongr
    _ ≤ 66 / 100 := by norm_num

/-- Cauchy derivative estimate on a closed ball. -/
private lemma cauchy_deriv_bound {f : ℂ → ℂ} {w : ℂ} {r M : ℝ}
    (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (closedBall w r))
    (hbound : ∀ u ∈ sphere w r, ‖f u‖ ≤ M) :
    ‖deriv f w‖ ≤ M / r := by
  have hint := hf.deriv_eq_smul_circleIntegral hr
  have hnorm : ‖(2 * Real.pi * I) • deriv f w‖ ≤ 2 * Real.pi * r * (M / r ^ 2) := by
    rw [← hint]
    refine circleIntegral.norm_integral_le_of_norm_le_const hr.le fun u hu => ?_
    have hu_dist : ‖u - w‖ = r := by simpa [mem_sphere, dist_eq_norm] using hu
    rw [smul_eq_mul, norm_mul, norm_div, norm_one, norm_pow, hu_dist]
    have h1 : 1 / r ^ 2 * ‖f u‖ ≤ 1 / r ^ 2 * M :=
      mul_le_mul_of_nonneg_left (hbound u hu) (by positivity)
    linarith [show 1 / r ^ 2 * M = M / r ^ 2 by ring]
  have h2pi : ‖(2 * Real.pi * I : ℂ)‖ = 2 * Real.pi := by
    rw [norm_mul, norm_mul, norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le]
    norm_num
  rw [smul_eq_mul, norm_mul, h2pi] at hnorm
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hr_ne : r ≠ 0 := hr.ne'
  have heq : 2 * Real.pi * r * (M / r ^ 2) = (2 * Real.pi) * (M / r) := by
    field_simp [hr_ne]
  rw [heq] at hnorm
  exact le_of_mul_le_mul_left hnorm h2pi_pos

/-- Main theorem of Block D: existence of a simple dominant critical-line zero `ρ1` of `riemannZeta`. -/
theorem exists_simple_dominant_critical_zero :
    ∃ ρ : ℂ,
      ρ.re = 1 / 2 ∧
      ‖ρ - (1 / 2 + 14135 / 1000 * I)‖ ≤ 1 / 50 ∧
      riemannZeta ρ = 0 ∧
      ∀ w ∈ closedBall c0 R0, dslope riemannZeta ρ w ≠ 0 := by
  have h1_not_mem : (1 : ℂ) ∉ closedBall c0 R0 := by
    intro hmem
    rw [mem_closedBall, dist_eq_norm] at hmem
    have him : |(1 - c0).im| ≤ ‖(1 : ℂ) - c0‖ := Complex.abs_im_le_norm _
    have him14 : (1 - c0).im = -14 := by simp [c0]
    rw [him14] at him
    norm_num [R0] at him hmem
    linarith
  have hζ_diff : DifferentiableOn ℂ riemannZeta (closedBall c0 R0) := fun w hw =>
    (differentiableAt_riemannZeta (fun h => h1_not_mem (h ▸ hw))).differentiableWithinAt
  have hh2_diff : Differentiable ℂ h2Fun := by
    have heq : h2Fun = fun w =>
        toC (((1428 : ℚ) / 1000), ((-266 : ℚ) / 1000)) +
        (w - c0) * (toC (((566 : ℚ) / 1000), ((11 : ℚ) / 1000)) +
        (w - c0) * toC (((63 : ℚ) / 1000), ((9 : ℚ) / 1000))) := by
      ext w; simp [h2Fun, h2Q, evalPoly]
    rw [heq]
    fun_prop
  have hT_diff : DifferentiableOn ℂ TFun (closedBall c0 R0) :=
    differentiableOn_id.sub (hζ_diff.mul hh2_diff.differentiableOn)
  -- Subdomain D = closedBall rho0 (1/50)
  let D : Set ℂ := closedBall rho0 (1 / 50)
  have hD_sub : D ⊆ closedBall c0 R0 := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm] at hw ⊢
    have htri := norm_sub_le_norm_sub_add_norm_sub w rho0 c0
    norm_num [R0]
    linarith [norm_rho0_sub_c0]
  have hT_self : ∀ w ∈ D, TFun w ∈ D := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm]
    linarith [TFun_bound_small hw]
  -- Derivative bound on D via Cauchy estimate on sphere w (98/100) ⊆ closedBall c0 R0
  have hT_deriv : ∀ w ∈ D, ‖deriv TFun w‖ ≤ 3 / 4 := by
    intro w hw
    have hball_sub : closedBall w (98 / 100) ⊆ closedBall c0 R0 := by
      intro u hu
      rw [mem_closedBall, dist_eq_norm] at hu hw ⊢
      have h1 := norm_sub_le_norm_sub_add_norm_sub u w c0
      have h2 := norm_sub_le_norm_sub_add_norm_sub w rho0 c0
      norm_num [R0]
      linarith [norm_rho0_sub_c0]
    have hdiff_sub : DifferentiableOn ℂ (fun u => TFun u - rho0) (closedBall w (98 / 100)) :=
      (hT_diff.mono hball_sub).sub (differentiableOn_const rho0)
    have hcb := cauchy_deriv_bound (f := fun u => TFun u - rho0) (w := w) (r := 98 / 100)
      (M := 66 / 100) (by norm_num) hdiff_sub
      (fun u hu => TFun_bound_large (hball_sub (sphere_subset_closedBall hu)))
    have hdeq : deriv (fun u => TFun u - rho0) w = deriv TFun w := by
      simp [deriv_sub_const]
    rw [hdeq] at hcb
    linarith
  -- Lipschitz / ContractingWith on subtype D
  have hT_lip : ∀ x ∈ D, ∀ y ∈ D, ‖TFun x - TFun y‖ ≤ (3 / 4 : ℝ) * ‖x - y‖ := by
    intro x hx y hy
    have hconv : Convex ℝ D := convex_closedBall rho0 (1 / 50)
    have hhd : ∀ w ∈ D, HasDerivWithinAt TFun (deriv TFun w) D w := by
      intro w hw
      have hball_in : ball c0 R0 ∈ 𝓝 w := by
        refine isOpen_ball.mem_nhds ?_
        rw [mem_ball, dist_eq_norm]
        have hw' : ‖w - rho0‖ ≤ 1 / 50 := by simpa [D, mem_closedBall, dist_eq_norm] using hw
        have htri := norm_sub_le_norm_sub_add_norm_sub w rho0 c0
        norm_num [R0]
        linarith [norm_rho0_sub_c0]
      have hda : DifferentiableAt ℂ TFun w :=
        hT_diff.differentiableAt (Filter.mem_of_superset hball_in ball_subset_closedBall)
      exact hda.hasDerivAt.hasDerivWithinAt
    exact hconv.norm_image_sub_le_of_norm_hasDerivWithin_le hhd hT_deriv hy hx
  let Tsub : D → D := fun x => ⟨TFun x.1, hT_self x.1 x.2⟩
  have hContr : ContractingWith (3 / 4 : NNReal) Tsub := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    simpa [Tsub, Subtype.dist_eq, dist_eq_norm] using hT_lip x.1 x.2 y.1 y.2
  have : CompleteSpace D := isClosed_closedBall.completeSpace_coe
  have : Nonempty D := ⟨⟨rho0, mem_closedBall_self (by norm_num)⟩⟩
  let ρ_sub : D := hContr.fixedPoint Tsub
  let ρ : ℂ := ρ_sub.1
  have hρD : ρ ∈ D := ρ_sub.2
  have hρ_fix : TFun ρ = ρ := congrArg Subtype.val (hContr.fixedPoint_isFixedPt)
  have hρ_uniq : ∀ w ∈ D, TFun w = w → w = ρ := fun w hw hfix => by
    have hsub : Function.IsFixedPt Tsub ⟨w, hw⟩ := Subtype.ext hfix
    exact congrArg Subtype.val (hContr.fixedPoint_unique hsub)
  -- h2Fun ρ ≠ 0 hence riemannZeta ρ = 0
  have hh2_ne : h2Fun ρ ≠ 0 := by
    intro hzero
    have hρ_c0 : ‖ρ - c0‖ ≤ 42 / 100 := by
      have h1 : ‖ρ - rho0‖ ≤ 1 / 50 := by simpa [D, mem_closedBall, dist_eq_norm] using hρD
      have htri := norm_sub_le_norm_sub_add_norm_sub ρ rho0 c0
      linarith [norm_rho0_sub_c0]
    let a0Q : QC := (((1428 : ℚ) / 1000), ((-266 : ℚ) / 1000))
    let a1Q : QC := (((566 : ℚ) / 1000), ((11 : ℚ) / 1000))
    let a2Q : QC := (((63 : ℚ) / 1000), ((9 : ℚ) / 1000))
    have ha0_ge : (14 / 10 : ℝ) ≤ ‖toC a0Q‖ := by
      have hsq : (14 / 10 : ℚ) * (14 / 10) ≤ qcNormSq a0Q := by decide +kernel
      have h := norm_toC_ge_of_sq a0Q (14 / 10) hsq
      push_cast at h; exact h
    have ha1_le : ‖toC a1Q‖ ≤ 6 / 10 := by
      have hsq : qcNormSq a1Q ≤ (6 / 10) * (6 / 10) := by decide +kernel
      have h := norm_toC_le_of_sq a1Q (6 / 10) (by norm_num) hsq
      push_cast at h; exact h
    have ha2_le : ‖toC a2Q‖ ≤ 7 / 100 := by
      have hsq : qcNormSq a2Q ≤ (7 / 100) * (7 / 100) := by decide +kernel
      have h := norm_toC_le_of_sq a2Q (7 / 100) (by norm_num) hsq
      push_cast at h; exact h
    have heq : h2Fun ρ = toC a0Q + (ρ - c0) * (toC a1Q + (ρ - c0) * toC a2Q) := by
      simp [h2Fun, h2Q, evalPoly, a0Q, a1Q, a2Q]
    have hrem : ‖(ρ - c0) * (toC a1Q + (ρ - c0) * toC a2Q)‖ ≤ 3 / 10 := by
      rw [norm_mul]
      have h2 : ‖toC a1Q + (ρ - c0) * toC a2Q‖ ≤ 6 / 10 + (42 / 100) * (7 / 100) := by
        calc ‖toC a1Q + (ρ - c0) * toC a2Q‖
            ≤ ‖toC a1Q‖ + ‖ρ - c0‖ * ‖toC a2Q‖ := by grw [norm_add_le, norm_mul]
          _ ≤ 6 / 10 + (42 / 100) * (7 / 100) := by gcongr
      calc
        ‖ρ - c0‖ * ‖toC a1Q + (ρ - c0) * toC a2Q‖
          ≤ (42 / 100) * (6 / 10 + (42 / 100) * (7 / 100)) := by gcongr
        _ ≤ 3 / 10 := by norm_num
    have hneg : toC a0Q = -((ρ - c0) * (toC a1Q + (ρ - c0) * toC a2Q)) := by
      linear_combination heq.symm.trans hzero
    rw [hneg, norm_neg] at ha0_ge
    linarith
  have hζρ : riemannZeta ρ = 0 := by
    have h0 : riemannZeta ρ * h2Fun ρ = 0 := by
      simp only [TFun] at hρ_fix
      linear_combination -hρ_fix
    exact (mul_eq_zero.mp h0).resolve_right hh2_ne
  -- Symmetry: ρ2 = 1 - conj ρ is ALSO a fixed point in D, so ρ2 = ρ, hence ρ.re = 1/2!
  let ρ2 : ℂ := 1 - starRingEnd ℂ ρ
  have hρ_dist : ‖ρ - rho0‖ ≤ 19 / 1000 := by
    rw [← hρ_fix]
    exact TFun_bound_small hρD
  have hρ2_D : ρ2 ∈ D := by
    rw [mem_closedBall, dist_eq_norm]
    have hnorm_eq : ‖ρ2 - rho0‖ = ‖ρ - rho0‖ := by
      rw [Complex.norm_def, Complex.norm_def, Complex.normSq_apply, Complex.normSq_apply]
      congr 1
      have hrho_re : rho0.re = 1 / 2 := by simp [rho0, rho0Q, toC]
      have h1 : (ρ2 - rho0).re = -(ρ - rho0).re := by
        simp [ρ2, hrho_re]; ring
      have h2 : (ρ2 - rho0).im = (ρ - rho0).im := by
        simp [ρ2]
      rw [h1, h2]; ring
    rw [hnorm_eq]
    linarith
  have hρ_U : ρ ∈ U_em := by
    have hre1 := abs_le.mp (le_trans (Complex.abs_re_le_norm (ρ - rho0)) hρ_dist)
    have him1 := abs_le.mp (le_trans (Complex.abs_im_le_norm (ρ - rho0)) hρ_dist)
    have hrho_re : rho0.re = 1 / 2 := by simp [rho0, rho0Q, toC]
    have hrho_im : rho0.im = 14134725 / 1000000 := by simp [rho0, rho0Q, toC]
    simp only [sub_re, hrho_re] at hre1
    simp only [sub_im, hrho_im] at him1
    exact ⟨by linarith, by linarith⟩
  have hρ_re_bounds : 0 < ρ.re ∧ ρ.re < 1 := by
    have hre1 := abs_le.mp (le_trans (Complex.abs_re_le_norm (ρ - rho0)) hρ_dist)
    have hrho_re : rho0.re = 1 / 2 := by simp [rho0, rho0Q, toC]
    simp only [sub_re, hrho_re] at hre1
    constructor <;> linarith
  have hζρ2 : riemannZeta ρ2 = 0 :=
    riemannZeta_zero_symm hρ_U hρ_re_bounds.1 hρ_re_bounds.2 hζρ
  have hρ2_fix : TFun ρ2 = ρ2 := by simp [TFun, hζρ2]
  have hρ2_eq : ρ2 = ρ := hρ_uniq ρ2 hρ2_D hρ2_fix
  have hρ_re : ρ.re = 1 / 2 := by
    have h := congrArg Complex.re hρ2_eq
    simp only [ρ2, sub_re, one_re, conj_re] at h
    linarith
  -- Nearness to 1/2 + 14.135*I
  have hρ_near : ‖ρ - (1 / 2 + 14135 / 1000 * I)‖ ≤ 1 / 50 := by
    have htri := norm_sub_le_norm_sub_add_norm_sub ρ rho0 (1 / 2 + 14135 / 1000 * I)
    have hdiff : ‖rho0 - (1 / 2 + 14135 / 1000 * I)‖ ≤ 3 / 10000 := by
      rw [Complex.norm_def]
      refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
      rw [Complex.normSq_apply]
      have h1 : (rho0 - (1 / 2 + 14135 / 1000 * I)).re = 0 := by simp [rho0, rho0Q, toC]
      have h2 : (rho0 - (1 / 2 + 14135 / 1000 * I)).im = -275 / 1000000 := by
        simp [rho0, rho0Q, toC]; norm_num
      rw [h1, h2]; norm_num
    linarith
  -- Maximum Modulus Principle: dslope riemannZeta ρ w ≠ 0 on closedBall c0 R0
  have hq_ne : ∀ w ∈ closedBall c0 R0, dslope riemannZeta ρ w ≠ 0 := by
    have hR0 : 0 < R0 := by norm_num [R0]
    have hρ_in_ball : ρ ∈ ball c0 R0 := by
      rw [mem_ball, dist_eq_norm]
      have htri := norm_sub_le_norm_sub_add_norm_sub ρ rho0 c0
      norm_num [R0]
      linarith [norm_rho0_sub_c0]
    have hball_nhds : closedBall c0 R0 ∈ 𝓝 ρ :=
      Filter.mem_of_superset (isOpen_ball.mem_nhds hρ_in_ball) ball_subset_closedBall
    let F : ℂ → ℂ := fun w => 1 - dslope riemannZeta ρ w * h2Fun w
    have hF_diff : DifferentiableOn ℂ F (closedBall c0 R0) :=
      (differentiableOn_const 1).sub
        (((differentiableOn_dslope hball_nhds).mpr hζ_diff).mul hh2_diff.differentiableOn)
    have hF_cl : DiffContOnCl ℂ F (ball c0 R0) :=
      ⟨hF_diff.mono ball_subset_closedBall, by rw [closure_ball c0 hR0.ne']; exact hF_diff.continuousOn⟩
    have hF_bound_fr : ∀ w ∈ frontier (ball c0 R0), ‖F w‖ ≤ 68 / 100 := by
      intro w hw
      have hw_sph : w ∈ sphere c0 R0 := by
        have hfr := frontier_ball c0 hR0.ne'
        rwa [hfr] at hw
      have hw_cl : w ∈ closedBall c0 R0 := sphere_subset_closedBall hw_sph
      have hw_dist : ‖w - c0‖ = R0 := by simpa [mem_sphere, dist_eq_norm] using hw_sph
      have hρ_c0 : ‖ρ - c0‖ ≤ 39 / 100 := by
        have htri := norm_sub_le_norm_sub_add_norm_sub ρ rho0 c0
        linarith [norm_rho0_sub_c0]
      have hw_ρ_ge : (1 : ℝ) ≤ ‖w - ρ‖ := by
        have htri := norm_sub_le_norm_sub_add_norm_sub w ρ c0
        rw [hw_dist] at htri
        norm_num [R0] at htri ⊢
        linarith
      have hw_ρ_ne : w - ρ ≠ 0 := by intro h; rw [h, norm_zero] at hw_ρ_ge; linarith
      have hprod_eq : F w * (w - ρ) = (TFun w - rho0) + (rho0 - ρ) := by
        have hdsl : (w - ρ) * dslope riemannZeta ρ w = riemannZeta w := by
          have := sub_smul_dslope riemannZeta ρ w
          simpa [hζρ, smul_eq_mul] using this
        simp only [F, TFun]
        linear_combination -h2Fun w * hdsl
      have hnum : ‖F w‖ * ‖w - ρ‖ ≤ 68 / 100 := by
        rw [← norm_mul, hprod_eq]
        have h1 := TFun_bound_large hw_cl
        have h2 : ‖rho0 - ρ‖ ≤ 19 / 1000 := by rwa [norm_sub_rev]
        have htri := norm_add_le (TFun w - rho0) (rho0 - ρ)
        linarith
      have hFw_nonneg : 0 ≤ ‖F w‖ := norm_nonneg _
      nlinarith
    have hmax : ∀ w ∈ closedBall c0 R0, ‖F w‖ ≤ 68 / 100 := by
      intro w hw
      have hw_cl : w ∈ closure (ball c0 R0) := by rwa [closure_ball c0 hR0.ne']
      exact Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hF_cl hF_bound_fr hw_cl
    intro w hw h0
    have hle := hmax w hw
    simp only [F, h0, zero_mul, sub_zero, norm_one] at hle
    norm_num at hle
  exact ⟨ρ, hρ_re, hρ_near, hζρ, hq_ne⟩

theorem main_proof :
    ∃ L : ℂ, Filter.Tendsto z Filter.atTop (nhds L) ∧ L.re = 1 / 2 := by
  obtain ⟨ρ, hre, hnear, hζ, hq⟩ := exists_simple_dominant_critical_zero
  exact ⟨ρ, tendsto_z_of_simple_dominant_zero ρ hnear hζ hq, hre⟩

end OMA.S_mo_375886

theorem OMA.solution : type_of% @OMA.S_mo_375886.main := by
  exact OMA.S_mo_375886.main_proof


