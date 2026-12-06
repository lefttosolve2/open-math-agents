import OMAStatements.S_mo_354503
import Mathlib

/-!
# Euler Product Convergence and Lower Bound for the Divisor Moment Constant

For `a ∈ (0, 1)`, let `eulerFactor a p = (1 - 1/p)^(2^a) * ∑' k, (k + 1)^a / p^k`.
We prove:
1. Every Euler factor satisfies `1 < eulerFactor a p` by comparing `(1 - 1/p)^(-(2^a))`
   coefficientwise against `∑' k, (k + 1)^a / p^k`.
2. Every Euler factor satisfies `eulerFactor a p ≤ 1 + 25 / p^2`, giving summability of
   `Real.log (eulerFactor a p)` over primes and hence `Multipliable (eulerFactor a)` with
   `1 < ∏' p, eulerFactor a p`.
3. Multiplying by `(Real.Gamma (2^a))⁻¹ > 0` yields `(Real.Gamma (2^a))⁻¹ < divisorMomentConstant a`.
-/

open scoped Classical
open Filter Topology
open OMA.S_mo_354503

private noncomputable def negBinomCoeff (α : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => negBinomCoeff α k * (α + k) / (k + 1 : ℝ)

private lemma negBinomCoeff_pos {α : ℝ} (hα : 0 < α) : ∀ k : ℕ, 0 < negBinomCoeff α k
  | 0 => one_pos
  | k + 1 => by
      dsimp [negBinomCoeff]
      have hk := negBinomCoeff_pos hα k
      positivity

private lemma negBinomCoeff_le {α : ℝ} (hα0 : 0 ≤ α) (hα2 : α ≤ 2) :
    ∀ k : ℕ, negBinomCoeff α k ≤ (k : ℝ) + 1
  | 0 => by simp [negBinomCoeff]
  | k + 1 => by
      dsimp [negBinomCoeff]
      have hk_nonneg : 0 ≤ negBinomCoeff α k := by
        induction k with
        | zero => simp [negBinomCoeff]
        | succ m hm =>
            dsimp [negBinomCoeff]
            positivity
      have hk := negBinomCoeff_le hα0 hα2 k
      have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      calc
        negBinomCoeff α k * (α + (k : ℝ)) / ((k : ℝ) + 1)
            ≤ ((k : ℝ) + 1) * (α + (k : ℝ)) / ((k : ℝ) + 1) := by
              gcongr
        _ = α + (k : ℝ) := by
              field_simp [hk1_pos.ne']
        _ ≤ ((k + 1 : ℕ) : ℝ) + 1 := by
              push_cast
              linarith

private lemma negBinomCoeff_step (α : ℝ) (k : ℕ) :
    ((k : ℝ) + 1) * negBinomCoeff α (k + 1) = (α + (k : ℝ)) * negBinomCoeff α k := by
  dsimp [negBinomCoeff]
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hk1]

private lemma log_three_halves_lt : Real.log (3 / 2 : ℝ) < 3 / 7 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have hpow : ((3 / 2 : ℝ) ^ 7) < (Real.exp (3 / 7)) ^ 7 := by
    have hexp : (Real.exp (3 / 7)) ^ 7 = (Real.exp 1) ^ 3 := by
      calc
        (Real.exp (3 / 7)) ^ 7 = Real.exp ((7 : ℕ) * (3 / 7 : ℝ)) := by
          rw [← Real.exp_nat_mul]
        _ = Real.exp ((3 : ℕ) * (1 : ℝ)) := by norm_num
        _ = (Real.exp 1) ^ 3 := by rw [Real.exp_nat_mul]
    have hexp1 : (2.71 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have hpow1 : (2.71 : ℝ) ^ 3 < (Real.exp 1) ^ 3 := by
      gcongr
    rw [hexp]
    exact lt_trans (by norm_num) hpow1
  exact lt_of_pow_lt_pow_left₀ 7 (Real.exp_pos _).le hpow

private lemma two_thirds_lt_log_two : (2 / 3 : ℝ) < Real.log 2 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have hpow : (Real.exp (2 / 3)) ^ 3 < (2 : ℝ) ^ 3 := by
    have hexp : (Real.exp (2 / 3)) ^ 3 = (Real.exp 1) ^ 2 := by
      calc
        (Real.exp (2 / 3)) ^ 3 = Real.exp ((3 : ℕ) * (2 / 3 : ℝ)) := by
          rw [← Real.exp_nat_mul]
        _ = Real.exp ((2 : ℕ) * (1 : ℝ)) := by norm_num
        _ = (Real.exp 1) ^ 2 := by rw [Real.exp_nat_mul]
    have hexp1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hpow1 : (Real.exp 1) ^ 2 < (2.72 : ℝ) ^ 2 := by
      gcongr
    rw [hexp]
    exact lt_trans hpow1 (by norm_num)
  exact lt_of_pow_lt_pow_left₀ 3 (by norm_num) hpow

private lemma rpow_three_halves_gt_avg {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    (1 + (2 : ℝ) ^ a) / 2 < (3 / 2 : ℝ) ^ a := by
  let g : ℝ → ℝ := fun t => (3 / 2 : ℝ) ^ t - (1 + (2 : ℝ) ^ t) / 2
  let dg : ℝ → ℝ := fun t => (3 / 2 : ℝ) ^ t * Real.log (3 / 2) - (2 : ℝ) ^ t * Real.log 2 / 2
  let ddg : ℝ → ℝ := fun t =>
    (3 / 2 : ℝ) ^ t * (Real.log (3 / 2)) ^ 2 - (2 : ℝ) ^ t * (Real.log 2) ^ 2 / 2
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (dg t) t := by
    intro t
    have hid : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id t
    have h1 : HasDerivAt (fun x : ℝ => (3 / 2 : ℝ) ^ x) ((3 / 2 : ℝ) ^ t * Real.log (3 / 2)) t := by
      simpa [mul_comm] using hid.const_rpow (by norm_num : (0 : ℝ) < 3 / 2)
    have h2 : HasDerivAt (fun x : ℝ => (2 : ℝ) ^ x) ((2 : ℝ) ^ t * Real.log 2) t := by
      simpa [mul_comm] using hid.const_rpow (by norm_num : (0 : ℝ) < 2)
    have h3 : HasDerivAt (fun x : ℝ => (1 + (2 : ℝ) ^ x) / 2) ((2 : ℝ) ^ t * Real.log 2 / 2) t := by
      simpa using ((hasDerivAt_const t (1 : ℝ)).add h2).div_const 2
    exact h1.sub h3
  have hdg_deriv : ∀ t : ℝ, HasDerivAt dg (ddg t) t := by
    intro t
    have hid : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id t
    have h1_base : HasDerivAt (fun x : ℝ => (3 / 2 : ℝ) ^ x)
        ((3 / 2 : ℝ) ^ t * Real.log (3 / 2)) t := by
      simpa [mul_comm] using hid.const_rpow (by norm_num : (0 : ℝ) < 3 / 2)
    have h1 : HasDerivAt (fun x : ℝ => (3 / 2 : ℝ) ^ x * Real.log (3 / 2))
        ((3 / 2 : ℝ) ^ t * (Real.log (3 / 2)) ^ 2) t :=
      (h1_base.mul_const (Real.log (3 / 2))).congr_deriv (by ring)
    have h2_base : HasDerivAt (fun x : ℝ => (2 : ℝ) ^ x) ((2 : ℝ) ^ t * Real.log 2) t := by
      simpa [mul_comm] using hid.const_rpow (by norm_num : (0 : ℝ) < 2)
    have h2 : HasDerivAt (fun x : ℝ => (2 : ℝ) ^ x * Real.log 2 / 2)
        ((2 : ℝ) ^ t * (Real.log 2) ^ 2 / 2) t :=
      ((h2_base.mul_const (Real.log 2)).div_const 2).congr_deriv (by ring)
    exact h1.sub h2
  have hddg_neg : ∀ t : ℝ, 0 ≤ t → ddg t < 0 := by
    intro t ht
    have hl1_pos : 0 < Real.log (3 / 2 : ℝ) := Real.log_pos (by norm_num)
    have hl1_sq : (Real.log (3 / 2 : ℝ)) ^ 2 < (3 / 7 : ℝ) ^ 2 := by
      gcongr
      exact log_three_halves_lt
    have hl2_sq : (2 / 3 : ℝ) ^ 2 < (Real.log 2) ^ 2 := by
      gcongr
      exact two_thirds_lt_log_two
    have h43 : (1 : ℝ) ≤ (4 / 3 : ℝ) ^ t := Real.one_le_rpow (by norm_num) ht
    have h32_le_2 : (3 / 2 : ℝ) ^ t ≤ (2 : ℝ) ^ t := by
      have : (2 : ℝ) ^ t = (3 / 2 : ℝ) ^ t * (4 / 3 : ℝ) ^ t := by
        rw [← Real.mul_rpow (by norm_num) (by norm_num)]
        norm_num
      nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3 / 2) t]
    have h2t_pos : 0 < (2 : ℝ) ^ t := Real.rpow_pos_of_pos (by norm_num) t
    have h32_pos : 0 < (3 / 2 : ℝ) ^ t := Real.rpow_pos_of_pos (by norm_num) t
    dsimp [ddg]
    have hA : (3 / 2 : ℝ) ^ t * (Real.log (3 / 2)) ^ 2 < (2 : ℝ) ^ t * (9 / 49 : ℝ) := by
      calc
        (3 / 2 : ℝ) ^ t * (Real.log (3 / 2)) ^ 2
            < (3 / 2 : ℝ) ^ t * (3 / 7 : ℝ) ^ 2 := by gcongr
        _ ≤ (2 : ℝ) ^ t * (3 / 7 : ℝ) ^ 2 := by gcongr
        _ = (2 : ℝ) ^ t * (9 / 49 : ℝ) := by norm_num
    have hB : (2 : ℝ) ^ t * (2 / 9 : ℝ) < (2 : ℝ) ^ t * (Real.log 2) ^ 2 / 2 := by
      calc
        (2 : ℝ) ^ t * (2 / 9 : ℝ) = (2 : ℝ) ^ t * ((2 / 3 : ℝ) ^ 2 / 2) := by norm_num
        _ < (2 : ℝ) ^ t * ((Real.log 2) ^ 2 / 2) := by gcongr
        _ = (2 : ℝ) ^ t * (Real.log 2) ^ 2 / 2 := by ring
    have h949 : (2 : ℝ) ^ t * (9 / 49 : ℝ) < (2 : ℝ) ^ t * (2 / 9 : ℝ) := by nlinarith
    linarith
  rw [← sub_pos]
  change 0 < g a
  by_contra hga
  push Not at hga
  have hg0 : g 0 = 0 := by simp [g]
  have hg1 : g 1 = 0 := by
    dsimp [g]
    norm_num
  have hc1_ex := exists_hasDerivAt_eq_slope g dg ha0
    (fun t _ => (hg_deriv t).continuousAt.continuousWithinAt)
    (fun t _ => hg_deriv t)
  obtain ⟨c₁, hc₁_mem, hc₁_eq⟩ := hc1_ex
  have hc2_ex := exists_hasDerivAt_eq_slope g dg ha1
    (fun t _ => (hg_deriv t).continuousAt.continuousWithinAt)
    (fun t _ => hg_deriv t)
  obtain ⟨c₂, hc₂_mem, hc₂_eq⟩ := hc2_ex
  have hc₁_le : dg c₁ ≤ 0 := by
    rw [hc₁_eq, hg0, sub_zero, sub_zero]
    exact div_nonpos_of_nonpos_of_nonneg hga ha0.le
  have hc₂_ge : 0 ≤ dg c₂ := by
    rw [hc₂_eq, hg1, zero_sub]
    exact div_nonneg (neg_nonneg.mpr hga) (sub_pos.mpr ha1).le
  have hc12 : c₁ < c₂ := lt_trans hc₁_mem.2 hc₂_mem.1
  have hc3_ex := exists_hasDerivAt_eq_slope dg ddg hc12
    (fun t _ => (hdg_deriv t).continuousAt.continuousWithinAt)
    (fun t _ => hdg_deriv t)
  obtain ⟨c₃, hc₃_mem, hc₃_eq⟩ := hc3_ex
  have hc₃_nonneg : 0 ≤ ddg c₃ := by
    rw [hc₃_eq]
    exact div_nonneg (sub_nonneg.mpr (le_trans hc₁_le hc₂_ge)) (sub_pos.mpr hc12).le
  have hc₃_pos : 0 ≤ c₃ := le_trans hc₁_mem.1.le hc₃_mem.1.le
  exact not_le_of_gt (hddg_neg c₃ hc₃_pos) hc₃_nonneg

private lemma one_add_mul_lt_rpow {a y : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hy0 : 0 < y) (hy1 : y ≤ 1 / 2) :
    1 + ((2 : ℝ) ^ a - 1) * y < (1 + y) ^ a := by
  have hconc : ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ => x ^ a) :=
    Real.concaveOn_rpow ha0.le ha1.le
  have ht1 : 0 ≤ 1 - 2 * y := by linarith
  have ht2 : 0 ≤ 2 * y := by linarith
  have hsum : (1 - 2 * y) + 2 * y = 1 := by ring
  have hcomb : (1 - 2 * y) • (1 : ℝ) + (2 * y) • (3 / 2 : ℝ) = 1 + y := by
    simp [smul_eq_mul]
    ring
  have hineq := hconc.2 (by norm_num : (1 : ℝ) ∈ Set.Ici (0 : ℝ))
    (by norm_num : (3 / 2 : ℝ) ∈ Set.Ici (0 : ℝ)) ht1 ht2 hsum
  simp only [smul_eq_mul, Real.one_rpow] at hineq
  rw [show (1 - 2 * y) * 1 + 2 * y * (3 / 2 : ℝ) = 1 + y by ring] at hineq
  have hstrict := rpow_three_halves_gt_avg ha0 ha1
  have hlin : 1 + ((2 : ℝ) ^ a - 1) * y < (1 - 2 * y) * 1 + 2 * y * ((3 / 2 : ℝ) ^ a) := by
    have hmul : 2 * y * ((1 + (2 : ℝ) ^ a) / 2) < 2 * y * ((3 / 2 : ℝ) ^ a) := by
      gcongr
    linarith
  exact lt_of_lt_of_le hlin hineq

private lemma negBinomCoeff_lt_rpow {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    ∀ k : ℕ, 2 ≤ k → negBinomCoeff ((2 : ℝ) ^ a) k < ((k : ℝ) + 1) ^ a
  | 0, hk => by omega
  | 1, hk => by omega
  | 2, _ => by
      have h32 := rpow_three_halves_gt_avg ha0 ha1
      have h2_pos : (0 : ℝ) < (2 : ℝ) ^ a := Real.rpow_pos_of_pos two_pos a
      have hmul : (2 : ℝ) ^ a * ((1 + (2 : ℝ) ^ a) / 2) < (2 : ℝ) ^ a * (3 / 2 : ℝ) ^ a := by
        gcongr
      have hrhs : (2 : ℝ) ^ a * (3 / 2 : ℝ) ^ a = ((2 : ℕ) + 1 : ℝ) ^ a := by
        rw [← Real.mul_rpow (by norm_num) (by norm_num)]
        norm_num
      have hlhs : (2 : ℝ) ^ a * ((1 + (2 : ℝ) ^ a) / 2) = negBinomCoeff ((2 : ℝ) ^ a) 2 := by
        simp [negBinomCoeff]
        ring
      rw [← hlhs, ← hrhs]
      exact hmul
  | k + 3, _ => by
      have ih := negBinomCoeff_lt_rpow ha0 ha1 (k + 2) (by omega)
      have hstep := negBinomCoeff_step ((2 : ℝ) ^ a) (k + 2)
      have h2a_pos : (0 : ℝ) < (2 : ℝ) ^ a := Real.rpow_pos_of_pos two_pos a
      have hk_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) + 1 := by positivity
      have hk_cast : ((k + 3 : ℕ) : ℝ) + 1 = ((k + 2 : ℕ) : ℝ) + 2 := by push_cast; ring
      have hy0 : (0 : ℝ) < (((k + 2 : ℕ) : ℝ) + 1)⁻¹ := inv_pos.mpr hk_pos
      have hy1 : (((k + 2 : ℕ) : ℝ) + 1)⁻¹ ≤ 1 / 2 := by
        rw [inv_le_comm₀ hk_pos (by norm_num)]
        push_cast
        linarith
      have hratio := one_add_mul_lt_rpow ha0 ha1 hy0 hy1
      have hlhs_eq : 1 + ((2 : ℝ) ^ a - 1) * (((k + 2 : ℕ) : ℝ) + 1)⁻¹ =
          ((2 : ℝ) ^ a + ((k + 2 : ℕ) : ℝ)) / (((k + 2 : ℕ) : ℝ) + 1) := by
        field_simp [hk_pos.ne']
        ring
      have hrhs_eq : 1 + (((k + 2 : ℕ) : ℝ) + 1)⁻¹ =
          (((k + 3 : ℕ) : ℝ) + 1) / (((k + 2 : ℕ) : ℝ) + 1) := by
        rw [hk_cast]
        field_simp [hk_pos.ne']
        ring
      rw [hlhs_eq, hrhs_eq] at hratio
      have hcoe : negBinomCoeff ((2 : ℝ) ^ a) (k + 3) =
          negBinomCoeff ((2 : ℝ) ^ a) (k + 2) *
            (((2 : ℝ) ^ a + ((k + 2 : ℕ) : ℝ)) / (((k + 2 : ℕ) : ℝ) + 1)) := by
        dsimp [negBinomCoeff]
        push_cast
        ring
      have hpos_rat : (0 : ℝ) < ((2 : ℝ) ^ a + ((k + 2 : ℕ) : ℝ)) / (((k + 2 : ℕ) : ℝ) + 1) := by
        positivity
      rw [hcoe]
      calc
        negBinomCoeff ((2 : ℝ) ^ a) (k + 2) *
            (((2 : ℝ) ^ a + ((k + 2 : ℕ) : ℝ)) / (((k + 2 : ℕ) : ℝ) + 1))
            < (((k + 2 : ℕ) : ℝ) + 1) ^ a *
                (((2 : ℝ) ^ a + ((k + 2 : ℕ) : ℝ)) / (((k + 2 : ℕ) : ℝ) + 1)) := by
                  gcongr
        _ < (((k + 2 : ℕ) : ℝ) + 1) ^ a *
              ((((k + 3 : ℕ) : ℝ) + 1) / (((k + 2 : ℕ) : ℝ) + 1)) ^ a := by
                gcongr
        _ = (((k + 3 : ℕ) : ℝ) + 1) ^ a := by
              rw [← Real.mul_rpow hk_pos.le (by positivity)]
              congr 1
              field_simp [hk_pos.ne']

private lemma poly_deriv_identity (α t : ℝ) :
    ∀ N : ℕ,
      -α * (∑ k ∈ Finset.range (N + 1), negBinomCoeff α k * t ^ k) +
          (1 - t) * (∑ k ∈ Finset.range (N + 1), negBinomCoeff α k * ((k : ℝ) * t ^ (k - 1))) =
        -(α + (N : ℝ)) * negBinomCoeff α N * t ^ N
  | 0 => by
      simp [negBinomCoeff]
  | N + 1 => by
      have ih := poly_deriv_identity α t N
      have hA : ∑ k ∈ Finset.range (N + 2), negBinomCoeff α k * t ^ k =
          (∑ k ∈ Finset.range (N + 1), negBinomCoeff α k * t ^ k) +
            negBinomCoeff α (N + 1) * t ^ (N + 1) :=
        Finset.sum_range_succ _ (N + 1)
      have hB : ∑ k ∈ Finset.range (N + 2), negBinomCoeff α k * ((k : ℝ) * t ^ (k - 1)) =
          (∑ k ∈ Finset.range (N + 1), negBinomCoeff α k * ((k : ℝ) * t ^ (k - 1))) +
            negBinomCoeff α (N + 1) * (((N + 1 : ℕ) : ℝ) * t ^ N) := by
        simpa using Finset.sum_range_succ
          (fun k => negBinomCoeff α k * ((k : ℝ) * t ^ (k - 1))) (N + 1)
      change -α * ∑ k ∈ Finset.range (N + 2), negBinomCoeff α k * t ^ k +
          (1 - t) * ∑ k ∈ Finset.range (N + 2), negBinomCoeff α k * ((k : ℝ) * t ^ (k - 1)) =
        -(α + ((N + 1 : ℕ) : ℝ)) * negBinomCoeff α (N + 1) * t ^ (N + 1)
      rw [hA, hB]
      have hstep := negBinomCoeff_step α N
      push_cast
      calc
        -α * ((∑ k ∈ Finset.range (N + 1), negBinomCoeff α k * t ^ k) +
              negBinomCoeff α (N + 1) * t ^ (N + 1)) +
            (1 - t) * ((∑ k ∈ Finset.range (N + 1),
              negBinomCoeff α k * ((k : ℝ) * t ^ (k - 1))) +
              negBinomCoeff α (N + 1) * (((N : ℝ) + 1) * t ^ N))
            = (-α * (∑ k ∈ Finset.range (N + 1), negBinomCoeff α k * t ^ k) +
                (1 - t) * (∑ k ∈ Finset.range (N + 1),
                  negBinomCoeff α k * ((k : ℝ) * t ^ (k - 1)))) -
              α * negBinomCoeff α (N + 1) * t ^ (N + 1) +
              (1 - t) * (((N : ℝ) + 1) * negBinomCoeff α (N + 1)) * t ^ N := by ring
        _ = -(α + (N : ℝ)) * negBinomCoeff α N * t ^ N -
              α * negBinomCoeff α (N + 1) * t ^ (N + 1) +
              (1 - t) * ((α + (N : ℝ)) * negBinomCoeff α N) * t ^ N := by
                rw [ih, hstep]
        _ = -(α + ((N : ℝ) + 1)) * negBinomCoeff α (N + 1) * t ^ (N + 1) := by
              calc
                -(α + (N : ℝ)) * negBinomCoeff α N * t ^ N -
                    α * negBinomCoeff α (N + 1) * t ^ (N + 1) +
                    (1 - t) * ((α + (N : ℝ)) * negBinomCoeff α N) * t ^ N
                    = -((α + (N : ℝ)) * negBinomCoeff α N) * t ^ (N + 1) -
                        α * negBinomCoeff α (N + 1) * t ^ (N + 1) := by ring
                _ = -(((N : ℝ) + 1) * negBinomCoeff α (N + 1)) * t ^ (N + 1) -
                        α * negBinomCoeff α (N + 1) * t ^ (N + 1) := by
                      rw [hstep]
                _ = -(α + ((N : ℝ) + 1)) * negBinomCoeff α (N + 1) * t ^ (N + 1) := by ring

private lemma quad_mul_half_pow_le : ∀ N : ℕ,
    (2 + (N : ℝ)) * ((N : ℝ) + 1) * (1 / 2 : ℝ) ^ (N + 1) ≤ 16 * (3 / 4 : ℝ) ^ N
  | 0 => by norm_num
  | 1 => by norm_num
  | 2 => by norm_num
  | 3 => by norm_num
  | N + 4 => by
      have ih := quad_mul_half_pow_le (N + 3)
      have hstep_lin : (2 + ((N + 4 : ℕ) : ℝ)) * (((N + 4 : ℕ) : ℝ) + 1) * (1 / 2 : ℝ) ≤
          (3 / 4 : ℝ) * ((2 + ((N + 3 : ℕ) : ℝ)) * (((N + 3 : ℕ) : ℝ) + 1)) := by
        push_cast
        nlinarith
      have hpow_pos : 0 ≤ (1 / 2 : ℝ) ^ ((N + 3) + 1) := by positivity
      have hpow_le : (2 + ((N + 4 : ℕ) : ℝ)) * (((N + 4 : ℕ) : ℝ) + 1) *
            (1 / 2 : ℝ) ^ ((N + 4) + 1) ≤
          (3 / 4 : ℝ) * ((2 + ((N + 3 : ℕ) : ℝ)) * (((N + 3 : ℕ) : ℝ) + 1) *
            (1 / 2 : ℝ) ^ ((N + 3) + 1)) := by
        calc
          (2 + ((N + 4 : ℕ) : ℝ)) * (((N + 4 : ℕ) : ℝ) + 1) * (1 / 2 : ℝ) ^ ((N + 4) + 1)
              = ((2 + ((N + 4 : ℕ) : ℝ)) * (((N + 4 : ℕ) : ℝ) + 1) * (1 / 2 : ℝ)) *
                  (1 / 2 : ℝ) ^ ((N + 3) + 1) := by
                rw [show (N + 4) + 1 = ((N + 3) + 1) + 1 by omega, pow_succ]
                ring
          _ ≤ ((3 / 4 : ℝ) * ((2 + ((N + 3 : ℕ) : ℝ)) * (((N + 3 : ℕ) : ℝ) + 1))) *
                (1 / 2 : ℝ) ^ ((N + 3) + 1) := by
                gcongr
          _ = (3 / 4 : ℝ) * ((2 + ((N + 3 : ℕ) : ℝ)) * (((N + 3 : ℕ) : ℝ) + 1) *
                (1 / 2 : ℝ) ^ ((N + 3) + 1)) := by ring
      calc
        (2 + ((N + 4 : ℕ) : ℝ)) * (((N + 4 : ℕ) : ℝ) + 1) * (1 / 2 : ℝ) ^ ((N + 4) + 1)
            ≤ (3 / 4 : ℝ) * ((2 + ((N + 3 : ℕ) : ℝ)) * (((N + 3 : ℕ) : ℝ) + 1) *
                (1 / 2 : ℝ) ^ ((N + 3) + 1)) := hpow_le
        _ ≤ (3 / 4 : ℝ) * (16 * (3 / 4 : ℝ) ^ (N + 3)) := by gcongr
        _ = 16 * (3 / 4 : ℝ) ^ (N + 4) := by
              rw [pow_succ]
              ring

private lemma one_sub_rpow_mul_negBinom_tendsto {α x : ℝ} (hα1 : 1 < α) (hα2 : α < 2)
    (hx0 : 0 < x) (hx1 : x ≤ 1 / 2) :
    Tendsto
      (fun N : ℕ => (1 - x) ^ α * ∑ k ∈ Finset.range (N + 1), negBinomCoeff α k * x ^ k)
      atTop (𝓝 1) := by
  have hbound : ∀ N : ℕ,
      |(1 - x) ^ α * (∑ k ∈ Finset.range (N + 1), negBinomCoeff α k * x ^ k) - 1| ≤
        (2 + (N : ℝ)) * ((N : ℝ) + 1) * (1 / 2 : ℝ) ^ (N + 1) := by
    intro N
    let P : ℝ → ℝ := fun t => ∑ k ∈ Finset.range (N + 1), negBinomCoeff α k * t ^ k
    let H : ℝ → ℝ := fun t => (1 - t) ^ α * P t
    let dH : ℝ → ℝ := fun t =>
      -(α + (N : ℝ)) * negBinomCoeff α N * t ^ N * (1 - t) ^ (α - 1)
    have hH_deriv : ∀ t ∈ Set.Icc (0 : ℝ) x, HasDerivAt H (dH t) t := by
      intro t ht
      have ht1 : 0 < 1 - t := by linarith [ht.2]
      have h1 : HasDerivAt (fun s : ℝ => (1 - s) ^ α) (-α * (1 - t) ^ (α - 1)) t := by
        have hsub : HasDerivAt (fun s : ℝ => 1 - s) (-1 : ℝ) t :=
          ((hasDerivAt_id' t).const_sub (1 : ℝ)).congr_deriv (by ring)
        exact (hsub.rpow_const (Or.inl ht1.ne')).congr_deriv (by ring)
      have hP : HasDerivAt P
          (∑ k ∈ Finset.range (N + 1), negBinomCoeff α k * ((k : ℝ) * t ^ (k - 1))) t := by
        exact HasDerivAt.fun_sum fun k _ => (hasDerivAt_pow k t).const_mul (negBinomCoeff α k)
      have hmul := h1.mul hP
      have hrel : (1 - t) ^ α = (1 - t) * (1 - t) ^ (α - 1) := by
        have hpow : (1 - t) ^ (α - 1) * (1 - t) ^ (1 : ℝ) = (1 - t) ^ α := by
          rw [← Real.rpow_add ht1]
          ring_nf
        rw [Real.rpow_one] at hpow
        linarith
      refine hmul.congr_deriv ?_
      dsimp [dH, P]
      rw [hrel]
      have hid := poly_deriv_identity α t N
      calc
        -α * (1 - t) ^ (α - 1) * ∑ k ∈ Finset.range (N + 1), negBinomCoeff α k * t ^ k +
            (1 - t) * (1 - t) ^ (α - 1) *
              ∑ k ∈ Finset.range (N + 1), negBinomCoeff α k * ((k : ℝ) * t ^ (k - 1))
            = (1 - t) ^ (α - 1) *
                (-α * ∑ k ∈ Finset.range (N + 1), negBinomCoeff α k * t ^ k +
                  (1 - t) *
                    ∑ k ∈ Finset.range (N + 1), negBinomCoeff α k * ((k : ℝ) * t ^ (k - 1))) := by
              ring
        _ = (1 - t) ^ (α - 1) * (-(α + (N : ℝ)) * negBinomCoeff α N * t ^ N) := by
              rw [hid]
        _ = -(α + (N : ℝ)) * negBinomCoeff α N * t ^ N * (1 - t) ^ (α - 1) := by
              ring
    have hslope := exists_hasDerivAt_eq_slope H dH hx0
      (fun t ht => (hH_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht => hH_deriv t ⟨ht.1.le, ht.2.le⟩)
    obtain ⟨c, hc_mem, hc_eq⟩ := hslope
    have hH0 : H 0 = 1 := by
      dsimp [H, P]
      have hsum0 : ∑ k ∈ Finset.range (N + 1), negBinomCoeff α k * (0 : ℝ) ^ k = 1 := by
        rw [Finset.sum_eq_single 0]
        · simp [negBinomCoeff]
        · intro k _ hk0
          simp [zero_pow hk0]
        · intro hk0
          exact False.elim (hk0 (Finset.mem_range.mpr (Nat.succ_pos N)))
      rw [hsum0]
      norm_num
    have hdiff : H x - 1 = dH c * x := by
      have := hc_eq
      rw [hH0, sub_zero] at this
      field_simp [hx0.ne'] at this ⊢
      linarith
    have hc_0 : 0 ≤ c := hc_mem.1.le
    have hc_le : c ≤ 1 / 2 := le_trans hc_mem.2.le hx1
    have hc1_le : 1 - c ≤ 1 := by linarith
    have hc1_pos : 0 < 1 - c := by linarith
    have hrpow_le : (1 - c) ^ (α - 1) ≤ 1 :=
      Real.rpow_le_one hc1_pos.le hc1_le (by linarith)
    have hcoeff_pos : 0 ≤ negBinomCoeff α N := (negBinomCoeff_pos (by linarith) N).le
    have hcoeff_le : negBinomCoeff α N ≤ (N : ℝ) + 1 := negBinomCoeff_le (by linarith) hα2.le N
    have hcN_le : c ^ N ≤ (1 / 2 : ℝ) ^ N := pow_le_pow_left₀ hc_0 hc_le N
    have habs : |dH c| ≤ (2 + (N : ℝ)) * ((N : ℝ) + 1) * (1 / 2 : ℝ) ^ N := by
      dsimp [dH]
      rw [abs_mul, abs_mul, abs_mul, abs_neg]
      have h1 : |α + (N : ℝ)| ≤ 2 + (N : ℝ) := by
        rw [abs_of_nonneg (by positivity)]
        linarith
      have h2 : |negBinomCoeff α N| ≤ (N : ℝ) + 1 := by
        rw [abs_of_nonneg hcoeff_pos]
        exact hcoeff_le
      have h3 : |c ^ N| ≤ (1 / 2 : ℝ) ^ N := by
        rw [abs_of_nonneg (pow_nonneg hc_0 N)]
        exact hcN_le
      have h4 : |(1 - c) ^ (α - 1)| ≤ 1 := by
        rw [abs_of_nonneg (Real.rpow_nonneg hc1_pos.le _)]
        exact hrpow_le
      calc
        |α + (N : ℝ)| * |negBinomCoeff α N| * |c ^ N| * |(1 - c) ^ (α - 1)|
            ≤ (2 + (N : ℝ)) * ((N : ℝ) + 1) * (1 / 2 : ℝ) ^ N * 1 := by
              gcongr
        _ = (2 + (N : ℝ)) * ((N : ℝ) + 1) * (1 / 2 : ℝ) ^ N := by ring
    change |H x - 1| ≤ _
    rw [hdiff, abs_mul, abs_of_pos hx0]
    calc
      |dH c| * x ≤ ((2 + (N : ℝ)) * ((N : ℝ) + 1) * (1 / 2 : ℝ) ^ N) * (1 / 2) := by
        gcongr
      _ = (2 + (N : ℝ)) * ((N : ℝ) + 1) * (1 / 2 : ℝ) ^ (N + 1) := by
        rw [pow_succ]
        ring
  have hzero : Tendsto (fun N : ℕ => (2 + (N : ℝ)) * ((N : ℝ) + 1) * (1 / 2 : ℝ) ^ (N + 1))
      atTop (𝓝 0) := by
    have hq' : Tendsto (fun N : ℕ => (16 : ℝ) * (3 / 4 : ℝ) ^ N) atTop (𝓝 0) := by
      simpa using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num)).const_mul
          (16 : ℝ)
    exact squeeze_zero (fun N => by positivity) quad_mul_half_pow_le hq'
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun N => norm_nonneg _) (fun N => ?_) hzero
  simpa [Real.norm_eq_abs] using hbound N

private lemma linear_le_pow_three_halves : ∀ k : ℕ, (k : ℝ) + 1 ≤ 2 * (3 / 2 : ℝ) ^ k
  | 0 => by norm_num
  | 1 => by norm_num
  | k + 2 => by
      have ih := linear_le_pow_three_halves (k + 1)
      have hk : (k + 2 : ℝ) + 1 ≤ (3 / 2 : ℝ) * ((k + 1 : ℝ) + 1) := by linarith
      calc
        ((k + 2 : ℕ) : ℝ) + 1 = (k + 2 : ℝ) + 1 := by push_cast; ring
        _ ≤ (3 / 2 : ℝ) * ((k + 1 : ℝ) + 1) := hk
        _ ≤ (3 / 2 : ℝ) * (2 * (3 / 2 : ℝ) ^ (k + 1)) := by
              gcongr
              simpa [Nat.cast_add, Nat.cast_one] using ih
        _ = 2 * (3 / 2 : ℝ) ^ (k + 2) := by
              rw [pow_succ]
              ring

private lemma summable_euler_series {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (p : Nat.Primes) :
    Summable (fun k : ℕ => ((k : ℝ) + 1) ^ a / ((p : ℕ) : ℝ) ^ k) := by
  have hp2 : (2 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast p.prop.two_le
  have hx0 : 0 < ((p : ℕ) : ℝ)⁻¹ := inv_pos.mpr (by linarith)
  have hx1 : ((p : ℕ) : ℝ)⁻¹ ≤ 1 / 2 := by
    have h := inv_anti₀ (by norm_num : (0 : ℝ) < 2) hp2
    norm_num at h ⊢
    exact h
  have hgeom : Summable (fun k : ℕ => 2 * (3 / 4 : ℝ) ^ k) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 2
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hgeom
  rw [div_eq_mul_inv, ← inv_pow]
  have h1 : ((k : ℝ) + 1) ^ a ≤ (k : ℝ) + 1 :=
    Real.rpow_le_self_of_one_le (by linarith) ha1.le
  have h2 : (k : ℝ) + 1 ≤ 2 * (3 / 2 : ℝ) ^ k := linear_le_pow_three_halves k
  have h3 : ((p : ℕ) : ℝ)⁻¹ ^ k ≤ (1 / 2 : ℝ) ^ k :=
    pow_le_pow_left₀ hx0.le hx1 k
  calc
    ((k : ℝ) + 1) ^ a * (((p : ℕ) : ℝ)⁻¹ ^ k)
        ≤ (2 * (3 / 2 : ℝ) ^ k) * ((1 / 2 : ℝ) ^ k) := by
          gcongr
          exact le_trans h1 h2
    _ = 2 * (3 / 4 : ℝ) ^ k := by
          rw [mul_assoc, ← mul_pow]
          norm_num

private lemma one_lt_eulerFactor {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (p : Nat.Primes) :
    1 < eulerFactor a p := by
  have hp2 : (2 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast p.prop.two_le
  have hx0 : 0 < ((p : ℕ) : ℝ)⁻¹ := inv_pos.mpr (by linarith)
  have hx1 : ((p : ℕ) : ℝ)⁻¹ ≤ 1 / 2 := by
    have h := inv_anti₀ (by norm_num : (0 : ℝ) < 2) hp2
    norm_num at h ⊢
    exact h
  set x : ℝ := ((p : ℕ) : ℝ)⁻¹
  set α : ℝ := (2 : ℝ) ^ a
  have hα1 : 1 < α := Real.one_lt_rpow (by norm_num) ha0
  have hα2 : α < 2 := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) ha1
  have h1x_pos : 0 < 1 - x := by linarith
  have hpref_pos : 0 < (1 - x) ^ α := Real.rpow_pos_of_pos h1x_pos α
  have hsum := summable_euler_series ha0 ha1 p
  let δ : ℝ := (((2 : ℕ) : ℝ) + 1) ^ a * x ^ 2 - negBinomCoeff α 2 * x ^ 2
  have hδ_pos : 0 < δ := by
    have hlt := negBinomCoeff_lt_rpow ha0 ha1 2 (by omega)
    have hx2 : 0 < x ^ 2 := pow_pos hx0 2
    dsimp [δ]
    rw [← sub_mul]
    exact mul_pos (sub_pos.mpr (by simpa [α] using hlt)) hx2
  have hcomp : ∀ N : ℕ, 2 ≤ N →
      (1 - x) ^ α * (∑ k ∈ Finset.range (N + 1), negBinomCoeff α k * x ^ k) +
          (1 - x) ^ α * δ ≤ eulerFactor a p := by
    intro N hN
    have hP_le : (∑ k ∈ Finset.range (N + 1), negBinomCoeff α k * x ^ k) + δ ≤
        ∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) ^ a * x ^ k := by
      have hterm : ∀ k ∈ Finset.range (N + 1),
          (if k = 2 then negBinomCoeff α 2 * x ^ 2 + δ else negBinomCoeff α k * x ^ k) ≤
            ((k : ℝ) + 1) ^ a * x ^ k := by
        intro k hk
        by_cases hk0 : k = 0
        · subst hk0; simp [negBinomCoeff]
        · by_cases hk1 : k = 1
          · subst hk1; simp [negBinomCoeff, α]; norm_num
          · by_cases hk2 : k = 2
            · subst hk2; simp [δ]
            · simp only [hk2, ↓reduceIte]
              have hkge : 2 ≤ k := by omega
              have hlt := negBinomCoeff_lt_rpow ha0 ha1 k hkge
              gcongr
      have hsum_ite : ∑ k ∈ Finset.range (N + 1),
          (if k = 2 then negBinomCoeff α 2 * x ^ 2 + δ else negBinomCoeff α k * x ^ k) =
          (∑ k ∈ Finset.range (N + 1), negBinomCoeff α k * x ^ k) + δ := by
        have h2mem : 2 ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
        have : ∀ k ∈ Finset.range (N + 1),
            (if k = 2 then negBinomCoeff α 2 * x ^ 2 + δ else negBinomCoeff α k * x ^ k) =
              negBinomCoeff α k * x ^ k + (if k = 2 then δ else 0) := by
          intro k _
          split_ifs with hk
          · subst hk; ring
          · ring
        rw [Finset.sum_congr rfl this, Finset.sum_add_distrib]
        simp [h2mem]
      rw [← hsum_ite]
      exact Finset.sum_le_sum hterm
    have hS_le : (∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) ^ a * x ^ k) ≤
        ∑' k : ℕ, ((k : ℝ) + 1) ^ a / ((p : ℕ) : ℝ) ^ k := by
      have hconv : ∀ k : ℕ, ((k : ℝ) + 1) ^ a * x ^ k = ((k : ℝ) + 1) ^ a / ((p : ℕ) : ℝ) ^ k := by
        intro k
        rw [div_eq_mul_inv, ← inv_pow]
      simp_rw [hconv]
      exact hsum.sum_le_tsum (Finset.range (N + 1)) (fun k _ => by positivity)
    have hmul := mul_le_mul_of_nonneg_left (le_trans hP_le hS_le) hpref_pos.le
    dsimp [eulerFactor]
    linarith
  have htend := one_sub_rpow_mul_negBinom_tendsto hα1 hα2 hx0 hx1
  have hlim : Tendsto
      (fun N : ℕ => (1 - x) ^ α * (∑ k ∈ Finset.range (N + 1), negBinomCoeff α k * x ^ k) +
        (1 - x) ^ α * δ)
      atTop (𝓝 (1 + (1 - x) ^ α * δ)) :=
    htend.add_const ((1 - x) ^ α * δ)
  have hle : 1 + (1 - x) ^ α * δ ≤ eulerFactor a p := by
    refine le_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop 2] with N hN
    exact hcomp N hN
  nlinarith [mul_pos hpref_pos hδ_pos]

private lemma one_sub_rpow_le_quadratic {α x : ℝ} (hα1 : 1 < α) (hα2 : α < 2)
    (hx0 : 0 < x) (hx1 : x ≤ 1 / 2) :
    (1 - x) ^ α ≤ 1 - α * x + x ^ 2 := by
  let ψ : ℝ → ℝ := fun t => (1 - t) ^ α - (1 - α * t + (α / 2) * t ^ 2)
  let dψ : ℝ → ℝ := fun t => α * ((1 - t) - (1 - t) ^ (α - 1))
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) x, HasDerivAt ψ (dψ t) t := by
    intro t ht
    have ht1 : 0 < 1 - t := by linarith [ht.2]
    have h1 : HasDerivAt (fun s : ℝ => (1 - s) ^ α) (-α * (1 - t) ^ (α - 1)) t := by
      have hsub : HasDerivAt (fun s : ℝ => 1 - s) (-1 : ℝ) t :=
        ((hasDerivAt_id' t).const_sub (1 : ℝ)).congr_deriv (by ring)
      exact (hsub.rpow_const (Or.inl ht1.ne')).congr_deriv (by ring)
    have h2 : HasDerivAt (fun s : ℝ => 1 - α * s + (α / 2) * s ^ 2) (-α + α * t) t := by
      have ha : HasDerivAt (fun s : ℝ => α * s) α t := by
        simpa using (hasDerivAt_id' t).const_mul α
      have hb : HasDerivAt (fun s : ℝ => (α / 2) * s ^ 2) (α * t) t :=
        ((hasDerivAt_pow 2 t).const_mul (α / 2)).congr_deriv (by ring)
      exact (((hasDerivAt_const t (1 : ℝ)).sub ha).add hb).congr_deriv (by ring)
    exact (h1.sub h2).congr_deriv (by dsimp [dψ]; ring)
  have hslope := exists_hasDerivAt_eq_slope ψ dψ hx0
    (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
    (fun t ht => hderiv t ⟨ht.1.le, ht.2.le⟩)
  obtain ⟨c, hc_mem, hc_eq⟩ := hslope
  have hc1_pos : 0 < 1 - c := by linarith [hc_mem.2]
  have hc1_le : 1 - c ≤ 1 := by linarith [hc_mem.1]
  have hrpow : (1 - c) ^ (1 : ℝ) ≤ (1 - c) ^ (α - 1) :=
    Real.rpow_le_rpow_of_exponent_ge hc1_pos hc1_le (by linarith)
  rw [Real.rpow_one] at hrpow
  have hdψ_nonpos : dψ c ≤ 0 := by
    dsimp [dψ]
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (sub_nonpos.mpr hrpow)
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  have hψx_le : ψ x ≤ 0 := by
    have : (ψ x - ψ 0) / (x - 0) ≤ 0 := hc_eq ▸ hdψ_nonpos
    rw [hψ0, sub_zero, sub_zero, div_le_iff₀ hx0] at this
    linarith
  have hαx : (α / 2) * x ^ 2 ≤ x ^ 2 := by
    have hxsq : 0 ≤ x ^ 2 := sq_nonneg x
    nlinarith
  dsimp [ψ] at hψx_le
  linarith

private lemma euler_series_le_quadratic {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (p : Nat.Primes) :
    ∑' k : ℕ, ((k : ℝ) + 1) ^ a / ((p : ℕ) : ℝ) ^ k ≤
      1 + (2 : ℝ) ^ a * ((p : ℕ) : ℝ)⁻¹ + 16 * ((p : ℕ) : ℝ)⁻¹ ^ 2 := by
  have hp2 : (2 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast p.prop.two_le
  set x : ℝ := ((p : ℕ) : ℝ)⁻¹
  have hx0 : 0 < x := inv_pos.mpr (by linarith)
  have hx1 : x ≤ 1 / 2 := by
    dsimp [x]
    have h := inv_anti₀ (by norm_num : (0 : ℝ) < 2) hp2
    norm_num at h ⊢
    exact h
  have hsum := summable_euler_series ha0 ha1 p
  have hsplit := (hsum.sum_add_tsum_nat_add 2).symm
  have hinit : ∑ i ∈ Finset.range 2, ((i : ℝ) + 1) ^ a / ((p : ℕ) : ℝ) ^ i =
      1 + (2 : ℝ) ^ a * x := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp [x, div_eq_mul_inv]
    norm_num
  have htail_sum : Summable (fun k : ℕ => 4 * x ^ 2 * (3 / 4 : ℝ) ^ k) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (4 * x ^ 2)
  have htail_le : ∑' k : ℕ, (((k + 2 : ℕ) : ℝ) + 1) ^ a / ((p : ℕ) : ℝ) ^ (k + 2) ≤
      16 * x ^ 2 := by
    have hle_pt : ∀ k : ℕ,
        (((k + 2 : ℕ) : ℝ) + 1) ^ a / ((p : ℕ) : ℝ) ^ (k + 2) ≤
          4 * x ^ 2 * (3 / 4 : ℝ) ^ k := by
      intro k
      rw [div_eq_mul_inv, ← inv_pow]
      change (((k + 2 : ℕ) : ℝ) + 1) ^ a * x ^ (k + 2) ≤ 4 * x ^ 2 * (3 / 4 : ℝ) ^ k
      have h1 : (((k + 2 : ℕ) : ℝ) + 1) ^ a ≤ (k : ℝ) + 3 := by
        have hbase : (1 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) + 1 := by
          push_cast
          linarith
        have hle := Real.rpow_le_self_of_one_le hbase ha1.le
        push_cast at hle ⊢
        linarith
      have h2 : (k : ℝ) + 3 ≤ 4 * (3 / 2 : ℝ) ^ k := by
        have hk := linear_le_pow_three_halves k
        have h32 : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        linarith
      have hxpow : x ^ (k + 2) = x ^ 2 * x ^ k := by ring
      have hxk : x ^ k ≤ (1 / 2 : ℝ) ^ k := pow_le_pow_left₀ hx0.le hx1 k
      rw [hxpow]
      calc
        (((k + 2 : ℕ) : ℝ) + 1) ^ a * (x ^ 2 * x ^ k)
            ≤ (4 * (3 / 2 : ℝ) ^ k) * (x ^ 2 * (1 / 2 : ℝ) ^ k) := by
              gcongr
              exact le_trans h1 h2
        _ = 4 * x ^ 2 * ((3 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k) := by ring
        _ = 4 * x ^ 2 * (3 / 4 : ℝ) ^ k := by
              congr 1
              rw [← mul_pow]
              norm_num
    have htsum_le := Summable.tsum_le_tsum hle_pt (hsum.comp_injective (add_left_injective 2))
      htail_sum
    have hgeom : ∑' k : ℕ, 4 * x ^ 2 * (3 / 4 : ℝ) ^ k = 16 * x ^ 2 := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      ring
    linarith
  rw [hsplit, hinit] at *
  have : ∑' i : ℕ, (((i + 2 : ℕ) : ℝ) + 1) ^ a / ((p : ℕ) : ℝ) ^ (i + 2) ≤ 16 * x ^ 2 := by
    simpa [Nat.cast_add] using htail_le
  linarith

private lemma eulerFactor_le_one_add_bound {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (p : Nat.Primes) :
    eulerFactor a p ≤ 1 + 25 * ((p : ℕ) : ℝ)⁻¹ ^ 2 := by
  have hp2 : (2 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast p.prop.two_le
  set x : ℝ := ((p : ℕ) : ℝ)⁻¹
  set α : ℝ := (2 : ℝ) ^ a
  have hx0 : 0 < x := inv_pos.mpr (by linarith)
  have hx1 : x ≤ 1 / 2 := by
    dsimp [x]
    have h := inv_anti₀ (by norm_num : (0 : ℝ) < 2) hp2
    norm_num at h ⊢
    exact h
  have hα1 : 1 < α := Real.one_lt_rpow (by norm_num) ha0
  have hα2 : α < 2 := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) ha1
  have hA := one_sub_rpow_le_quadratic hα1 hα2 hx0 hx1
  have hB := euler_series_le_quadratic ha0 ha1 p
  have hA_nonneg : 0 ≤ (1 - x) ^ α := Real.rpow_nonneg (by linarith) α
  have hprod : eulerFactor a p ≤ (1 - α * x + x ^ 2) * (1 + α * x + 16 * x ^ 2) := by
    dsimp [eulerFactor]
    exact mul_le_mul hA hB (tsum_nonneg (fun k => by positivity)) (le_trans hA_nonneg hA)
  have h1 : x ^ 4 ≤ (1 / 4 : ℝ) * x ^ 2 := by
    have hxsq : x ^ 2 ≤ 1 / 4 := by nlinarith
    have hx2_nonneg : 0 ≤ x ^ 2 := sq_nonneg x
    calc
      x ^ 4 = x ^ 2 * x ^ 2 := by ring
      _ ≤ (1 / 4 : ℝ) * x ^ 2 := by gcongr
  have h2 : 0 ≤ α ^ 2 * x ^ 2 := by positivity
  have h3 : 0 ≤ 15 * α * x ^ 3 := by positivity
  have halg : (1 - α * x + x ^ 2) * (1 + α * x + 16 * x ^ 2) =
      1 + 17 * x ^ 2 + 16 * x ^ 4 - α ^ 2 * x ^ 2 - 15 * α * x ^ 3 := by ring
  have hsq : 0 ≤ x ^ 2 := sq_nonneg x
  linarith

/-- For `0 < a < 1`, the Euler product defining `divisorMomentConstant a` is multipliable
and satisfies `(Real.Gamma (2 ^ a))⁻¹ < divisorMomentConstant a`. -/
theorem OMA.solution : type_of% @OMA.S_mo_354503.main := by
  intro a ha0 ha1
  have hf_gt : ∀ p : Nat.Primes, 1 < eulerFactor a p :=
    fun p => one_lt_eulerFactor ha0 ha1 p
  have hf_pos : ∀ p : Nat.Primes, 0 < eulerFactor a p :=
    fun p => lt_trans one_pos (hf_gt p)
  have hsum_nat : Summable (fun n : ℕ => (25 : ℝ) * ((n : ℝ) ^ (2 : ℝ))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr one_lt_two).mul_left 25
  have hsum_primes : Summable (fun p : Nat.Primes => (25 : ℝ) * ((p : ℕ) : ℝ)⁻¹ ^ 2) := by
    have hinj : Function.Injective (Subtype.val : Nat.Primes → ℕ) := Subtype.val_injective
    have hcomp := hsum_nat.comp_injective hinj
    refine hcomp.congr (fun p => ?_)
    dsimp [Function.comp]
    rw [Real.rpow_two, inv_pow]
  have hslog : Summable (fun p : Nat.Primes => Real.log (eulerFactor a p)) := by
    refine Summable.of_nonneg_of_le (fun p => Real.log_nonneg (hf_gt p).le) (fun p => ?_) hsum_primes
    calc
      Real.log (eulerFactor a p)
          ≤ eulerFactor a p - 1 := Real.log_le_sub_one_of_pos (hf_pos p)
      _ ≤ 25 * ((p : ℕ) : ℝ)⁻¹ ^ 2 := by
            linarith [eulerFactor_le_one_add_bound ha0 ha1 p]
  let L : ℝ := ∑' p : Nat.Primes, Real.log (eulerFactor a p)
  have hsum : HasSum (fun p : Nat.Primes => Real.log (eulerFactor a p)) L :=
    hslog.hasSum
  have hprod : HasProd (eulerFactor a) (Real.exp L) := by
    change Tendsto (fun s : Finset Nat.Primes => ∏ p ∈ s, eulerFactor a p) atTop (𝓝 (Real.exp L))
    have hcont : Tendsto (fun s : Finset Nat.Primes =>
        Real.exp (∑ p ∈ s, Real.log (eulerFactor a p))) atTop (𝓝 (Real.exp L)) :=
      (Real.continuous_exp.tendsto L).comp hsum
    have hfun : (fun s : Finset Nat.Primes =>
          Real.exp (∑ p ∈ s, Real.log (eulerFactor a p))) =
        (fun s : Finset Nat.Primes => ∏ p ∈ s, eulerFactor a p) := by
      ext s
      rw [Real.exp_sum]
      refine Finset.prod_congr rfl (fun p _ => ?_)
      exact Real.exp_log (hf_pos p)
    simpa [hfun] using hcont
  refine ⟨⟨Real.exp L, hprod⟩, ?_⟩
  let p₂ : Nat.Primes := ⟨2, Nat.prime_two⟩
  have hp₂_pos : 0 < Real.log (eulerFactor a p₂) := Real.log_pos (hf_gt p₂)
  have hp₂_le : Real.log (eulerFactor a p₂) ≤ L := by
    simpa using hslog.sum_le_tsum ({p₂} : Finset Nat.Primes)
      (fun p _ => Real.log_nonneg (hf_gt p).le)
  have hL_pos : 0 < L := lt_of_lt_of_le hp₂_pos hp₂_le
  have hprod_gt : 1 < ∏' p : Nat.Primes, eulerFactor a p := by
    rw [hprod.tprod_eq]
    exact Real.one_lt_exp_iff.mpr hL_pos
  have hgam_pos : 0 < (Real.Gamma ((2 : ℝ) ^ a))⁻¹ :=
    inv_pos.mpr (Real.Gamma_pos_of_pos (Real.rpow_pos_of_pos two_pos a))
  dsimp [divisorMomentConstant]
  nlinarith
