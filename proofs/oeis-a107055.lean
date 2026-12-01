import OMAStatements.S_oeis_a107055
import Mathlib

/-!
# Proof of Paul Hanna's ratio conjecture for OEIS A107055

We prove that the sequence `a n = ⌊∑' k, inverseRow (n + 1) k⌋` satisfies
`a (n + 1) / a n → exp (exp (-1))` as `n → ∞`.

Outline of the proof:
1. Expand `inverseRow x k = ∑ m ∈ range (k + 1), c k m * x ^ m`, where `c k m` is the
   `(k, m)` entry of the inverse of the lower-triangular power matrix `(k ^ j)`.
2. Prove the inductive bound `|c k m| ≤ 2 ^ (k - m) * m! / (m ^ m * k!)` for `m ≤ k`.
3. Use absolute convergence to interchange sums: `S x := ∑' k, inverseRow x k = ∑' m, b m * x ^ m`,
   where `b m := ∑' k, c k m`.
4. Deduce `|b m - 1 / m ^ m| ≤ (2 / (m - 1)) / m ^ m` for `m ≥ 2`, and therefore
   `S x / F x → 1` as `x → ∞`, where `F x := ∑' m, x ^ m / m ^ m`.
5. Use the elementary ratio bounds `x / (e * (m + 1)) ≤ t x (m + 1) / t x m ≤ x / (e * m)`
   for `t x m = x ^ m / m ^ m` to show that `F x` concentrates on the window
   `[(1 - δ) e⁻¹ x, (1 + δ) e⁻¹ x]`, where `t (x + 1) m / t x m = (1 + 1 / x) ^ m → exp (e⁻¹)`.
6. Conclude `F (x + 1) / F x → exp (exp (-1))`, hence `S (n + 2) / S (n + 1) → exp (exp (-1))`,
   and since `S (n + 1) → ∞`, taking floors preserves the limit.
-/

namespace OMA.A107055Proof

open Finset Filter OMA.S_oeis_a107055
open scoped Topology

/-! ### Step 1: Matrix inverse coefficients `c k m` -/

noncomputable def c (k m : ℕ) : ℝ :=
  ((if k = m then (1 : ℝ) else 0) - ∑ j : Fin k, (k : ℝ) ^ j.val * c j.val m) / (k : ℝ) ^ k
termination_by k
decreasing_by exact j.isLt

lemma c_eq_zero_of_lt {k m : ℕ} (h : k < m) : c k m = 0 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rw [c, if_neg (ne_of_lt h)]
    have hsum : ∑ j : Fin k, (k : ℝ) ^ j.val * c j.val m = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      rw [ih j.val j.isLt (lt_trans j.isLt h), mul_zero]
    rw [hsum, sub_self, zero_div]

lemma c_diag (m : ℕ) : c m m = 1 / (m : ℝ) ^ m := by
  rw [c, if_pos rfl]
  have hsum : ∑ j : Fin m, (m : ℝ) ^ j.val * c j.val m = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    rw [c_eq_zero_of_lt j.isLt, mul_zero]
  rw [hsum, sub_zero]

lemma inverseRow_eq_sum (x : ℝ) (k : ℕ) :
    inverseRow x k = ∑ m ∈ Finset.range (k + 1), c k m * x ^ m := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rw [inverseRow]
    have hinner :
        ∑ j : Fin k, (k : ℝ) ^ j.val * inverseRow x j.val =
          ∑ m ∈ Finset.range (k + 1), (∑ j : Fin k, (k : ℝ) ^ j.val * c j.val m) * x ^ m := by
      have h1 : ∀ j : Fin k,
          (k : ℝ) ^ j.val * inverseRow x j.val =
            ∑ m ∈ Finset.range (k + 1), (k : ℝ) ^ j.val * (c j.val m * x ^ m) := by
        intro j
        rw [ih j.val j.isLt, Finset.mul_sum]
        apply Finset.sum_subset (Finset.range_mono (by omega))
        intro m _ hm
        simp only [Finset.mem_range, not_lt] at hm
        rw [c_eq_zero_of_lt (by omega), zero_mul, mul_zero]
      simp_rw [h1]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro m _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      ring
    have hxk : x ^ k = ∑ m ∈ Finset.range (k + 1), (if k = m then (1 : ℝ) else 0) * x ^ m := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro m _ hmk
        simp [Ne.symm hmk]
      · intro hk
        simp at hk
    rw [hinner, hxk, ← Finset.sum_sub_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro m _
    rw [c]
    ring

/-! ### Step 2: Elementary factorial and coefficient bounds -/

lemma factorial_le_pow_self_nat (m : ℕ) : m.factorial ≤ m ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.factorial_succ, pow_succ']
    exact Nat.mul_le_mul_left (m + 1) (le_trans ih (Nat.pow_le_pow_left (Nat.le_succ m) m))

lemma factorial_le_pow_self (m : ℕ) : (m.factorial : ℝ) ≤ (m : ℝ) ^ m := by
  exact_mod_cast factorial_le_pow_self_nat m

lemma factorial_le_factorial_mul_pow_nat (j d : ℕ) :
    (j + d).factorial ≤ j.factorial * (j + d) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show j + (d + 1) = (j + d) + 1 by omega, Nat.factorial_succ, pow_succ']
    calc (j + d + 1) * (j + d).factorial
        ≤ (j + d + 1) * (j.factorial * (j + d) ^ d) := Nat.mul_le_mul_left _ ih
      _ = j.factorial * ((j + d + 1) * (j + d) ^ d) := by ring
      _ ≤ j.factorial * ((j + d + 1) * (j + d + 1) ^ d) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ _) d))

lemma factorial_mul_pow_le_factorial_nat (m r : ℕ) :
    m.factorial * (m + 1) ^ r ≤ (m + r).factorial := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show m + (r + 1) = (m + r) + 1 by omega, Nat.factorial_succ, pow_succ']
    calc m.factorial * ((m + 1) * (m + 1) ^ r)
        = (m + 1) * (m.factorial * (m + 1) ^ r) := by ring
      _ ≤ (m + r + 1) * (m + r).factorial := Nat.mul_le_mul (by omega) ih

lemma pow_self_pos (m : ℕ) : (0 : ℝ) < (m : ℝ) ^ m := by
  cases m with
  | zero => simp
  | succ m => positivity

lemma abs_c_le (k m : ℕ) (hmk : m ≤ k) :
    |c k m| ≤ (2 : ℝ) ^ (k - m) * (m.factorial : ℝ) / ((m : ℝ) ^ m * (k.factorial : ℝ)) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hkm : k = m
    · subst hkm
      rw [c_diag, Nat.sub_self, pow_zero, one_mul, abs_of_pos (div_pos one_pos (pow_self_pos k))]
      have hfac : (k.factorial : ℝ) ≠ 0 := by positivity
      field_simp
      exact le_rfl
    · have hlt : m < k := lt_of_le_of_ne hmk (Ne.symm hkm)
      have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      rw [c, if_neg hkm, zero_sub, abs_div, abs_neg, abs_of_pos (pow_pos hkpos k)]
      have hfin :
          ∑ j : Fin k, (k : ℝ) ^ j.val * c j.val m =
            ∑ j ∈ Finset.Ico m k, (k : ℝ) ^ j * c j m := by
        rw [Fin.sum_univ_eq_sum_range (fun j => (k : ℝ) ^ j * c j m) k]
        symm
        apply Finset.sum_subset
        · intro j hj
          simp only [Finset.mem_Ico, Finset.mem_range] at hj ⊢
          exact hj.2
        · intro j hj hnot
          simp only [Finset.mem_range] at hj
          simp only [Finset.mem_Ico, not_and_or, not_le, not_lt] at hnot
          rcases hnot with h1 | h2
          · rw [c_eq_zero_of_lt h1, mul_zero]
          · omega
      rw [hfin]
      have htri : |∑ j ∈ Finset.Ico m k, (k : ℝ) ^ j * c j m| ≤
          ∑ j ∈ Finset.Ico m k, (k : ℝ) ^ j * |c j m| := by
        calc |∑ j ∈ Finset.Ico m k, (k : ℝ) ^ j * c j m|
            ≤ ∑ j ∈ Finset.Ico m k, |(k : ℝ) ^ j * c j m| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ j ∈ Finset.Ico m k, (k : ℝ) ^ j * |c j m| := by
              apply Finset.sum_congr rfl
              intro j _
              rw [abs_mul, abs_of_nonneg (pow_nonneg (le_of_lt hkpos) j)]
      have hstep :
          (∑ j ∈ Finset.Ico m k, (k : ℝ) ^ j * |c j m|) / (k : ℝ) ^ k ≤
            (∑ j ∈ Finset.Ico m k, (2 : ℝ) ^ (j - m)) *
              ((m.factorial : ℝ) / ((m : ℝ) ^ m * (k.factorial : ℝ))) := by
        rw [Finset.sum_div, Finset.sum_mul]
        apply Finset.sum_le_sum
        intro j hj
        simp only [Finset.mem_Ico] at hj
        have hih := ih j hj.2 hj.1
        have hfac_nat : k.factorial ≤ j.factorial * k ^ (k - j) := by
          have := factorial_le_factorial_mul_pow_nat j (k - j)
          rwa [Nat.add_sub_of_le (le_of_lt hj.2)] at this
        have hfac : (k.factorial : ℝ) ≤ (j.factorial : ℝ) * (k : ℝ) ^ (k - j) := by
          exact_mod_cast hfac_nat
        have hpow_eq : (k : ℝ) ^ j * (k : ℝ) ^ (k - j) = (k : ℝ) ^ k := by
          rw [← pow_add, Nat.add_sub_of_le (le_of_lt hj.2)]
        have hdiv_le : (k : ℝ) ^ j / ((k : ℝ) ^ k * (j.factorial : ℝ)) ≤ 1 / (k.factorial : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
          calc (k : ℝ) ^ j * (k.factorial : ℝ)
              ≤ (k : ℝ) ^ j * ((j.factorial : ℝ) * (k : ℝ) ^ (k - j)) := by gcongr
            _ = (k : ℝ) ^ j * (k : ℝ) ^ (k - j) * (j.factorial : ℝ) := by ring
            _ = (k : ℝ) ^ k * (j.factorial : ℝ) := by rw [hpow_eq]
        calc (k : ℝ) ^ j * |c j m| / (k : ℝ) ^ k
            ≤ (k : ℝ) ^ j *
                ((2 : ℝ) ^ (j - m) * (m.factorial : ℝ) / ((m : ℝ) ^ m * (j.factorial : ℝ))) /
                (k : ℝ) ^ k := by gcongr
          _ = (2 : ℝ) ^ (j - m) * ((m.factorial : ℝ) / (m : ℝ) ^ m) *
                ((k : ℝ) ^ j / ((k : ℝ) ^ k * (j.factorial : ℝ))) := by ring
          _ ≤ (2 : ℝ) ^ (j - m) * ((m.factorial : ℝ) / (m : ℝ) ^ m) *
                (1 / (k.factorial : ℝ)) := by gcongr
          _ = (2 : ℝ) ^ (j - m) * ((m.factorial : ℝ) / ((m : ℝ) ^ m * (k.factorial : ℝ))) := by
                ring
      have hgeom : ∑ j ∈ Finset.Ico m k, (2 : ℝ) ^ (j - m) ≤ (2 : ℝ) ^ (k - m) := by
        have hshift :
            ∑ j ∈ Finset.Ico m k, (2 : ℝ) ^ (j - m) = ∑ r ∈ Finset.range (k - m), (2 : ℝ) ^ r := by
          apply Finset.sum_bij (fun j _ => j - m)
          · intro j hj
            simp only [Finset.mem_Ico, Finset.mem_range] at hj ⊢
            omega
          · intro j₁ hj₁ j₂ hj₂ h
            simp only [Finset.mem_Ico] at hj₁ hj₂
            omega
          · intro r hr
            simp only [Finset.mem_range] at hr
            exact ⟨r + m, by simp only [Finset.mem_Ico]; omega, by omega⟩
          · intro j _
            rfl
        rw [hshift, geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]
        norm_num
      calc |∑ j ∈ Finset.Ico m k, (k : ℝ) ^ j * c j m| / (k : ℝ) ^ k
          ≤ (∑ j ∈ Finset.Ico m k, (k : ℝ) ^ j * |c j m|) / (k : ℝ) ^ k := by gcongr
        _ ≤ (∑ j ∈ Finset.Ico m k, (2 : ℝ) ^ (j - m)) *
              ((m.factorial : ℝ) / ((m : ℝ) ^ m * (k.factorial : ℝ))) := hstep
        _ ≤ (2 : ℝ) ^ (k - m) *
              ((m.factorial : ℝ) / ((m : ℝ) ^ m * (k.factorial : ℝ))) := by gcongr
        _ = (2 : ℝ) ^ (k - m) * (m.factorial : ℝ) / ((m : ℝ) ^ m * (k.factorial : ℝ)) := by ring

lemma abs_c_le_two_pow_div_fact (k m : ℕ) : |c k m| ≤ (2 : ℝ) ^ k / (k.factorial : ℝ) := by
  by_cases hmk : m ≤ k
  · have h1 := abs_c_le k m hmk
    have h2 : (m.factorial : ℝ) / (m : ℝ) ^ m ≤ 1 :=
      (div_le_one (pow_self_pos m)).mpr (factorial_le_pow_self m)
    have h3 : (2 : ℝ) ^ (k - m) ≤ (2 : ℝ) ^ k :=
      pow_le_pow_right₀ (by norm_num) (Nat.sub_le k m)
    calc |c k m|
        ≤ (2 : ℝ) ^ (k - m) * (m.factorial : ℝ) / ((m : ℝ) ^ m * (k.factorial : ℝ)) := h1
      _ = ((2 : ℝ) ^ (k - m) / (k.factorial : ℝ)) * ((m.factorial : ℝ) / (m : ℝ) ^ m) := by ring
      _ ≤ ((2 : ℝ) ^ (k - m) / (k.factorial : ℝ)) * 1 := by gcongr
      _ = (2 : ℝ) ^ (k - m) / (k.factorial : ℝ) := mul_one _
      _ ≤ (2 : ℝ) ^ k / (k.factorial : ℝ) := by gcongr
  · rw [c_eq_zero_of_lt (not_le.mp hmk), abs_zero]
    positivity

/-! ### Step 3: Power series coefficients `b m` and Fubini swap -/

noncomputable def b (m : ℕ) : ℝ := ∑' k : ℕ, c k m

lemma summable_c (m : ℕ) : Summable (fun k : ℕ => c k m) := by
  apply Summable.of_norm_bounded (g := fun k : ℕ => (2 : ℝ) ^ k / (k.factorial : ℝ))
  · exact Real.summable_pow_div_factorial 2
  · intro k
    simpa [Real.norm_eq_abs] using abs_c_le_two_pow_div_fact k m

lemma sum_pow_le_add_two_pow {r : ℝ} (hr : 0 ≤ r) (k : ℕ) :
    ∑ m ∈ Finset.range (k + 1), r ^ m ≤ (r + 2) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ']
    have hstep : ∑ m ∈ Finset.range (k + 1), r ^ (m + 1) = r * ∑ m ∈ Finset.range (k + 1), r ^ m := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m _
      rw [pow_succ']
    rw [hstep, pow_zero]
    have h1 : (1 : ℝ) ≤ (r + 2) ^ k := one_le_pow₀ (by linarith)
    calc r * (∑ m ∈ Finset.range (k + 1), r ^ m) + 1
        ≤ r * (r + 2) ^ k + 2 * (r + 2) ^ k := by nlinarith
      _ = (r + 2) ^ (k + 1) := by rw [pow_succ']; ring

lemma summable_c_mul_pow_prod (x : ℝ) :
    Summable (fun p : ℕ × ℕ => c p.1 p.2 * x ^ p.2) := by
  apply Summable.of_norm
  rw [summable_prod_of_nonneg (fun p => norm_nonneg _)]
  refine ⟨fun k => ?_, ?_⟩
  · apply summable_of_ne_finset_zero (s := Finset.range (k + 1))
    intro m hm
    simp only [Finset.mem_range, not_lt] at hm
    rw [c_eq_zero_of_lt (by omega), zero_mul, norm_zero]
  · apply Summable.of_nonneg_of_le (f := fun k => (2 * (|x| + 2)) ^ k / (k.factorial : ℝ))
    · intro k
      exact tsum_nonneg (fun m => norm_nonneg _)
    · intro k
      rw [tsum_eq_sum (s := Finset.range (k + 1))]
      · calc ∑ m ∈ Finset.range (k + 1), ‖c k m * x ^ m‖
            = ∑ m ∈ Finset.range (k + 1), |c k m| * |x| ^ m := by
                apply Finset.sum_congr rfl
                intro m _
                rw [Real.norm_eq_abs, abs_mul, abs_pow]
          _ ≤ ∑ m ∈ Finset.range (k + 1), ((2 : ℝ) ^ k / (k.factorial : ℝ)) * |x| ^ m := by
                apply Finset.sum_le_sum
                intro m _
                gcongr
                exact abs_c_le_two_pow_div_fact k m
          _ = ((2 : ℝ) ^ k / (k.factorial : ℝ)) * ∑ m ∈ Finset.range (k + 1), |x| ^ m := by
                rw [← Finset.mul_sum]
          _ ≤ ((2 : ℝ) ^ k / (k.factorial : ℝ)) * (|x| + 2) ^ k := by
                gcongr
                exact sum_pow_le_add_two_pow (abs_nonneg x) k
          _ = (2 * (|x| + 2)) ^ k / (k.factorial : ℝ) := by
                rw [mul_pow]; ring
      · intro m hm
        simp only [Finset.mem_range, not_lt] at hm
        rw [c_eq_zero_of_lt (by omega), zero_mul, norm_zero]
    · exact Real.summable_pow_div_factorial (2 * (|x| + 2))

noncomputable def S (x : ℝ) : ℝ := ∑' k : ℕ, inverseRow x k

lemma S_eq_tsum_b (x : ℝ) : S x = ∑' m : ℕ, b m * x ^ m := by
  rw [S]
  have hrow : ∀ k : ℕ, inverseRow x k = ∑' m : ℕ, c k m * x ^ m := by
    intro k
    rw [inverseRow_eq_sum x k, tsum_eq_sum (s := Finset.range (k + 1))]
    intro m hm
    simp only [Finset.mem_range, not_lt] at hm
    rw [c_eq_zero_of_lt (by omega), zero_mul]
  simp_rw [hrow]
  rw [← Summable.tsum_comm (f := fun k m => c k m * x ^ m) (summable_c_mul_pow_prod x)]
  apply tsum_congr
  intro m
  rw [tsum_mul_right, b]

/-! ### Step 4: Asymptotic bound on `b m` -/

lemma abs_b_sub_inv_pow_le {m : ℕ} (hm : 2 ≤ m) :
    |b m - 1 / (m : ℝ) ^ m| ≤ (2 / ((m : ℝ) - 1)) * (1 / (m : ℝ) ^ m) := by
  have hsplit := (summable_c m).sum_add_tsum_nat_add (m + 1)
  have hfin : ∑ k ∈ Finset.range (m + 1), c k m = 1 / (m : ℝ) ^ m := by
    rw [Finset.sum_eq_single m]
    · exact c_diag m
    · intro k hk hkm
      simp only [Finset.mem_range] at hk
      exact c_eq_zero_of_lt (by omega)
    · intro h
      simp at h
  have hdiff : b m - 1 / (m : ℝ) ^ m = ∑' r : ℕ, c (r + (m + 1)) m := by
    rw [b, ← hsplit, hfin]
    ring
  rw [hdiff]
  set q : ℝ := 2 / ((m : ℝ) + 1)
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := by
    rw [div_lt_one (by positivity)]
    have hm' : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hterm : ∀ r : ℕ, ‖c (r + (m + 1)) m‖ ≤ (1 / (m : ℝ) ^ m) * q * q ^ r := by
    intro r
    rw [Real.norm_eq_abs]
    have hle := abs_c_le (r + (m + 1)) m (by omega)
    have hfac_nat : m.factorial * (m + 1) ^ (r + 1) ≤ (r + (m + 1)).factorial := by
      have := factorial_mul_pow_le_factorial_nat m (r + 1)
      rwa [show m + (r + 1) = r + (m + 1) by omega] at this
    have hfac : (m.factorial : ℝ) * ((m : ℝ) + 1) ^ (r + 1) ≤ ((r + (m + 1)).factorial : ℝ) := by
      exact_mod_cast hfac_nat
    have hsub : r + (m + 1) - m = r + 1 := by omega
    rw [hsub] at hle
    have hdiv : (m.factorial : ℝ) / ((r + (m + 1)).factorial : ℝ) ≤ 1 / ((m : ℝ) + 1) ^ (r + 1) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      exact hfac
    calc |c (r + (m + 1)) m|
        ≤ (2 : ℝ) ^ (r + 1) * (m.factorial : ℝ) /
            ((m : ℝ) ^ m * ((r + (m + 1)).factorial : ℝ)) := hle
      _ = ((2 : ℝ) ^ (r + 1) / (m : ℝ) ^ m) *
            ((m.factorial : ℝ) / ((r + (m + 1)).factorial : ℝ)) := by ring
      _ ≤ ((2 : ℝ) ^ (r + 1) / (m : ℝ) ^ m) * (1 / ((m : ℝ) + 1) ^ (r + 1)) := by gcongr
      _ = (1 / (m : ℝ) ^ m) * (2 / ((m : ℝ) + 1)) ^ (r + 1) := by
            rw [div_pow]; ring
      _ = (1 / (m : ℝ) ^ m) * q * q ^ r := by
            rw [pow_succ']; ring
  have hsum_q : Summable (fun r : ℕ => (1 / (m : ℝ) ^ m) * q * q ^ r) :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left _
  have hsum_c : Summable (fun r : ℕ => ‖c (r + (m + 1)) m‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hsum_q
  calc |∑' r : ℕ, c (r + (m + 1)) m|
      = ‖∑' r : ℕ, c (r + (m + 1)) m‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' r : ℕ, ‖c (r + (m + 1)) m‖ := norm_tsum_le_tsum_norm hsum_c
    _ ≤ ∑' r : ℕ, (1 / (m : ℝ) ^ m) * q * q ^ r := hsum_c.tsum_le_tsum hterm hsum_q
    _ = (1 / (m : ℝ) ^ m) * q * (1 - q)⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1]
    _ = (2 / ((m : ℝ) - 1)) * (1 / (m : ℝ) ^ m) := by
          have hm1 : (m : ℝ) - 1 ≠ 0 := by
            have hm' : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
            linarith
          have hm2 : (m : ℝ) + 1 ≠ 0 := by positivity
          have h1q : 1 - q = ((m : ℝ) - 1) / ((m : ℝ) + 1) := by
            dsimp only [q]; field_simp; ring
          rw [h1q]
          dsimp only [q]
          field_simp

lemma summable_b_mul_pow (x : ℝ) : Summable (fun m : ℕ => b m * x ^ m) := by
  rw [← summable_nat_add_iff 2]
  apply Summable.of_norm_bounded (g := fun r : ℕ => 3 * (|x| ^ (r + 2) / ((r + 2).factorial : ℝ)))
  · exact ((Real.summable_pow_div_factorial |x|).comp_injective (add_left_injective 2)).mul_left 3
  · intro r
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    have hm : 2 ≤ r + 2 := by omega
    have hbm := abs_b_sub_inv_pow_le hm
    have h2m : 2 / (((r + 2 : ℕ) : ℝ) - 1) ≤ 2 := by
      have h1 : (1 : ℝ) ≤ ((r + 2 : ℕ) : ℝ) - 1 := by
        have : (2 : ℝ) ≤ ((r + 2 : ℕ) : ℝ) := by exact_mod_cast hm
        linarith
      exact div_le_self (by norm_num) h1
    have habs : |b (r + 2)| ≤ 3 / ((r + 2 : ℕ) : ℝ) ^ (r + 2) := by
      have htri : |b (r + 2)| ≤ |b (r + 2) - 1 / ((r + 2 : ℕ) : ℝ) ^ (r + 2)| +
          1 / ((r + 2 : ℕ) : ℝ) ^ (r + 2) := by
        have hpos : 0 ≤ 1 / ((r + 2 : ℕ) : ℝ) ^ (r + 2) :=
          div_nonneg zero_le_one (le_of_lt (pow_self_pos (r + 2)))
        linarith [abs_sub_abs_le_abs_sub (b (r + 2)) (1 / ((r + 2 : ℕ) : ℝ) ^ (r + 2)),
          abs_of_nonneg hpos]
      have hstep : |b (r + 2) - 1 / ((r + 2 : ℕ) : ℝ) ^ (r + 2)| ≤
          2 * (1 / ((r + 2 : ℕ) : ℝ) ^ (r + 2)) := by
        calc |b (r + 2) - 1 / ((r + 2 : ℕ) : ℝ) ^ (r + 2)|
            ≤ (2 / (((r + 2 : ℕ) : ℝ) - 1)) * (1 / ((r + 2 : ℕ) : ℝ) ^ (r + 2)) := hbm
          _ ≤ 2 * (1 / ((r + 2 : ℕ) : ℝ) ^ (r + 2)) := by gcongr
      calc |b (r + 2)|
          ≤ |b (r + 2) - 1 / ((r + 2 : ℕ) : ℝ) ^ (r + 2)| +
              1 / ((r + 2 : ℕ) : ℝ) ^ (r + 2) := htri
        _ ≤ 2 * (1 / ((r + 2 : ℕ) : ℝ) ^ (r + 2)) +
              1 / ((r + 2 : ℕ) : ℝ) ^ (r + 2) := by linarith
        _ = 3 / ((r + 2 : ℕ) : ℝ) ^ (r + 2) := by ring
    have hinv : 3 / ((r + 2 : ℕ) : ℝ) ^ (r + 2) ≤ 3 / ((r + 2).factorial : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (factorial_le_pow_self (r + 2))
    calc |b (r + 2)| * |x| ^ (r + 2)
        ≤ (3 / ((r + 2).factorial : ℝ)) * |x| ^ (r + 2) := by
            gcongr
            exact le_trans habs hinv
      _ = 3 * (|x| ^ (r + 2) / ((r + 2).factorial : ℝ)) := by ring

/-! ### Step 5: The model series `F x = ∑' m, x ^ m / m ^ m` -/

noncomputable def t (x : ℝ) (m : ℕ) : ℝ := x ^ m / (m : ℝ) ^ m

noncomputable def F (x : ℝ) : ℝ := ∑' m : ℕ, t x m

lemma t_nonneg {x : ℝ} (hx : 0 ≤ x) (m : ℕ) : 0 ≤ t x m :=
  div_nonneg (pow_nonneg hx m) (le_of_lt (pow_self_pos m))

lemma t_pos {x : ℝ} (hx : 0 < x) (m : ℕ) : 0 < t x m :=
  div_pos (pow_pos hx m) (pow_self_pos m)

lemma summable_t (x : ℝ) : Summable (t x) := by
  apply Summable.of_norm_bounded (g := fun m : ℕ => |x| ^ m / (m.factorial : ℝ))
  · exact Real.summable_pow_div_factorial |x|
  · intro m
    rw [t, Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos (pow_self_pos m)]
    exact div_le_div_of_nonneg_left (pow_nonneg (abs_nonneg x) m) (by positivity)
      (factorial_le_pow_self m)

lemma t_le_F {x : ℝ} (hx : 0 ≤ x) (m : ℕ) : t x m ≤ F x :=
  (summable_t x).le_tsum m (fun k _ => t_nonneg hx k)

lemma F_pos {x : ℝ} (hx : 0 < x) : 0 < F x :=
  lt_of_lt_of_le (t_pos hx 0) (t_le_F (le_of_lt hx) 0)

lemma t_ratio_bounds {x : ℝ} (hx : 0 < x) {m : ℕ} (hm : 1 ≤ m) :
    x / (Real.exp 1 * ((m : ℝ) + 1)) ≤ t x (m + 1) / t x m ∧
      t x (m + 1) / t x m ≤ x / (Real.exp 1 * (m : ℝ)) := by
  have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm1pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hrat : t x (m + 1) / t x m =
      (x / ((m : ℝ) + 1)) * ((m : ℝ) / ((m : ℝ) + 1)) ^ m := by
    simp only [t]
    push_cast
    rw [pow_succ, pow_succ, div_pow]
    have hxm : x ^ m ≠ 0 := pow_ne_zero m (ne_of_gt hx)
    have hmm : (m : ℝ) ^ m ≠ 0 := ne_of_gt (pow_self_pos m)
    have hm1m : ((m : ℝ) + 1) ^ m ≠ 0 := pow_ne_zero m (ne_of_gt hm1pos)
    field_simp
  rw [hrat]
  constructor
  · have h1 : (1 + 1 / (m : ℝ)) ^ m ≤ Real.exp 1 := by
      calc (1 + 1 / (m : ℝ)) ^ m
          ≤ (Real.exp (1 / (m : ℝ))) ^ m := by
              gcongr
              linarith [Real.add_one_le_exp (1 / (m : ℝ))]
        _ = Real.exp ((m : ℝ) * (1 / (m : ℝ))) := (Real.exp_nat_mul _ m).symm
        _ = Real.exp 1 := by congr 1; field_simp
    have hinv : (Real.exp 1)⁻¹ ≤ ((m : ℝ) / ((m : ℝ) + 1)) ^ m := by
      have heq : (m : ℝ) / ((m : ℝ) + 1) = (1 + 1 / (m : ℝ))⁻¹ := by
        field_simp
      rw [heq, inv_pow]
      exact inv_anti₀ (pow_pos (by positivity) m) h1
    calc x / (Real.exp 1 * ((m : ℝ) + 1))
        = (x / ((m : ℝ) + 1)) * (Real.exp 1)⁻¹ := by
            rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv]; ring
      _ ≤ (x / ((m : ℝ) + 1)) * ((m : ℝ) / ((m : ℝ) + 1)) ^ m := by gcongr
  · have h2 : ((m : ℝ) / ((m : ℝ) + 1)) ^ (m + 1) ≤ (Real.exp 1)⁻¹ := by
      have hsub : (m : ℝ) / ((m : ℝ) + 1) = 1 + (-(1 / ((m : ℝ) + 1))) := by
        field_simp; ring
      calc ((m : ℝ) / ((m : ℝ) + 1)) ^ (m + 1)
          ≤ (Real.exp (-(1 / ((m : ℝ) + 1)))) ^ (m + 1) := by
              gcongr
              rw [hsub]; linarith [Real.add_one_le_exp (-(1 / ((m : ℝ) + 1)))]
        _ = Real.exp (((m + 1 : ℕ) : ℝ) * (-(1 / ((m : ℝ) + 1)))) :=
              (Real.exp_nat_mul _ (m + 1)).symm
        _ = Real.exp (-1) := by
              congr 1; push_cast; field_simp
        _ = (Real.exp 1)⁻¹ := Real.exp_neg 1
    calc (x / ((m : ℝ) + 1)) * ((m : ℝ) / ((m : ℝ) + 1)) ^ m
        = (x / (m : ℝ)) * ((m : ℝ) / ((m : ℝ) + 1)) ^ (m + 1) := by
            rw [pow_succ]; field_simp
      _ ≤ (x / (m : ℝ)) * (Real.exp 1)⁻¹ := by gcongr
      _ = x / (Real.exp 1 * (m : ℝ)) := by ring

lemma t_mul_le_succ {x : ℝ} (hx : 0 < x) {m : ℕ} (hm : 1 ≤ m) :
    (x / (Real.exp 1 * ((m : ℝ) + 1))) * t x m ≤ t x (m + 1) := by
  have h := (t_ratio_bounds hx hm).1
  rwa [le_div_iff₀ (t_pos hx m)] at h

lemma t_succ_le_mul {x : ℝ} (hx : 0 < x) {m : ℕ} (hm : 1 ≤ m) :
    t x (m + 1) ≤ (x / (Real.exp 1 * (m : ℝ))) * t x m := by
  have h := (t_ratio_bounds hx hm).2
  rwa [div_le_iff₀ (t_pos hx m)] at h

/-! ### Step 6: Comparison `S x / F x → 1` -/

lemma tendsto_S_div_F : Tendsto (fun x : ℝ => S x / F x) atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM2, hMε⟩ : ∃ M : ℕ, 2 ≤ M ∧ 2 / ((M : ℝ) - 1) ≤ ε / 2 := by
    set M : ℕ := max 2 (Nat.ceil (4 / ε) + 2)
    refine ⟨M, le_max_left _ _, ?_⟩
    have h1 : (Nat.ceil (4 / ε) : ℝ) + 2 ≤ (M : ℝ) := by
      exact_mod_cast le_max_right 2 (Nat.ceil (4 / ε) + 2)
    have h2 : 4 / ε ≤ (Nat.ceil (4 / ε) : ℝ) := Nat.le_ceil _
    have hpos : (0 : ℝ) < (M : ℝ) - 1 := by linarith [div_pos (by norm_num : (0 : ℝ) < 4) hε]
    rw [div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 2)]
    have h3 : 4 / ε ≤ (M : ℝ) - 1 := by linarith
    have h4 : 4 ≤ ((M : ℝ) - 1) * ε := (div_le_iff₀ hε).mp h3
    linarith
  set C : ℝ := ∑ m ∈ Finset.range M, |b m - 1 / (m : ℝ) ^ m|
  have hC : 0 ≤ C := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  set X0 : ℝ := max 1 (2 * C * (M : ℝ) ^ M / ε + 1)
  refine ⟨X0, fun x hx => ?_⟩
  have hx1 : 1 ≤ x := le_trans (le_max_left _ _) hx
  have hx0 : 0 < x := by linarith
  have hFx : 0 < F x := F_pos hx0
  rw [Real.dist_eq, show S x / F x - 1 = (S x - F x) / F x by field_simp,
    abs_div, abs_of_pos hFx]
  have hdiff : S x - F x = ∑' m : ℕ, (b m - 1 / (m : ℝ) ^ m) * x ^ m := by
    rw [S_eq_tsum_b, F, ← (summable_b_mul_pow x).tsum_sub (summable_t x)]
    apply tsum_congr
    intro m
    simp only [t]
    ring
  have hsub_sum : Summable (fun m : ℕ => (b m - 1 / (m : ℝ) ^ m) * x ^ m) := by
    refine ((summable_b_mul_pow x).sub (summable_t x)).congr (fun m => ?_)
    simp only [t]
    ring
  have hsplit := hsub_sum.sum_add_tsum_nat_add M
  rw [hdiff, ← hsplit]
  have htail_bound :
      |∑' r : ℕ, (b (r + M) - 1 / ((r + M : ℕ) : ℝ) ^ (r + M)) * x ^ (r + M)| ≤
        (ε / 2) * F x := by
    have hle_term : ∀ r : ℕ,
        ‖(b (r + M) - 1 / ((r + M : ℕ) : ℝ) ^ (r + M)) * x ^ (r + M)‖ ≤
          (ε / 2) * t x (r + M) := by
      intro r
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hx0 _)]
      have hbm := abs_b_sub_inv_pow_le (m := r + M) (by omega)
      have hmono : 2 / (((r + M : ℕ) : ℝ) - 1) ≤ 2 / ((M : ℝ) - 1) := by
        have hM1 : (0 : ℝ) < (M : ℝ) - 1 := by
          have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM2
          linarith
        apply div_le_div_of_nonneg_left (by norm_num) hM1
        have : (M : ℝ) ≤ ((r + M : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left M r
        linarith
      have hle_eps : 2 / (((r + M : ℕ) : ℝ) - 1) ≤ ε / 2 := le_trans hmono hMε
      calc |b (r + M) - 1 / ((r + M : ℕ) : ℝ) ^ (r + M)| * x ^ (r + M)
          ≤ ((2 / (((r + M : ℕ) : ℝ) - 1)) * (1 / ((r + M : ℕ) : ℝ) ^ (r + M))) *
              x ^ (r + M) := by gcongr
        _ ≤ ((ε / 2) * (1 / ((r + M : ℕ) : ℝ) ^ (r + M))) * x ^ (r + M) := by gcongr
        _ = (ε / 2) * t x (r + M) := by simp only [t]; ring
    have hsum_rhs : Summable (fun r : ℕ => (ε / 2) * t x (r + M)) :=
      ((summable_t x).comp_injective (add_left_injective M)).mul_left (ε / 2)
    have hsum_lhs : Summable (fun r : ℕ =>
        ‖(b (r + M) - 1 / ((r + M : ℕ) : ℝ) ^ (r + M)) * x ^ (r + M)‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle_term hsum_rhs
    calc |∑' r : ℕ, (b (r + M) - 1 / ((r + M : ℕ) : ℝ) ^ (r + M)) * x ^ (r + M)|
        = ‖∑' r : ℕ, (b (r + M) - 1 / ((r + M : ℕ) : ℝ) ^ (r + M)) * x ^ (r + M)‖ :=
            (Real.norm_eq_abs _).symm
      _ ≤ ∑' r : ℕ, ‖(b (r + M) - 1 / ((r + M : ℕ) : ℝ) ^ (r + M)) * x ^ (r + M)‖ :=
            norm_tsum_le_tsum_norm hsum_lhs
      _ ≤ ∑' r : ℕ, (ε / 2) * t x (r + M) := hsum_lhs.tsum_le_tsum hle_term hsum_rhs
      _ = (ε / 2) * ∑' r : ℕ, t x (r + M) := tsum_mul_left
      _ ≤ (ε / 2) * F x := by
            gcongr
            have hFsplit := (summable_t x).sum_add_tsum_nat_add M
            rw [F, ← hFsplit]
            linarith [Finset.sum_nonneg (s := Finset.range M) (fun m _ => t_nonneg (le_of_lt hx0) m)]
  have hhead_bound :
      |∑ m ∈ Finset.range M, (b m - 1 / (m : ℝ) ^ m) * x ^ m| ≤ C * x ^ (M - 1) := by
    calc |∑ m ∈ Finset.range M, (b m - 1 / (m : ℝ) ^ m) * x ^ m|
        ≤ ∑ m ∈ Finset.range M, |(b m - 1 / (m : ℝ) ^ m) * x ^ m| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ m ∈ Finset.range M, |b m - 1 / (m : ℝ) ^ m| * x ^ m := by
            apply Finset.sum_congr rfl
            intro m _
            rw [abs_mul, abs_of_pos (pow_pos hx0 m)]
      _ ≤ ∑ m ∈ Finset.range M, |b m - 1 / (m : ℝ) ^ m| * x ^ (M - 1) := by
            apply Finset.sum_le_sum
            intro m hm
            simp only [Finset.mem_range] at hm
            gcongr
            omega
      _ = C * x ^ (M - 1) := (Finset.sum_mul _ _ _).symm
  have hhead_small : C * x ^ (M - 1) / F x < ε / 2 := by
    have htM : t x M ≤ F x := t_le_F (le_of_lt hx0) M
    have htMpos : 0 < t x M := t_pos hx0 M
    have hpow : x ^ M = x ^ (M - 1) * x := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    have hle : C * x ^ (M - 1) / F x ≤ C * (M : ℝ) ^ M / x := by
      calc C * x ^ (M - 1) / F x
          ≤ C * x ^ (M - 1) / t x M := by gcongr
        _ = C * (M : ℝ) ^ M / x := by
              simp only [t]
              rw [hpow]
              have hxm1 : x ^ (M - 1) ≠ 0 := pow_ne_zero _ (ne_of_gt hx0)
              have hMM : (M : ℝ) ^ M ≠ 0 := ne_of_gt (pow_self_pos M)
              field_simp
    have hxbig : 2 * C * (M : ℝ) ^ M / ε < x := by
      have := le_trans (le_max_right 1 _) hx
      linarith
    have hlt : C * (M : ℝ) ^ M / x < ε / 2 := by
      rw [div_lt_div_iff₀ hx0 (by norm_num : (0 : ℝ) < 2)]
      have hmul : 2 * C * (M : ℝ) ^ M < x * ε := (div_lt_iff₀ hε).mp hxbig
      linarith
    exact lt_of_le_of_lt hle hlt
  calc |∑ m ∈ Finset.range M, (b m - 1 / (m : ℝ) ^ m) * x ^ m +
          ∑' r : ℕ, (b (r + M) - 1 / ((r + M : ℕ) : ℝ) ^ (r + M)) * x ^ (r + M)| / F x
      ≤ (|∑ m ∈ Finset.range M, (b m - 1 / (m : ℝ) ^ m) * x ^ m| +
          |∑' r : ℕ, (b (r + M) - 1 / ((r + M : ℕ) : ℝ) ^ (r + M)) * x ^ (r + M)|) / F x := by
            gcongr
            exact abs_add_le _ _
    _ ≤ (C * x ^ (M - 1) + (ε / 2) * F x) / F x := by gcongr
    _ = C * x ^ (M - 1) / F x + ε / 2 := by field_simp
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := by ring

/-! ### Step 7: Concentration of `F x` around `m ≈ e⁻¹ x` -/

noncomputable def e1 : ℝ := Real.exp (-1)

lemma e1_pos : 0 < e1 := Real.exp_pos (-1)

lemma e1_eq_inv : e1 = (Real.exp 1)⁻¹ := Real.exp_neg 1

noncomputable def win (δ x : ℝ) : Finset ℕ :=
  Finset.Icc ⌈(1 - δ) * e1 * x⌉₊ ⌊(1 + δ) * e1 * x⌋₊

lemma t_mono_left {x : ℝ} (hx : 0 < x) {m₁ m₂ : ℕ} (h1 : 1 ≤ m₁) (h12 : m₁ ≤ m₂)
    (h2 : (m₂ : ℝ) ≤ e1 * x) : t x m₁ ≤ t x m₂ := by
  induction h12 with
  | refl => exact le_rfl
  | @step k hk ih =>
    have hk_le : (k : ℝ) ≤ e1 * x := le_trans (by exact_mod_cast Nat.le_succ k) h2
    have hstep := t_mul_le_succ hx (le_trans h1 hk)
    have hge1 : 1 ≤ x / (Real.exp 1 * ((k : ℝ) + 1)) := by
      rw [one_le_div (by positivity)]
      have hk1 : ((k : ℝ) + 1) ≤ e1 * x := by exact_mod_cast h2
      calc Real.exp 1 * ((k : ℝ) + 1)
          ≤ Real.exp 1 * (e1 * x) := by gcongr
        _ = (Real.exp 1 * (Real.exp 1)⁻¹) * x := by rw [e1_eq_inv]; ring
        _ = x := by rw [mul_inv_cancel₀ (ne_of_gt (Real.exp_pos 1)), one_mul]
    calc t x m₁
        ≤ t x k := ih hk_le
      _ = 1 * t x k := (one_mul _).symm
      _ ≤ (x / (Real.exp 1 * ((k : ℝ) + 1))) * t x k := by
            gcongr; exact le_of_lt (t_pos hx k)
      _ ≤ t x (k + 1) := hstep

lemma t_antitone_right {x : ℝ} (hx : 0 < x) {m₁ m₂ : ℕ} (h1 : e1 * x ≤ (m₁ : ℝ))
    (h12 : m₁ ≤ m₂) : t x m₂ ≤ t x m₁ := by
  induction h12 with
  | refl => exact le_rfl
  | @step k hk ih =>
    have hk_ge : e1 * x ≤ (k : ℝ) := le_trans h1 (by exact_mod_cast hk)
    have hk1 : 1 ≤ k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      subst hk0
      simp only [Nat.cast_zero] at hk_ge
      linarith [mul_pos e1_pos hx]
    have hstep := t_succ_le_mul hx hk1
    have hle1 : x / (Real.exp 1 * (k : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      calc x
          = Real.exp 1 * (e1 * x) := by
              rw [e1_eq_inv]; field_simp
        _ ≤ Real.exp 1 * (k : ℝ) := by gcongr
    calc t x (k + 1)
        ≤ (x / (Real.exp 1 * (k : ℝ))) * t x k := hstep
      _ ≤ 1 * t x k := by gcongr; exact le_of_lt (t_pos hx k)
      _ = t x k := one_mul _
      _ ≤ t x m₁ := ih

lemma t_decay_left {x r : ℝ} (hx : 0 < x) (hr : 0 < r) {m₁ m₂ : ℕ}
    (h1 : 1 ≤ m₁) (h12 : m₁ ≤ m₂) (h2 : (m₂ : ℝ) ≤ r * e1 * x) :
    t x m₁ ≤ r ^ (m₂ - m₁) * t x m₂ := by
  induction h12 with
  | refl => simp
  | @step k hk ih =>
    have hk_le : (k : ℝ) ≤ r * e1 * x := le_trans (by exact_mod_cast Nat.le_succ k) h2
    have hstep := t_mul_le_succ hx (le_trans h1 hk)
    have hge : r⁻¹ ≤ x / (Real.exp 1 * ((k : ℝ) + 1)) := by
      rw [le_div_iff₀ (by positivity)]
      have hk1 : (k : ℝ) + 1 ≤ r * e1 * x := by exact_mod_cast h2
      calc r⁻¹ * (Real.exp 1 * ((k : ℝ) + 1))
          ≤ r⁻¹ * (Real.exp 1 * (r * e1 * x)) := by gcongr
        _ = (r⁻¹ * r) * (Real.exp 1 * (Real.exp 1)⁻¹) * x := by rw [e1_eq_inv]; ring
        _ = x := by
              rw [inv_mul_cancel₀ (ne_of_gt hr), mul_inv_cancel₀ (ne_of_gt (Real.exp_pos 1))]
              ring
    have htk : t x k ≤ r * t x (k + 1) := by
      have hmul : r⁻¹ * t x k ≤ t x (k + 1) := by
        calc r⁻¹ * t x k
            ≤ (x / (Real.exp 1 * ((k : ℝ) + 1))) * t x k := by
                gcongr; exact le_of_lt (t_pos hx k)
          _ ≤ t x (k + 1) := hstep
      calc t x k = r * (r⁻¹ * t x k) := by field_simp
        _ ≤ r * t x (k + 1) := by gcongr
    have hsub : k + 1 - m₁ = (k - m₁) + 1 := Nat.sub_add_comm hk
    rw [hsub, pow_succ]
    calc t x m₁
        ≤ r ^ (k - m₁) * t x k := ih hk_le
      _ ≤ r ^ (k - m₁) * (r * t x (k + 1)) := by gcongr
      _ = r ^ (k - m₁) * r * t x (k + 1) := by ring

lemma t_decay_right {x r : ℝ} (hx : 0 < x) (hr : 0 < r) {m₁ m₂ : ℕ}
    (h1 : r * e1 * x ≤ (m₁ : ℝ)) (h12 : m₁ ≤ m₂) :
    t x m₂ ≤ r⁻¹ ^ (m₂ - m₁) * t x m₁ := by
  induction h12 with
  | refl => simp
  | @step k hk ih =>
    have hk_ge : r * e1 * x ≤ (k : ℝ) := le_trans h1 (by exact_mod_cast hk)
    have hk1 : 1 ≤ k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      subst hk0
      simp only [Nat.cast_zero] at hk_ge
      linarith [mul_pos (mul_pos hr e1_pos) hx]
    have hstep := t_succ_le_mul hx hk1
    have hle : x / (Real.exp 1 * (k : ℝ)) ≤ r⁻¹ := by
      rw [div_le_iff₀ (by positivity)]
      calc x = r⁻¹ * (Real.exp 1 * (r * e1 * x)) := by
              rw [e1_eq_inv]
              have hr0 : r ≠ 0 := ne_of_gt hr
              have he0 : Real.exp 1 ≠ 0 := ne_of_gt (Real.exp_pos 1)
              field_simp
        _ ≤ r⁻¹ * (Real.exp 1 * (k : ℝ)) := by gcongr
    have hsub : k + 1 - m₁ = (k - m₁) + 1 := Nat.sub_add_comm hk
    rw [hsub, pow_succ']
    calc t x (k + 1)
        ≤ (x / (Real.exp 1 * (k : ℝ))) * t x k := hstep
      _ ≤ r⁻¹ * t x k := by gcongr; exact le_of_lt (t_pos hx k)
      _ ≤ r⁻¹ * (r⁻¹ ^ (k - m₁) * t x m₁) := by gcongr
      _ = r⁻¹ * r⁻¹ ^ (k - m₁) * t x m₁ := by ring

lemma tendsto_mul_rpow_zero {q c : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hc : 0 < c) :
    Tendsto (fun x : ℝ => x * q ^ (c * x)) atTop (𝓝 0) := by
  have hlog : Real.log q < 0 := Real.log_neg hq0 hq1
  have ha : 0 < -(c * Real.log q) := by nlinarith
  have h1 : Tendsto (fun y : ℝ => y * Real.exp (-y)) atTop (𝓝 0) := by
    have := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    simpa using this
  have hlin : Tendsto (fun x : ℝ => -(c * Real.log q) * x) atTop atTop :=
    Filter.Tendsto.const_mul_atTop ha tendsto_id
  have h2 := (h1.comp hlin).const_mul ((-(c * Real.log q))⁻¹)
  simp only [mul_zero] at h2
  refine h2.congr' (Filter.eventually_atTop.mpr ⟨0, fun x _ => ?_⟩)
  simp only [Function.comp_apply]
  rw [Real.rpow_def_of_pos hq0]
  have hne : -(c * Real.log q) ≠ 0 := ne_of_gt ha
  have hlogne : Real.log q ≠ 0 := ne_of_lt hlog
  have hcne : c ≠ 0 := ne_of_gt hc
  have hexp : -(-(c * Real.log q) * x) = Real.log q * (c * x) := by ring
  rw [hexp]
  field_simp

lemma tendsto_win_div_F {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    Tendsto (fun x : ℝ => (∑ m ∈ win δ x, t x m) / F x) atTop (𝓝 1) := by
  -- Show `(F x - ∑ m ∈ win δ x, t x m) / F x → 0`
  suffices htail : Tendsto (fun x : ℝ => (F x - ∑ m ∈ win δ x, t x m) / F x) atTop (𝓝 0) by
    have h1 := tendsto_const_nhds (x := (1 : ℝ)).sub htail
    rw [sub_zero] at h1
    refine h1.congr' (Filter.eventually_atTop.mpr ⟨1, fun x hx => ?_⟩)
    have hFx : F x ≠ 0 := ne_of_gt (F_pos (by linarith))
    field_simp
    ring
  -- Bound the tail by `left_bound x + right_bound x`, both tending to 0
  set rL : ℝ := 1 - δ / 2
  set rR : ℝ := 1 + δ / 2
  have hrL0 : 0 < rL := show 0 < 1 - δ / 2 by linarith
  have hrL1 : rL < 1 := show 1 - δ / 2 < 1 by linarith
  have hrR1 : 1 < rR := show 1 < 1 + δ / 2 by linarith
  have hrR0 : 0 < rR := show 0 < 1 + δ / 2 by linarith
  set c : ℝ := (δ / 2) * e1
  have hc : 0 < c := mul_pos (by linarith) e1_pos
  have hlimL : Tendsto (fun x : ℝ => rL ^ (-2 : ℝ) * (x * rL ^ (c * x))) atTop (𝓝 0) := by
    simpa using (tendsto_mul_rpow_zero hrL0 hrL1 hc).const_mul (rL ^ (-2 : ℝ))
  have hlimR : Tendsto (fun x : ℝ =>
      (2 * (1 + δ) / δ * rR⁻¹ ^ (-2 : ℝ)) * (x * rR⁻¹ ^ (c * x))) atTop (𝓝 0) := by
    simpa using (tendsto_mul_rpow_zero (inv_pos.mpr hrR0) (inv_lt_one_of_one_lt₀ hrR1) hc).const_mul _
  have hlim := hlimL.add hlimR
  rw [add_zero] at hlim
  refine squeeze_zero' (g := fun x : ℝ => rL ^ (-2 : ℝ) * (x * rL ^ (c * x)) +
      (2 * (1 + δ) / δ * rR⁻¹ ^ (-2 : ℝ)) * (x * rR⁻¹ ^ (c * x))) ?_ ?_ hlim
  · refine Filter.eventually_atTop.mpr ⟨1, fun x hx => ?_⟩
    have hx0 : 0 < x := by linarith
    apply div_nonneg _ (le_of_lt (F_pos hx0))
    have hle : ∑ m ∈ win δ x, t x m ≤ F x :=
      (summable_t x).sum_le_tsum (win δ x) (fun m _ => t_nonneg (le_of_lt hx0) m)
    linarith
  · refine Filter.eventually_atTop.mpr ⟨max 1 (4 / c + 4 / e1 + 4), fun x hx => ?_⟩
    have hx1 : 1 ≤ x := le_trans (le_max_left _ _) hx
    have hx0 : 0 < x := by linarith
    have hxc : 4 / c + 4 / e1 + 4 ≤ x := le_trans (le_max_right _ _) hx
    have hcx4 : 4 ≤ c * x := by
      have h1 : 4 / c ≤ x := by linarith [div_pos (by norm_num : (0 : ℝ) < 4) e1_pos]
      have h2 : 4 ≤ x * c := (div_le_iff₀ hc).mp h1
      linarith
    have hex4 : 4 ≤ e1 * x := by
      have h1 : 4 / e1 ≤ x := by linarith [div_pos (by norm_num : (0 : ℝ) < 4) hc]
      have h2 : 4 ≤ x * e1 := (div_le_iff₀ e1_pos).mp h1
      linarith
    set L : ℕ := ⌈(1 - δ) * e1 * x⌉₊
    set ML : ℕ := ⌊rL * e1 * x⌋₊
    set m0 : ℕ := ⌊e1 * x⌋₊
    set MR : ℕ := ⌈rR * e1 * x⌉₊
    set R : ℕ := ⌊(1 + δ) * e1 * x⌋₊
    have hL_ge1 : 1 ≤ L := by
      have : (0 : ℝ) < (1 - δ) * e1 * x := by nlinarith [e1_pos]
      exact Nat.one_le_iff_ne_zero.mpr (ne_of_gt (Nat.ceil_pos.mpr this))
    have hL_le_ML : L ≤ ML := by
      have h1 : (L : ℝ) < (1 - δ) * e1 * x + 1 := Nat.ceil_lt_add_one (by nlinarith [e1_pos])
      have h2 : rL * e1 * x - 1 < (ML : ℝ) := Nat.sub_one_lt_floor _
      have h3 : (L : ℝ) < (ML : ℝ) := by
        have hdiff : rL * e1 * x - (1 - δ) * e1 * x = c * x := by
          dsimp only [rL, c]; ring
        linarith
      exact_mod_cast le_of_lt h3
    have hML_le_m0 : ML ≤ m0 := by
      apply Nat.floor_mono
      nlinarith [e1_pos]
    have hm0_ge2 : 2 ≤ m0 := by
      have : (2 : ℝ) ≤ e1 * x := by linarith
      exact Nat.le_floor this
    have hm0_le_MR : m0 + 1 ≤ MR := by
      have h1 : (m0 : ℝ) ≤ e1 * x := Nat.floor_le (by linarith)
      have h2 : rR * e1 * x ≤ (MR : ℝ) := Nat.le_ceil _
      have h3 : (m0 : ℝ) + 1 ≤ (MR : ℝ) := by
        have hdiff : rR * e1 * x - e1 * x = c * x := by dsimp only [rR, c]; ring
        linarith
      exact_mod_cast h3
    have hMR_le_R : MR ≤ R := by
      have h1 : (MR : ℝ) < rR * e1 * x + 1 := Nat.ceil_lt_add_one (by nlinarith [e1_pos])
      have h2 : (1 + δ) * e1 * x - 1 < (R : ℝ) := Nat.sub_one_lt_floor _
      have h3 : (MR : ℝ) < (R : ℝ) := by
        have hdiff : (1 + δ) * e1 * x - rR * e1 * x = c * x := by dsimp only [rR, c]; ring
        linarith
      exact_mod_cast le_of_lt h3
    have hL_le_R : L ≤ R := le_trans hL_le_ML (le_trans hML_le_m0 (le_trans (Nat.le_succ m0) (le_trans hm0_le_MR hMR_le_R)))
    -- Split `F x` into `range L`, `Icc L R`, and `r ↦ R + 1 + r`
    have hF_split : F x = (∑ m ∈ Finset.range L, t x m) + (∑ m ∈ win δ x, t x m) +
        ∑' r : ℕ, t x (r + (R + 1)) := by
      rw [F, ← (summable_t x).sum_add_tsum_nat_add (R + 1)]
      congr 1
      have hunion : Finset.range (R + 1) = Finset.range L ∪ Finset.Icc L R := by
        ext m
        simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]
        omega
      rw [hunion, Finset.sum_union]
      · rfl
      · rw [Finset.disjoint_left]
        intro m hm1 hm2
        simp only [Finset.mem_range, Finset.mem_Icc] at hm1 hm2
        omega
    -- Left tail bound
    have hleft : ∑ m ∈ Finset.range L, t x m ≤
        rL ^ (-2 : ℝ) * (x * rL ^ (c * x)) * t x m0 := by
      have htm_le : ∀ m ∈ Finset.range L, t x m ≤ t x L := by
        intro m hm
        simp only [Finset.mem_range] at hm
        have hL_le_e1x : (L : ℝ) ≤ e1 * x :=
          le_trans (by exact_mod_cast le_trans hL_le_ML hML_le_m0) (Nat.floor_le (by linarith))
        cases m with
        | zero =>
          have ht01 : t x 0 ≤ t x 1 := by
            simp only [t, pow_zero, Nat.cast_zero, div_one, pow_one, Nat.cast_one]
            exact hx1
          exact le_trans ht01 (t_mono_left hx0 le_rfl hL_ge1 hL_le_e1x)
        | succ m =>
          exact t_mono_left hx0 (Nat.succ_le_succ (Nat.zero_le m)) (le_of_lt hm) hL_le_e1x
      have hsum_L : ∑ m ∈ Finset.range L, t x m ≤ (L : ℝ) * t x L := by
        calc ∑ m ∈ Finset.range L, t x m
            ≤ ∑ _m ∈ Finset.range L, t x L := Finset.sum_le_sum htm_le
          _ = (L : ℝ) * t x L := by simp
      have hL_le_x : (L : ℝ) ≤ x := by
        have h1 : (L : ℝ) ≤ e1 * x :=
          le_trans (by exact_mod_cast le_trans hL_le_ML hML_le_m0) (Nat.floor_le (by linarith))
        have he1_lt : e1 ≤ 1 := by
          rw [e1, Real.exp_le_one_iff]; norm_num
        nlinarith
      have htL : t x L ≤ rL ^ (ML - L) * t x ML :=
        t_decay_left hx0 hrL0 hL_ge1 hL_le_ML (Nat.floor_le (by nlinarith [e1_pos]))
      have htML : t x ML ≤ t x m0 :=
        t_mono_left hx0 (le_trans hL_ge1 hL_le_ML) hML_le_m0 (Nat.floor_le (by linarith))
      have hgap : c * x - 2 ≤ ((ML - L : ℕ) : ℝ) := by
        rw [Nat.cast_sub hL_le_ML]
        have h1 : (L : ℝ) < (1 - δ) * e1 * x + 1 := Nat.ceil_lt_add_one (by nlinarith [e1_pos])
        have h2 : rL * e1 * x - 1 < (ML : ℝ) := Nat.sub_one_lt_floor _
        have hdiff : rL * e1 * x - (1 - δ) * e1 * x = c * x := by dsimp only [rL, c]; ring
        linarith
      have hpow : rL ^ (ML - L) ≤ rL ^ (-2 : ℝ) * rL ^ (c * x) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hrL0]
        apply Real.rpow_le_rpow_of_exponent_ge hrL0 (le_of_lt hrL1)
        linarith
      calc ∑ m ∈ Finset.range L, t x m
          ≤ (L : ℝ) * t x L := hsum_L
        _ ≤ x * (rL ^ (ML - L) * t x m0) := by
              gcongr
              · exact le_of_lt (t_pos hx0 L)
              · exact le_trans htL (by gcongr)
        _ ≤ x * ((rL ^ (-2 : ℝ) * rL ^ (c * x)) * t x m0) := by
              gcongr
              exact le_of_lt (t_pos hx0 m0)
        _ = rL ^ (-2 : ℝ) * (x * rL ^ (c * x)) * t x m0 := by ring
    -- Right tail bound
    have hright : ∑' r : ℕ, t x (r + (R + 1)) ≤
        (2 * (1 + δ) / δ * rR⁻¹ ^ (-2 : ℝ)) * (x * rR⁻¹ ^ (c * x)) * t x m0 := by
      have hR1_ge : (1 + δ) * e1 * x ≤ ((R + 1 : ℕ) : ℝ) := by
        push_cast
        exact le_of_lt (Nat.lt_floor_add_one _)
      have hterm : ∀ r : ℕ, t x (r + (R + 1)) ≤ (1 + δ)⁻¹ ^ r * t x (R + 1) := by
        intro r
        have := t_decay_right hx0 (by linarith : 0 < 1 + δ) hR1_ge (Nat.le_add_left (R + 1) r)
        rwa [Nat.add_sub_cancel] at this
      have hsum_geom : Summable (fun r : ℕ => (1 + δ)⁻¹ ^ r * t x (R + 1)) :=
        (summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ (by linarith))).mul_right _
      have hsum_tail : Summable (fun r : ℕ => t x (r + (R + 1))) :=
        (summable_t x).comp_injective (add_left_injective (R + 1))
      have htail_le : ∑' r : ℕ, t x (r + (R + 1)) ≤ ((1 + δ) / δ) * t x (R + 1) := by
        calc ∑' r : ℕ, t x (r + (R + 1))
            ≤ ∑' r : ℕ, (1 + δ)⁻¹ ^ r * t x (R + 1) := hsum_tail.tsum_le_tsum hterm hsum_geom
          _ = (1 - (1 + δ)⁻¹)⁻¹ * t x (R + 1) := by
                rw [tsum_mul_right, tsum_geometric_of_lt_one (by positivity)
                  (inv_lt_one_of_one_lt₀ (by linarith))]
          _ = ((1 + δ) / δ) * t x (R + 1) := by
                congr 1
                have h1d : (1 + δ) ≠ 0 := by linarith
                have hd : δ ≠ 0 := ne_of_gt hδ0
                have hsub : 1 - (1 + δ)⁻¹ = δ / (1 + δ) := by field_simp; ring
                rw [hsub, inv_div]
      have htR1 : t x (R + 1) ≤ rR⁻¹ ^ (R + 1 - MR) * t x MR :=
        t_decay_right hx0 hrR0 (Nat.le_ceil _) (le_trans hMR_le_R (Nat.le_succ R))
      have htMR : t x MR ≤ t x (m0 + 1) :=
        t_antitone_right hx0 (by push_cast; exact le_of_lt (Nat.lt_floor_add_one _)) hm0_le_MR
      have htm01 : t x (m0 + 1) ≤ 2 * t x m0 := by
        have hstep := t_succ_le_mul hx0 (by omega : 1 ≤ m0)
        have hle2 : x / (Real.exp 1 * (m0 : ℝ)) ≤ 2 := by
          rw [div_le_iff₀ (by positivity)]
          have hm0_big : e1 * x - 1 < (m0 : ℝ) := Nat.sub_one_lt_floor _
          have hm0_half : e1 * x / 2 ≤ (m0 : ℝ) := by linarith
          calc x = 2 * (Real.exp 1 * (e1 * x / 2)) := by
                  rw [e1_eq_inv]; field_simp
            _ ≤ 2 * (Real.exp 1 * (m0 : ℝ)) := by gcongr
        calc t x (m0 + 1)
            ≤ (x / (Real.exp 1 * (m0 : ℝ))) * t x m0 := hstep
          _ ≤ 2 * t x m0 := by gcongr; exact le_of_lt (t_pos hx0 m0)
      have hgap : c * x - 2 ≤ ((R + 1 - MR : ℕ) : ℝ) := by
        rw [Nat.cast_sub (le_trans hMR_le_R (Nat.le_succ R))]
        push_cast
        have h1 : (MR : ℝ) < rR * e1 * x + 1 := Nat.ceil_lt_add_one (by nlinarith [e1_pos])
        have h2 : (1 + δ) * e1 * x < (R : ℝ) + 1 := Nat.lt_floor_add_one _
        have hdiff : (1 + δ) * e1 * x - rR * e1 * x = c * x := by dsimp only [rR, c]; ring
        linarith
      have hpow : rR⁻¹ ^ (R + 1 - MR) ≤ rR⁻¹ ^ (-2 : ℝ) * rR⁻¹ ^ (c * x) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add (inv_pos.mpr hrR0)]
        apply Real.rpow_le_rpow_of_exponent_ge (inv_pos.mpr hrR0)
          (le_of_lt (inv_lt_one_of_one_lt₀ hrR1))
        linarith
      calc ∑' r : ℕ, t x (r + (R + 1))
          ≤ ((1 + δ) / δ) * t x (R + 1) := htail_le
        _ ≤ ((1 + δ) / δ) * (rR⁻¹ ^ (R + 1 - MR) * (2 * t x m0)) := by
              gcongr
              exact le_trans htR1 (by gcongr; exact le_trans htMR htm01)
        _ ≤ ((1 + δ) / δ) * ((rR⁻¹ ^ (-2 : ℝ) * rR⁻¹ ^ (c * x)) * (2 * t x m0)) := by
              gcongr
              exact mul_nonneg (by norm_num) (le_of_lt (t_pos hx0 m0))
        _ = (2 * (1 + δ) / δ * rR⁻¹ ^ (-2 : ℝ)) * (1 * rR⁻¹ ^ (c * x)) * t x m0 := by ring
        _ ≤ (2 * (1 + δ) / δ * rR⁻¹ ^ (-2 : ℝ)) * (x * rR⁻¹ ^ (c * x)) * t x m0 := by
              have hnonneg1 : 0 ≤ 2 * (1 + δ) / δ * rR⁻¹ ^ (-2 : ℝ) :=
                mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _)
              have hnonneg2 : 0 ≤ rR⁻¹ ^ (c * x) := Real.rpow_nonneg (by positivity) _
              have hnonneg3 : 0 ≤ t x m0 := le_of_lt (t_pos hx0 m0)
              gcongr
    have htm0_le : t x m0 ≤ F x := t_le_F (le_of_lt hx0) m0
    have hFx0 : 0 ≤ F x := le_of_lt (F_pos hx0)
    have hnum : F x - ∑ m ∈ win δ x, t x m =
        (∑ m ∈ Finset.range L, t x m) + ∑' r : ℕ, t x (r + (R + 1)) := by
      linarith [hF_split]
    rw [hnum]
    calc ((∑ m ∈ Finset.range L, t x m) + ∑' r : ℕ, t x (r + (R + 1))) / F x
        ≤ ((rL ^ (-2 : ℝ) * (x * rL ^ (c * x)) +
            (2 * (1 + δ) / δ * rR⁻¹ ^ (-2 : ℝ)) * (x * rR⁻¹ ^ (c * x))) * t x m0) / F x := by
              gcongr
              linarith
      _ ≤ ((rL ^ (-2 : ℝ) * (x * rL ^ (c * x)) +
            (2 * (1 + δ) / δ * rR⁻¹ ^ (-2 : ℝ)) * (x * rR⁻¹ ^ (c * x))) * F x) / F x := by
              have h1 : 0 ≤ rL ^ (-2 : ℝ) * (x * rL ^ (c * x)) :=
                mul_nonneg (Real.rpow_nonneg (le_of_lt hrL0) _)
                  (mul_nonneg (le_of_lt hx0) (Real.rpow_nonneg (le_of_lt hrL0) _))
              have h2 : 0 ≤ (2 * (1 + δ) / δ * rR⁻¹ ^ (-2 : ℝ)) * (x * rR⁻¹ ^ (c * x)) :=
                mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _))
                  (mul_nonneg (le_of_lt hx0) (Real.rpow_nonneg (by positivity) _))
              have hsum0 : 0 ≤ rL ^ (-2 : ℝ) * (x * rL ^ (c * x)) +
                  (2 * (1 + δ) / δ * rR⁻¹ ^ (-2 : ℝ)) * (x * rR⁻¹ ^ (c * x)) := by linarith
              gcongr
      _ = rL ^ (-2 : ℝ) * (x * rL ^ (c * x)) +
            (2 * (1 + δ) / δ * rR⁻¹ ^ (-2 : ℝ)) * (x * rR⁻¹ ^ (c * x)) := by
              field_simp [ne_of_gt (F_pos hx0)]

/-! ### Step 8: Limit of `F (x + 1) / F x` -/

lemma tendsto_one_plus_inv_rpow (c : ℝ) :
    Tendsto (fun x : ℝ => (1 + 1 / x) ^ (c * x)) atTop (𝓝 (Real.exp c)) := by
  have hlog : Tendsto (fun x : ℝ => Real.log (1 + 1 / x) * (c * x)) atTop (𝓝 c) := by
    have hderiv := (Real.hasDerivAt_log (one_ne_zero : (1 : ℝ) ≠ 0)).tendsto_slope_zero_right
    have hinv : Tendsto (fun x : ℝ => 1 / x) atTop (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      exact ⟨tendsto_const_nhds.div_atTop tendsto_id,
        Filter.eventually_atTop.mpr ⟨1, fun x hx => div_pos one_pos (lt_of_lt_of_le zero_lt_one hx)⟩⟩
    have hcomp := (hderiv.comp hinv).const_mul c
    simp only [inv_one, mul_one] at hcomp
    refine hcomp.congr' (Filter.eventually_atTop.mpr ⟨1, fun x hx => ?_⟩)
    simp only [Function.comp_apply, smul_eq_mul, Real.log_one, sub_zero]
    have hx0 : x ≠ 0 := by linarith
    field_simp
  have hexp := Real.continuous_exp.continuousAt.tendsto.comp hlog
  refine hexp.congr' (Filter.eventually_atTop.mpr ⟨1, fun x hx => ?_⟩)
  simp only [Function.comp_apply]
  rw [Real.rpow_def_of_pos (by positivity)]

lemma tendsto_F_ratio : Tendsto (fun x : ℝ => F (x + 1) / F x) atTop (𝓝 (Real.exp e1)) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    have hcont : Continuous (fun δ : ℝ => Real.exp ((1 - δ) * e1)) := by fun_prop
    have h0 : a < Real.exp ((1 - 0) * e1) := by simpa using ha
    have hev := hcont.continuousAt.eventually (Ioi_mem_nhds h0)
    rw [Metric.eventually_nhds_iff] at hev
    obtain ⟨r, hr, hmem⟩ := hev
    set δ : ℝ := min (r / 2) (1 / 4)
    have hδ0 : 0 < δ := lt_min (half_pos hr) (by norm_num)
    have hδ1 : δ < 1 / 2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have ha' : a < Real.exp ((1 - δ) * e1) := by
      apply hmem
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ0]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr)
    have hW1 : Tendsto (fun x : ℝ => (∑ m ∈ win δ x, t x m) / F x) atTop (𝓝 1) :=
      tendsto_win_div_F hδ0 hδ1
    have hW2_sub : Tendsto (fun x : ℝ => (∑ m ∈ win (δ / 2) (x + 1), t (x + 1) m) / F (x + 1))
        atTop (𝓝 1) :=
      (tendsto_win_div_F (half_pos hδ0) (by linarith)).comp (tendsto_id.atTop_add tendsto_const_nhds)
    have hW2 : Tendsto (fun x : ℝ => (∑ m ∈ win δ x, t (x + 1) m) / F (x + 1)) atTop (𝓝 1) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hW2_sub tendsto_const_nhds
      · refine Filter.eventually_atTop.mpr ⟨max 1 (2 / δ + 2), fun x hx => ?_⟩
        have hx1 : 1 ≤ x := le_trans (le_max_left _ _) hx
        have hsub : win (δ / 2) (x + 1) ⊆ win δ x := by
          intro m hm
          simp only [win, Finset.mem_Icc] at hm ⊢
          refine ⟨le_trans (Nat.ceil_mono ?_) hm.1, le_trans hm.2 (Nat.floor_mono ?_)⟩
          · have hbase : (1 - δ) * x ≤ (1 - δ / 2) * (x + 1) := by nlinarith
            nlinarith [e1_pos]
          · have hxd : 2 / δ + 2 ≤ x := le_trans (le_max_right _ _) hx
            have : 2 + 2 * δ ≤ δ * x := by
              have h1 : 2 / δ ≤ x - 2 := by linarith
              have h2 : 2 ≤ (x - 2) * δ := (div_le_iff₀ hδ0).mp h1
              linarith
            nlinarith [e1_pos]
        exact div_le_div_of_nonneg_right
          (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ => t_nonneg (by linarith) m))
          (le_of_lt (F_pos (by linarith)))
      · refine Filter.eventually_atTop.mpr ⟨1, fun x hx => ?_⟩
        rw [div_le_one (F_pos (by linarith))]
        exact (summable_t (x + 1)).sum_le_tsum (win δ x) (fun m _ => t_nonneg (by linarith) m)
    have hpow := tendsto_one_plus_inv_rpow ((1 - δ) * e1)
    have hprod : Tendsto (fun x : ℝ =>
        (1 + 1 / x) ^ ((1 - δ) * e1 * x) *
          ((∑ m ∈ win δ x, t x m) / F x) /
          ((∑ m ∈ win δ x, t (x + 1) m) / F (x + 1)))
        atTop (𝓝 (Real.exp ((1 - δ) * e1) * 1 / 1)) :=
      (hpow.mul hW1).div hW2 one_ne_zero
    rw [mul_one, div_one] at hprod
    filter_upwards [hprod.eventually (Ioi_mem_nhds ha'),
      hW2.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
      Filter.eventually_ge_atTop (1 : ℝ)] with x hxprod hxW2 hx1
    have hx0 : 0 < x := by linarith
    have hW2pos : 0 < ∑ m ∈ win δ x, t (x + 1) m := by
      have : 0 < (∑ m ∈ win δ x, t (x + 1) m) / F (x + 1) := by linarith
      exact (div_pos_iff_of_pos_right (F_pos (by linarith))).mp this
    have hsum_le : (1 + 1 / x) ^ ((1 - δ) * e1 * x) * ∑ m ∈ win δ x, t x m ≤
        ∑ m ∈ win δ x, t (x + 1) m := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro m hm
      simp only [win, Finset.mem_Icc] at hm
      have hm_ge : (1 - δ) * e1 * x ≤ (m : ℝ) := Nat.le_of_ceil_le hm.1
      have hratio : t (x + 1) m = (1 + 1 / x) ^ m * t x m := by
        simp only [t]
        have : x + 1 = (1 + 1 / x) * x := by field_simp
        rw [this, mul_pow]
        ring
      rw [hratio]
      gcongr
      · exact le_of_lt (t_pos hx0 m)
      · rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith [div_pos one_pos hx0]) hm_ge
    have hle : (1 + 1 / x) ^ ((1 - δ) * e1 * x) *
        ((∑ m ∈ win δ x, t x m) / F x) /
        ((∑ m ∈ win δ x, t (x + 1) m) / F (x + 1)) ≤ F (x + 1) / F x := by
      have hFx : 0 < F x := F_pos hx0
      have hFx1 : 0 < F (x + 1) := F_pos (by linarith)
      rw [div_le_div_iff₀ (div_pos hW2pos hFx1) hFx]
      have : (1 + 1 / x) ^ ((1 - δ) * e1 * x) * ((∑ m ∈ win δ x, t x m) / F x) * F x =
          (1 + 1 / x) ^ ((1 - δ) * e1 * x) * ∑ m ∈ win δ x, t x m := by field_simp
      rw [this]
      have : F (x + 1) * ((∑ m ∈ win δ x, t (x + 1) m) / F (x + 1)) =
          ∑ m ∈ win δ x, t (x + 1) m := by field_simp
      rw [this]
      exact hsum_le
    exact lt_of_lt_of_le hxprod hle
  · intro b hb
    have hcont : Continuous (fun δ : ℝ => Real.exp ((1 + δ) * e1)) := by fun_prop
    have h0 : Real.exp ((1 + 0) * e1) < b := by simpa using hb
    have hev := hcont.continuousAt.eventually (Iio_mem_nhds h0)
    rw [Metric.eventually_nhds_iff] at hev
    obtain ⟨r, hr, hmem⟩ := hev
    set δ : ℝ := min (r / 2) (1 / 4)
    have hδ0 : 0 < δ := lt_min (half_pos hr) (by norm_num)
    have hδ1 : δ < 1 / 2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have hb' : Real.exp ((1 + δ) * e1) < b := by
      apply hmem
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ0]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr)
    have hW1 : Tendsto (fun x : ℝ => (∑ m ∈ win δ x, t x m) / F x) atTop (𝓝 1) :=
      tendsto_win_div_F hδ0 hδ1
    have hW2_sub : Tendsto (fun x : ℝ => (∑ m ∈ win (δ / 2) (x + 1), t (x + 1) m) / F (x + 1))
        atTop (𝓝 1) :=
      (tendsto_win_div_F (half_pos hδ0) (by linarith)).comp (tendsto_id.atTop_add tendsto_const_nhds)
    have hW2 : Tendsto (fun x : ℝ => (∑ m ∈ win δ x, t (x + 1) m) / F (x + 1)) atTop (𝓝 1) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hW2_sub tendsto_const_nhds
      · refine Filter.eventually_atTop.mpr ⟨max 1 (2 / δ + 2), fun x hx => ?_⟩
        have hx1 : 1 ≤ x := le_trans (le_max_left _ _) hx
        have hsub : win (δ / 2) (x + 1) ⊆ win δ x := by
          intro m hm
          simp only [win, Finset.mem_Icc] at hm ⊢
          refine ⟨le_trans (Nat.ceil_mono ?_) hm.1, le_trans hm.2 (Nat.floor_mono ?_)⟩
          · have hbase : (1 - δ) * x ≤ (1 - δ / 2) * (x + 1) := by nlinarith
            nlinarith [e1_pos]
          · have hxd : 2 / δ + 2 ≤ x := le_trans (le_max_right _ _) hx
            have : 2 + 2 * δ ≤ δ * x := by
              have h1 : 2 / δ ≤ x - 2 := by linarith
              have h2 : 2 ≤ (x - 2) * δ := (div_le_iff₀ hδ0).mp h1
              linarith
            nlinarith [e1_pos]
        exact div_le_div_of_nonneg_right
          (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ => t_nonneg (by linarith) m))
          (le_of_lt (F_pos (by linarith)))
      · refine Filter.eventually_atTop.mpr ⟨1, fun x hx => ?_⟩
        rw [div_le_one (F_pos (by linarith))]
        exact (summable_t (x + 1)).sum_le_tsum (win δ x) (fun m _ => t_nonneg (by linarith) m)
    have hpow := tendsto_one_plus_inv_rpow ((1 + δ) * e1)
    have hprod : Tendsto (fun x : ℝ =>
        (1 + 1 / x) ^ ((1 + δ) * e1 * x) *
          ((∑ m ∈ win δ x, t x m) / F x) /
          ((∑ m ∈ win δ x, t (x + 1) m) / F (x + 1)))
        atTop (𝓝 (Real.exp ((1 + δ) * e1) * 1 / 1)) :=
      (hpow.mul hW1).div hW2 one_ne_zero
    rw [mul_one, div_one] at hprod
    filter_upwards [hprod.eventually (Iio_mem_nhds hb'),
      hW2.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
      Filter.eventually_ge_atTop (1 : ℝ)] with x hxprod hxW2 hx1
    have hx0 : 0 < x := by linarith
    have hW2pos : 0 < ∑ m ∈ win δ x, t (x + 1) m := by
      have : 0 < (∑ m ∈ win δ x, t (x + 1) m) / F (x + 1) := by linarith
      exact (div_pos_iff_of_pos_right (F_pos (by linarith))).mp this
    have hsum_ge : ∑ m ∈ win δ x, t (x + 1) m ≤
        (1 + 1 / x) ^ ((1 + δ) * e1 * x) * ∑ m ∈ win δ x, t x m := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro m hm
      simp only [win, Finset.mem_Icc] at hm
      have hm_le : (m : ℝ) ≤ (1 + δ) * e1 * x :=
        le_trans (by exact_mod_cast hm.2)
          (Nat.floor_le (mul_nonneg (mul_nonneg (by linarith) (le_of_lt e1_pos)) (le_of_lt hx0)))
      have hratio : t (x + 1) m = (1 + 1 / x) ^ m * t x m := by
        simp only [t]
        have : x + 1 = (1 + 1 / x) * x := by field_simp
        rw [this, mul_pow]
        ring
      rw [hratio]
      gcongr
      · exact le_of_lt (t_pos hx0 m)
      · rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith [div_pos one_pos hx0]) hm_le
    have hle : F (x + 1) / F x ≤
        (1 + 1 / x) ^ ((1 + δ) * e1 * x) *
          ((∑ m ∈ win δ x, t x m) / F x) /
          ((∑ m ∈ win δ x, t (x + 1) m) / F (x + 1)) := by
      have hFx : 0 < F x := F_pos hx0
      have hFx1 : 0 < F (x + 1) := F_pos (by linarith)
      rw [div_le_div_iff₀ hFx (div_pos hW2pos hFx1)]
      have : F (x + 1) * ((∑ m ∈ win δ x, t (x + 1) m) / F (x + 1)) =
          ∑ m ∈ win δ x, t (x + 1) m := by field_simp
      rw [this]
      have : (1 + 1 / x) ^ ((1 + δ) * e1 * x) * ((∑ m ∈ win δ x, t x m) / F x) * F x =
          (1 + 1 / x) ^ ((1 + δ) * e1 * x) * ∑ m ∈ win δ x, t x m := by field_simp
      rw [this]
      exact hsum_ge
    exact lt_of_le_of_lt hle hxprod

/-! ### Step 9: Combine to prove `OMA.S_oeis_a107055.main` -/

lemma tendsto_S_atTop : Tendsto S atTop atTop := by
  have hF_top : Tendsto F atTop atTop := by
    apply tendsto_atTop_mono' atTop (f₁ := fun x => x)
    · refine Filter.eventually_atTop.mpr ⟨0, fun x hx => ?_⟩
      simpa [t] using t_le_F hx 1
    · exact tendsto_id
  have hprod : Tendsto (fun x : ℝ => (S x / F x) * F x) atTop atTop :=
    Filter.Tendsto.pos_mul_atTop zero_lt_one tendsto_S_div_F hF_top
  refine hprod.congr' (Filter.eventually_atTop.mpr ⟨1, fun x hx => ?_⟩)
  field_simp [ne_of_gt (F_pos (by linarith))]

lemma tendsto_S_ratio :
    Tendsto (fun x : ℝ => S (x + 1) / S x) atTop (𝓝 (Real.exp e1)) := by
  have h1 : Tendsto (fun x : ℝ => S (x + 1) / F (x + 1)) atTop (𝓝 1) :=
    tendsto_S_div_F.comp (tendsto_id.atTop_add tendsto_const_nhds)
  have h2 : Tendsto (fun x : ℝ => (S (x + 1) / F (x + 1)) * (F (x + 1) / F x) / (S x / F x))
      atTop (𝓝 (1 * Real.exp e1 / 1)) :=
    (h1.mul tendsto_F_ratio).div tendsto_S_div_F one_ne_zero
  rw [one_mul, div_one] at h2
  refine h2.congr' ?_
  filter_upwards [tendsto_S_atTop.eventually (Filter.eventually_gt_atTop (0 : ℝ)),
    Filter.eventually_ge_atTop (1 : ℝ)] with x hxS hx1
  have hFx : F x ≠ 0 := ne_of_gt (F_pos (by linarith))
  have hFx1 : F (x + 1) ≠ 0 := ne_of_gt (F_pos (by linarith))
  have hSx : S x ≠ 0 := ne_of_gt hxS
  field_simp

lemma tendsto_floor_div_self :
    Tendsto (fun x : ℝ => ((⌊S x⌋ : ℤ) : ℝ) / S x) atTop (𝓝 1) := by
  have hinv : Tendsto (fun x : ℝ => 1 - 1 / S x) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_S_atTop)
  rw [sub_zero] at hinv
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hinv tendsto_const_nhds
  · filter_upwards [tendsto_S_atTop.eventually (Filter.eventually_gt_atTop (0 : ℝ))] with x hx
    have hfl : S x - 1 < ((⌊S x⌋ : ℤ) : ℝ) := Int.sub_one_lt_floor (S x)
    rw [show 1 - 1 / S x = (S x - 1) / S x by field_simp]
    exact div_le_div_of_nonneg_right (le_of_lt hfl) (le_of_lt hx)
  · filter_upwards [tendsto_S_atTop.eventually (Filter.eventually_gt_atTop (0 : ℝ))] with x hx
    exact (div_le_one hx).mpr (Int.floor_le (S x))

end OMA.A107055Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a107055.main := by
  open Filter Topology OMA.S_oeis_a107055 OMA.A107055Proof in
  have hnat : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) atTop atTop := by
    have : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    simpa [Nat.cast_add, Nat.cast_one] using this
  have hfl1 := tendsto_floor_div_self.comp hnat
  have hfl2 := tendsto_floor_div_self.comp (hnat.comp (tendsto_add_atTop_nat 1))
  have hSrat := tendsto_S_ratio.comp hnat
  have hcomb : Tendsto (fun n : ℕ =>
      (((⌊S ((n + 1 + 1 : ℕ) : ℝ)⌋ : ℤ) : ℝ) / S ((n + 1 + 1 : ℕ) : ℝ)) *
        (S (((n + 1 : ℕ) : ℝ) + 1) / S ((n + 1 : ℕ) : ℝ)) /
        (((⌊S ((n + 1 : ℕ) : ℝ)⌋ : ℤ) : ℝ) / S ((n + 1 : ℕ) : ℝ)))
      atTop (𝓝 (1 * Real.exp e1 / 1)) :=
    (hfl2.mul hSrat).div hfl1 one_ne_zero
  rw [one_mul, div_one, e1] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [(tendsto_S_atTop.comp hnat).eventually (Filter.eventually_gt_atTop (1 : ℝ)),
    (tendsto_S_atTop.comp (hnat.comp (tendsto_add_atTop_nat 1))).eventually
      (Filter.eventually_gt_atTop (1 : ℝ))] with n hn hn2
  simp only [Function.comp_apply] at hn hn2
  have hS1 : S ((n + 1 : ℕ) : ℝ) ≠ 0 := by linarith
  have hcast : ((n + 1 + 1 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
  have hflpos : (0 : ℝ) < ((⌊S ((n + 1 : ℕ) : ℝ)⌋ : ℤ) : ℝ) := by
    have : (1 : ℝ) ≤ ((⌊S ((n + 1 : ℕ) : ℝ)⌋ : ℤ) : ℝ) := by
      exact_mod_cast (Int.le_floor.mpr (by exact_mod_cast le_of_lt hn) : (1 : ℤ) ≤ ⌊S ((n + 1 : ℕ) : ℝ)⌋)
    linarith
  have ha1 : (a n : ℝ) = ((⌊S ((n + 1 : ℕ) : ℝ)⌋ : ℤ) : ℝ) := rfl
  have ha2 : (a (n + 1) : ℝ) = ((⌊S ((n + 1 + 1 : ℕ) : ℝ)⌋ : ℤ) : ℝ) := rfl
  rw [ha1, ha2, hcast]
  have hS2 : S (((n + 1 : ℕ) : ℝ) + 1) ≠ 0 := by
    rw [hcast] at hn2
    linarith
  field_simp
