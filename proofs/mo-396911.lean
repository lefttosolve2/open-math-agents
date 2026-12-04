import OMAStatements.S_mo_396911
import Mathlib

-- Credit: @Oceanswave
/-! Direct proof of `mo-396911`: take `r = ⌊2 K⌋₊ + 1`, `m = r ^ 2`, and the block-Rademacher
vector `y b s (c, j) = if b = c then ±1 else 0` with unit-norm weights `w (false, j) = 1 / r`
and `w (true, j) = 0`. Every linear functional `⟨v, y⟩` is sub-Gaussian via `cosh x ≤ exp (x^2 / 2)`,
while `|∑ i, w i * (y_i^2 - 1/2)| = r / 2 > K` deterministically, making the exponential moment
exceed `e > 2`. -/

open OMA.S_mo_396911

theorem OMA.solution : type_of% @OMA.S_mo_396911.main := by
  intro K hK
  let r : ℕ := ⌊2 * K⌋₊ + 1
  have hr_pos : 0 < r := Nat.succ_pos _
  have hr_real : (0 : ℝ) < r := by positivity
  have hrne : (r : ℝ) ≠ 0 := ne_of_gt hr_real
  have hr_gt : 2 * K < (r : ℝ) := by simpa [r] using Nat.lt_floor_add_one (2 * K)
  let m : ℕ := r ^ 2
  have hm_pos : 0 < m := by positivity
  have hmr : (m : ℝ) = (r : ℝ) ^ 2 := by simp [m]
  let sgn : Bool → ℝ := fun b => if b then 1 else -1
  have hsgn_sq : ∀ a : Bool, (sgn a) ^ 2 = 1 := fun a => by cases a <;> norm_num [sgn]
  let y : Bool → (Fin m → Bool) → Bool × Fin m → ℝ :=
    fun b s i => if b = i.1 then sgn (s i.2) else 0
  let w : Bool × Fin m → ℝ := fun i => if i.1 = false then (r : ℝ)⁻¹ else 0
  have htf : ¬ (true = false) := by decide
  have hft : ¬ (false = true) := by decide
  refine ⟨m, hm_pos, y, w, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨c, j⟩
    cases c
    · dsimp only [w]
      rw [if_pos rfl]
      positivity
    · dsimp only [w]
      rw [if_neg htf]
  · rw [Fintype.sum_prod_type, Fintype.sum_bool]
    dsimp only [w]
    simp only [Bool.true_eq_false, ↓reduceIte,
      zero_pow (by norm_num : 2 ≠ 0), Finset.sum_const_zero, zero_add,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hmr]
    field_simp
  · have hsum_sgn : ∀ j : Fin m, ∑ s : Fin m → Bool, sgn (s j) = 0 := by
      intro j
      have h : ∑ s : Fin m → Bool, sgn (s j) =
          ∑ s : Fin m → Bool, ∏ k : Fin m, (if k = j then sgn (s k) else 1) := by
        refine Finset.sum_congr rfl fun s _ => ?_
        simp
      rw [h, ← Fintype.prod_sum (fun k b => if k = j then sgn b else 1)]
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      simp [sgn]
    rintro ⟨c, j⟩
    cases c <;> simp [mean, y, hsum_sgn j]
  · intro b s
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    cases b <;> simp [y, hsgn_sq]
  · intro v t
    have hblock : ∀ b : Bool,
        (∑ s : Fin m → Bool, Real.exp (t * ∑ i, v i * y b s i)) / (2 ^ m : ℝ) ≤
          Real.exp (t ^ 2 * (∑ i, (v i) ^ 2) / 2) := by
      intro b
      have hexp : ∀ s : Fin m → Bool,
          Real.exp (t * ∑ i, v i * y b s i) =
            ∏ j : Fin m, Real.exp (t * v (b, j) * sgn (s j)) := by
        intro s
        have hsum : t * ∑ i, v i * y b s i = ∑ j : Fin m, t * v (b, j) * sgn (s j) := by
          rw [Fintype.sum_prod_type, Fintype.sum_bool]
          cases b <;> simp [y, Finset.mul_sum, mul_assoc]
        rw [hsum, Real.exp_sum]
      have hprod : ∑ s : Fin m → Bool, Real.exp (t * ∑ i, v i * y b s i) =
          (2 ^ m : ℝ) * ∏ j : Fin m, Real.cosh (t * v (b, j)) := by
        simp_rw [hexp]
        rw [← Fintype.prod_sum (fun j a => Real.exp (t * v (b, j) * sgn a))]
        have h2 : (2 ^ m : ℝ) = ∏ _j : Fin m, (2 : ℝ) := by simp
        rw [h2, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [Fintype.sum_bool, Real.cosh_eq]
        simp only [sgn, Bool.false_eq_true, ↓reduceIte, mul_one, mul_neg_one]
        ring
      rw [hprod, mul_div_cancel_left₀ _ (by positivity : (2 ^ m : ℝ) ≠ 0)]
      calc ∏ j : Fin m, Real.cosh (t * v (b, j))
          ≤ ∏ j : Fin m, Real.exp ((t * v (b, j)) ^ 2 / 2) :=
            Finset.prod_le_prod (fun j _ => le_of_lt (Real.cosh_pos _))
              (fun j _ => Real.cosh_le_exp_half_sq _)
        _ = Real.exp (∑ j : Fin m, (t * v (b, j)) ^ 2 / 2) := (Real.exp_sum _ _).symm
        _ = Real.exp (t ^ 2 * (∑ j : Fin m, (v (b, j)) ^ 2) / 2) := by
            congr 1
            rw [← Finset.sum_div, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun j _ => ?_
            ring
        _ ≤ Real.exp (t ^ 2 * (∑ i, (v i) ^ 2) / 2) := by
            apply Real.exp_le_exp.mpr
            have hle : ∑ j : Fin m, (v (b, j)) ^ 2 ≤ ∑ i, (v i) ^ 2 := by
              rw [Fintype.sum_prod_type, Fintype.sum_bool]
              cases b
              · linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => sq_nonneg (v (true, j))]
              · linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => sq_nonneg (v (false, j))]
            have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
            nlinarith
    have hmean : mean (fun b s => Real.exp (t * ∑ i, v i * y b s i)) =
        ((∑ s, Real.exp (t * ∑ i, v i * y false s i)) / (2 ^ m : ℝ) +
          (∑ s, Real.exp (t * ∑ i, v i * y true s i)) / (2 ^ m : ℝ)) / 2 := by
      simp only [mean]
      rw [← add_div, div_div, mul_comm (2 ^ m : ℝ) 2]
    rw [hmean]
    linarith [hblock false, hblock true]
  · have hcard : (Fintype.card (Fin m → Bool) : ℝ) = (2 ^ m : ℝ) := by simp
    have h2m : (2 ^ m : ℝ) ≠ 0 := by positivity
    have hmean_sq : ∀ i : Bool × Fin m, mean (fun b' s' => (y b' s' i) ^ 2) = 1 / 2 := by
      rintro ⟨c, j⟩
      cases c
      · dsimp only [mean, y]
        simp only [Bool.true_eq_false, ↓reduceIte, hsgn_sq,
          zero_pow (by norm_num : 2 ≠ 0), Finset.sum_const_zero, add_zero,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hcard]
        field_simp
      · dsimp only [mean, y]
        simp only [Bool.false_eq_true, ↓reduceIte, hsgn_sq,
          zero_pow (by norm_num : 2 ≠ 0), Finset.sum_const_zero, zero_add,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hcard]
        field_simp
    have habs : ∀ b s,
        |∑ i, w i * ((y b s i) ^ 2 - mean (fun b' s' => (y b' s' i) ^ 2))| = (r : ℝ) / 2 := by
      intro b s
      simp_rw [hmean_sq]
      rw [Fintype.sum_prod_type, Fintype.sum_bool]
      cases b
      · dsimp only [w, y]
        simp only [Bool.true_eq_false, ↓reduceIte,
          zero_mul, Finset.sum_const_zero, zero_add, hsgn_sq,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hmr]
        have hval : (r : ℝ) ^ 2 * ((r : ℝ)⁻¹ * (1 - 1 / 2)) = (r : ℝ) / 2 := by
          rw [sq, mul_assoc, ← mul_assoc (r : ℝ) (r : ℝ)⁻¹, mul_inv_cancel₀ hrne, one_mul]
          ring
        rw [hval, abs_of_pos (by positivity)]
      · dsimp only [w, y]
        simp only [Bool.true_eq_false, ↓reduceIte,
          zero_mul, Finset.sum_const_zero, zero_add, zero_pow (by norm_num : 2 ≠ 0),
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hmr]
        have hval : (r : ℝ) ^ 2 * ((r : ℝ)⁻¹ * (0 - 1 / 2)) = -((r : ℝ) / 2) := by
          rw [sq, mul_assoc, ← mul_assoc (r : ℝ) (r : ℝ)⁻¹, mul_inv_cancel₀ hrne, one_mul]
          ring
        rw [hval, abs_neg, abs_of_pos (by positivity)]
    simp_rw [habs]
    have hconst : mean (m := m) (fun _ _ => Real.exp ((r : ℝ) / 2 / K)) =
        Real.exp ((r : ℝ) / 2 / K) := by
      simp only [mean, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
      rw [← two_mul, ← mul_assoc, mul_div_cancel_left₀ _ (by positivity : (2 : ℝ) * 2 ^ m ≠ 0)]
    rw [hconst]
    have hgt : 1 < (r : ℝ) / 2 / K := by
      rw [div_div, one_lt_div (by positivity)]
      linarith
    linarith [Real.add_one_le_exp ((r : ℝ) / 2 / K)]
