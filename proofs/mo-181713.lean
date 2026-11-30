import OMAStatements.S_mo_181713
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_181713.main := by
  classical
  intro g α hg hα s hs
  rcases hg with ⟨C, hC⟩
  have hp : 1 < s.re - 1 / 2 := by
    linarith
  have hsum_pow : Summable (fun n : ℕ =>
      (n : ℝ) ^ (-(s.re - 1 / 2) : ℝ)) := by
    have h := (Real.summable_one_div_nat_rpow).2 hp
    simpa only [Real.rpow_neg (Nat.cast_nonneg _), one_div] using h
  have hmajor : Summable (fun n : ℕ =>
      (C : ℝ) * (n : ℝ) ^ (-(s.re - 1 / 2) : ℝ)) :=
    hsum_pow.mul_left (C : ℝ)
  let a : ∀ n, Fin (g n) → ℂ := fun n i =>
    α n i * Complex.cpow (n : ℂ) (-s)
  have ha_pow : ∀ n, 2 ≤ n → ∀ i : Fin (g n),
      ‖a n i‖ ≤ (n : ℝ) ^ (-(s.re - 1 / 2) : ℝ) := by
    intro n hn i
    have hnR : (0 : ℝ) < n := by
      exact_mod_cast (show 0 < n by omega)
    have hcpow : ‖Complex.cpow (n : ℂ) (-s)‖ =
        (n : ℝ) ^ (-s.re : ℝ) := by
      change ‖(n : ℂ) ^ (-s)‖ = (n : ℝ) ^ (-s.re : ℝ)
      have hcast : (n : ℂ) = ((n : ℝ) : ℂ) := (Complex.ofReal_natCast n).symm
      rw [hcast, Complex.norm_cpow_eq_rpow_re_of_pos hnR, Complex.neg_re]
    calc
      ‖a n i‖ = ‖α n i‖ * ‖Complex.cpow (n : ℂ) (-s)‖ := by
        simp only [a, norm_mul]
      _ ≤ Real.sqrt (n : ℝ) * ‖Complex.cpow (n : ℂ) (-s)‖ :=
        mul_le_mul_of_nonneg_right (hα n hn i) (norm_nonneg _)
      _ = Real.sqrt (n : ℝ) * (n : ℝ) ^ (-s.re : ℝ) := by
        rw [hcpow]
      _ = (n : ℝ) ^ (-(s.re - 1 / 2) : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hnR]
        congr 1
        ring
  have hf_bound : ∀ n : ℕ,
      (if 2 ≤ n then ∑ i : Fin (g n), ‖a n i‖ else 0) ≤
        (C : ℝ) * (n : ℝ) ^ (-(s.re - 1 / 2) : ℝ) := by
    intro n
    by_cases hn : 2 ≤ n
    · rw [if_pos hn]
      calc
        (∑ i : Fin (g n), ‖a n i‖) ≤
            ∑ _i : Fin (g n), (n : ℝ) ^ (-(s.re - 1 / 2) : ℝ) :=
          Finset.sum_le_sum fun i _ => ha_pow n hn i
        _ = (g n : ℝ) * (n : ℝ) ^ (-(s.re - 1 / 2) : ℝ) := by
          simp
        _ ≤ (C : ℝ) * (n : ℝ) ^ (-(s.re - 1 / 2) : ℝ) := by
          apply mul_le_mul_of_nonneg_right
          · exact_mod_cast hC n
          · exact Real.rpow_nonneg (Nat.cast_nonneg n) _
    · rw [if_neg hn]
      positivity
  have hfa : Summable (fun n : ℕ =>
      if 2 ≤ n then ∑ i : Fin (g n), ‖a n i‖ else 0) :=
    Summable.of_nonneg_of_le
      (fun n => by split_ifs <;> positivity) hf_bound hmajor
  have hr_half : ∀ n : ℕ, 2 ≤ n →
      (n : ℝ) ^ (-(s.re - 1 / 2) : ℝ) ≤ 1 / 2 := by
    intro n hn
    have hn1 : (1 : ℝ) ≤ n := by
      exact_mod_cast (show 1 ≤ n by omega)
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hnpos : (0 : ℝ) < n := by linarith
    calc
      (n : ℝ) ^ (-(s.re - 1 / 2) : ℝ) ≤ (n : ℝ) ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
      _ = (n : ℝ)⁻¹ := by rw [Real.rpow_neg_one]
      _ ≤ (2 : ℝ)⁻¹ := by
        simp only [inv_eq_one_div]
        exact (div_le_div_iff₀ hnpos (by norm_num)).2 (by nlinarith)
      _ = 1 / 2 := by norm_num
  have ha_half : ∀ n, 2 ≤ n → ∀ i : Fin (g n), ‖a n i‖ ≤ 1 / 2 := by
    intro n hn i
    exact (ha_pow n hn i).trans (hr_half n hn)
  let b : ∀ n, Fin (g n) → ℂ := fun n i =>
    a n i * (1 - a n i)⁻¹
  have hfactor : ∀ n, 2 ≤ n → ∀ i : Fin (g n),
      ‖b n i‖ ≤ 2 * ‖a n i‖ ∧ ‖b n i‖ ≤ 1 ∧
        (1 - a n i)⁻¹ = 1 + b n i := by
    intro n hn i
    have hai := ha_half n hn i
    have hne : (1 : ℂ) - a n i ≠ 0 := by
      intro hz
      have heq : (1 : ℂ) = a n i := sub_eq_zero.mp hz
      rw [← heq, norm_one] at hai
      norm_num at hai
    have hden : (1 / 2 : ℝ) ≤ ‖(1 : ℂ) - a n i‖ := by
      have hnorm := norm_sub_norm_le (1 : ℂ) (a n i)
      rw [norm_one] at hnorm
      linarith
    have hinv : ‖((1 : ℂ) - a n i)⁻¹‖ ≤ 2 := by
      rw [norm_inv]
      have hpos : 0 < ‖(1 : ℂ) - a n i‖ := by linarith
      rw [inv_eq_one_div, div_le_iff₀ hpos]
      nlinarith
    have hbn : ‖b n i‖ ≤ 2 * ‖a n i‖ := by
      calc
        ‖b n i‖ = ‖a n i‖ * ‖((1 : ℂ) - a n i)⁻¹‖ := by
          simp only [b, norm_mul]
        _ ≤ ‖a n i‖ * 2 :=
          mul_le_mul_of_nonneg_left hinv (norm_nonneg _)
        _ = 2 * ‖a n i‖ := by ring
    have hid : (1 - a n i)⁻¹ = 1 + b n i := by
      change (1 - a n i)⁻¹ = 1 + a n i * (1 - a n i)⁻¹
      field_simp [hne] <;> ring
    exact ⟨hbn, by nlinarith, hid⟩
  have hprod_bound : ∀ (m : ℕ) (u : Fin m → ℂ),
      (∀ i, ‖u i‖ ≤ 1) →
      ‖∏ i, (1 + u i)‖ ≤ (2 : ℝ) ^ m ∧
      ‖(∏ i, (1 + u i)) - 1‖ ≤
        (2 : ℝ) ^ m * ∑ i, ‖u i‖ := by
    intro m
    induction m with
    | zero =>
        intro _u _hu
        simp
    | succ m ih =>
        intro u hu
        have h := ih (fun i : Fin m => u i.succ) (fun i => hu i.succ)
        have hu0 : ‖u 0‖ ≤ 1 := hu 0
        have hT : 0 ≤ ∑ i : Fin m, ‖u i.succ‖ :=
          Finset.sum_nonneg fun i _ => norm_nonneg _
        have hfac : ‖(1 : ℂ) + u 0‖ ≤ 2 := by
          calc
            ‖(1 : ℂ) + u 0‖ ≤ 1 + ‖u 0‖ := by
              simpa using norm_add_le (1 : ℂ) (u 0)
            _ ≤ 2 := by linarith
        rcases h with ⟨hP, hD⟩
        simp only [Fin.prod_univ_succ, Fin.sum_univ_succ]
        constructor
        · calc
            ‖(1 + u 0) * ∏ i : Fin m, (1 + u i.succ)‖ =
                ‖1 + u 0‖ * ‖∏ i : Fin m, (1 + u i.succ)‖ :=
              norm_mul _ _
            _ ≤ 2 * (2 : ℝ) ^ m :=
              mul_le_mul hfac hP (norm_nonneg _) (by norm_num)
            _ = (2 : ℝ) ^ (m + 1) := by
              rw [pow_succ]
              ring
        · calc
            ‖(1 + u 0) * (∏ i : Fin m, (1 + u i.succ)) - 1‖ =
                ‖((∏ i : Fin m, (1 + u i.succ)) - 1) +
                  u 0 * ∏ i : Fin m, (1 + u i.succ)‖ := by
              congr 1
              ring
            _ ≤ ‖(∏ i : Fin m, (1 + u i.succ)) - 1‖ +
                ‖u 0 * ∏ i : Fin m, (1 + u i.succ)‖ :=
              norm_add_le _ _
            _ = ‖(∏ i : Fin m, (1 + u i.succ)) - 1‖ +
                ‖u 0‖ * ‖∏ i : Fin m, (1 + u i.succ)‖ := by
              rw [norm_mul]
            _ ≤ (2 : ℝ) ^ m * (∑ i : Fin m, ‖u i.succ‖) +
                ‖u 0‖ * (2 : ℝ) ^ m :=
              add_le_add hD
                (mul_le_mul_of_nonneg_left hP (norm_nonneg _))
            _ ≤ (2 : ℝ) ^ (m + 1) *
                (‖u 0‖ + ∑ i : Fin m, ‖u i.succ‖) := by
              have hB : 0 ≤ ‖u 0‖ + ∑ i : Fin m, ‖u i.succ‖ :=
                add_nonneg (norm_nonneg _) hT
              have hpow : 0 ≤ (2 : ℝ) ^ m := by positivity
              rw [pow_succ]
              nlinarith [mul_nonneg hpow hB]
  let q : ℕ → ℂ := fun n =>
    if 2 ≤ n then ∏ i : Fin (g n), (1 - a n i)⁻¹ else 1
  have hq_bound : ∀ n : ℕ, ‖q n - 1‖ ≤
      (2 : ℝ) ^ (C + 1) *
        (if 2 ≤ n then ∑ i : Fin (g n), ‖a n i‖ else 0) := by
    intro n
    by_cases hn : 2 ≤ n
    · simp only [q, if_pos hn]
      have hp' := (hprod_bound (g n) (b n)
        (fun i => (hfactor n hn i).2.1)).2
      have hprod_eq : (∏ i : Fin (g n), (1 - a n i)⁻¹) =
          ∏ i : Fin (g n), (1 + b n i) := by
        apply Finset.prod_congr rfl
        intro i _
        exact (hfactor n hn i).2.2
      rw [hprod_eq]
      have hbsum : (∑ i : Fin (g n), ‖b n i‖) ≤
          2 * ∑ i : Fin (g n), ‖a n i‖ := by
        calc
          (∑ i : Fin (g n), ‖b n i‖) ≤
              ∑ i : Fin (g n), 2 * ‖a n i‖ :=
            Finset.sum_le_sum fun i _ => (hfactor n hn i).1
          _ = 2 * ∑ i : Fin (g n), ‖a n i‖ := by
            rw [Finset.mul_sum]
      have hpowC : (2 : ℝ) ^ g n ≤ (2 : ℝ) ^ C :=
        pow_le_pow_right₀ (by norm_num) (hC n)
      calc
        ‖(∏ i : Fin (g n), (1 + b n i)) - 1‖ ≤
            (2 : ℝ) ^ g n * ∑ i : Fin (g n), ‖b n i‖ := hp'
        _ ≤ (2 : ℝ) ^ C * (2 * ∑ i : Fin (g n), ‖a n i‖) :=
          mul_le_mul hpowC hbsum
            (Finset.sum_nonneg fun i _ => norm_nonneg _) (by positivity)
        _ = (2 : ℝ) ^ (C + 1) * ∑ i : Fin (g n), ‖a n i‖ := by
          rw [pow_succ]
          ring
    · simp [q, hn]
  have habs : Summable (fun n : ℕ => ‖q n - 1‖) :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) hq_bound
      (hfa.mul_left ((2 : ℝ) ^ (C + 1)))
  constructor
  · simpa only [a] using hfa
  · have hsum : Summable (fun n : ℕ => q n - 1) :=
      Summable.of_norm habs
    have hm : Multipliable (fun n : ℕ => (1 : ℂ) + (q n - 1)) :=
      Complex.multipliable_one_add_of_summable hsum
    have heq : (fun n : ℕ => (1 : ℂ) + (q n - 1)) = q := by
      funext n
      ring
    rw [heq] at hm
    simpa only [q, a] using hm
