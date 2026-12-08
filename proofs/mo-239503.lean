import OMAStatements.S_mo_239503
import Mathlib

open OMA.S_mo_239503 Finset

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_239503.main) := by
  rintro ⟨C, n₀, h⟩
  obtain ⟨m, hm, hl⟩ : ∃ m : ℕ, max n₀ 9 ≤ m ∧ 16 * (|C| + 1) * Real.log m ^ 2 ≤ m := by
    obtain ⟨m, h1, h2⟩ := (((tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      ((Real.isLittleO_pow_log_id_atTop (n := 2)).def
        (by positivity : (0 : ℝ) < (16 * (|C| + 1))⁻¹))).and
      (Filter.eventually_ge_atTop (max n₀ 9))).exists
    refine ⟨m, h2, ?_⟩
    simp only [norm_pow, Real.norm_eq_abs, sq_abs, id, Nat.abs_cast] at h1
    have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 16 * (|C| + 1))
    rwa [mul_inv_cancel_left₀ (by positivity)] at this
  have hm9 : 9 ≤ m := (le_max_right _ _).trans hm
  have hmm : m + 1 ≤ m ^ 2 := by nlinarith
  have key := h (m ^ 2) ((le_max_left _ _).trans hm |>.trans (by nlinarith)) (by nlinarith)
    (by rw [sq]; exact Nat.not_prime_mul (by omega) (by omega))
    ![1, m, 1, m] ![m ^ 2, m + 1, m ^ 2, m + 1] (by intro i; fin_cases i <;> simp <;> omega)
  have hbox : (box ![1, m, 1, m] ![m ^ 2, m + 1, m ^ 2, m + 1]).card = 4 * m ^ 4 := by
    have : m + 1 + 1 - m = 2 := by omega
    simp [OMA.S_mo_239503.box, this]; ring
  have dm : ∀ {i i' r r' : ℕ}, r < m → r' < m → m * i + r = m * i' + r' → i = i' ∧ r = r' := by
    intro i i' r r' hr hr' e
    have h1 := congrArg (· % m) e
    have h2 := congrArg (· / m) e
    simp [Nat.mul_add_div (by omega : 0 < m), Nat.mod_eq_of_lt hr,
      Nat.mod_eq_of_lt hr', Nat.div_eq_of_lt hr, Nat.div_eq_of_lt hr'] at h1 h2
    exact ⟨h2, h1⟩
  have hsol : m ^ 3 ≤ (sol (m ^ 2) ![1, m, 1, m] ![m ^ 2, m + 1, m ^ 2, m + 1]).card := by
    calc m ^ 3 = (range m ×ˢ range m ×ˢ range m).card := by simp [card_product]; ring
      _ ≤ _ := card_le_card_of_injOn
        (fun p : ℕ × ℕ × ℕ => ((m * p.2.1 + p.1 + 1, m), (m * p.2.2 + p.1 + 1, m))) ?_ ?_
    · intro p hp
      simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio] at hp
      obtain ⟨hr, hi, hj⟩ := hp
      have b1 : m * p.2.1 + p.1 + 1 ≤ m ^ 2 := by nlinarith
      have b2 : m * p.2.2 + p.1 + 1 ≤ m ^ 2 := by nlinarith
      have hmod : (m * p.2.1 + p.1 + 1) * m ≡ (m * p.2.2 + p.1 + 1) * m [MOD m ^ 2] := by
        rw [sq]; exact Nat.ModEq.mul_right' m (by simp [Nat.ModEq, add_assoc])
      simp only [coe_filter, sol, OMA.S_mo_239503.box, mem_filter, mem_product, mem_Icc]
      exact ⟨by simp <;> omega, hmod⟩
    · intro p hp q hq hpq
      simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio] at hp hq
      simp only [Prod.mk.injEq] at hpq
      obtain ⟨⟨h1, -⟩, h2, -⟩ := hpq
      have a1 := dm hp.1 hq.1 (by omega : m * p.2.1 + p.1 = m * q.2.1 + q.1)
      have a2 := dm hp.1 hq.1 (by omega : m * p.2.2 + p.1 = m * q.2.2 + q.1)
      exact Prod.ext a1.2 (Prod.ext a1.1 a2.1)
  rw [hbox] at key
  have hS : (m : ℝ) ^ 3 ≤ ((sol (m ^ 2) ![1, m, 1, m] ![m ^ 2, m + 1, m ^ 2, m + 1]).card : ℝ) := by
    exact_mod_cast hsol
  generalize ((sol (m ^ 2) ![1, m, 1, m] ![m ^ 2, m + 1, m ^ 2, m + 1]).card : ℝ) = S at hS key
  have hm0 : (0 : ℝ) < m := by positivity
  have hsq : Real.sqrt (((4 * m ^ 4 : ℕ) : ℝ)) = 2 * (m : ℝ) ^ 2 := by
    rw [show (((4 * m ^ 4 : ℕ) : ℝ)) = (2 * (m : ℝ) ^ 2) ^ 2 by push_cast; ring]
    exact Real.sqrt_sq (by positivity)
  have hdiv : (((4 * m ^ 4 : ℕ) : ℝ)) / (((m ^ 2 : ℕ) : ℝ)) = 4 * (m : ℝ) ^ 2 := by
    push_cast; field_simp
  rw [hsq, hdiv, Nat.cast_pow, Real.log_pow] at key
  push_cast at key
  have k2 := (le_abs_self _).trans key
  have hm9' : (9 : ℝ) ≤ m := by exact_mod_cast hm9
  have t1 := mul_nonneg (sub_nonneg.2 (le_abs_self C)) (mul_nonneg (sq_nonneg (m : ℝ)) (sq_nonneg (Real.log m)))
  have t2 := mul_le_mul_of_nonneg_right hl (sq_nonneg (m : ℝ))
  nlinarith [mul_nonneg (sub_nonneg.2 hm9') (sq_nonneg (m : ℝ)), mul_nonneg (sq_nonneg (m : ℝ)) (sq_nonneg (Real.log m))]
