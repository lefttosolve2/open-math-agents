import OMAStatements.S_mo_281008
import Mathlib

/-!
# MO 281008: no bound `exp (-c ε² μ)` holds uniformly for all `ε > 0`

Fix any `c > 0`. Take `n = 1`, `x = (1, 0, …, 0)` on `m` points and `ε = m - 1`. Then `μ = 1/m`,
`(1 + ε) μ = 1`, and among the `m` one-element samples exactly `{0}` reaches sum `1`, so the tail
equals `1/m`. The claimed bound is `exp (-y)` with `y = c (m - 1)² / m ≥ c m / 2` (for `m ≥ 4`), and
`exp y ≥ y² / 2 ≥ c² m² / 8 > m` once `m > 8 / c²`. So `1/m ≤ exp (-y)` fails for large `m`.

(For large `ε` the correct Chernoff-type exponent is of order `ε μ`, not `ε² μ`.)
-/

open OMA.S_mo_281008 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_281008.main) := by
  rintro ⟨c, hc, h⟩
  obtain ⟨M, hM⟩ := exists_nat_gt (8 / c ^ 2)
  set m : ℕ := M + 4 with hm
  set x : Fin m → ℝ := fun i => if i = 0 then 1 else 0 with hx
  have hmR : (4 : ℝ) ≤ m := by
    rw [hm]; push_cast; linarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)]
  have hm0 : (0 : ℝ) < m := by linarith
  have hsum : ∑ i, x i = 1 := by simp [hx]
  have hmean : sampleMean m 1 x = 1 / m := by
    simp only [sampleMean, hsum]; push_cast; ring
  have hone : (1 + ((m : ℝ) - 1)) * (1 / m) = 1 := by
    rw [add_sub_cancel, mul_one_div_cancel hm0.ne']
  have htail : sampleTail m 1 x ((m : ℝ) - 1) = 1 / m := by
    have hfilt : ((Finset.univ : Finset (Fin m)).powersetCard 1).filter
        (fun S => (1 + ((m : ℝ) - 1)) * sampleMean m 1 x ≤ S.sum x) = {{0}} := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        Finset.mem_singleton, hmean]
      constructor
      · rintro ⟨hS, hle⟩
        obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hS
        rw [hone, Finset.sum_singleton] at hle
        by_cases ha : a = 0
        · rw [ha]
        · exfalso
          have h0 : x a = 0 := if_neg ha
          linarith
      · rintro rfl
        refine ⟨Finset.card_singleton _, ?_⟩
        rw [Finset.sum_singleton, hone]
        simp
    simp only [sampleTail, hfilt, Finset.card_singleton, Nat.choose_one_right]
    push_cast; ring
  have key := h m 1 x one_pos (by omega)
    (fun i => by by_cases hi : i = 0 <;> simp [hx, hi]) ((m : ℝ) - 1) (by linarith)
  rw [htail, hmean] at key
  set y : ℝ := c * ((m : ℝ) - 1) ^ 2 * (1 / m) with hy
  have hkey : 1 / (m : ℝ) ≤ Real.exp (-y) := by
    rw [show -y = -c * ((m : ℝ) - 1) ^ 2 * (1 / m) by rw [hy]; ring]; exact key
  rw [Real.exp_neg, ← one_div, one_div_le_one_div hm0 (Real.exp_pos y)] at hkey
  have hy0 : 0 ≤ y := by rw [hy]; positivity
  have h1 : (m : ℝ) / 2 ≤ ((m : ℝ) - 1) ^ 2 * (1 / m) := by
    rw [mul_one_div, le_div_iff₀ hm0]; nlinarith
  have hylow : c * m / 2 ≤ y := by
    rw [hy, mul_assoc]
    calc c * m / 2 = c * ((m : ℝ) / 2) := by ring
      _ ≤ c * (((m : ℝ) - 1) ^ 2 * (1 / m)) := mul_le_mul_of_nonneg_left h1 hc.le
  have hcm : 8 < (m : ℝ) * c ^ 2 := by
    have h8 : 8 / c ^ 2 < m := by
      calc 8 / c ^ 2 < M := hM
        _ ≤ m := by rw [hm]; push_cast; linarith
    rwa [div_lt_iff₀ (by positivity)] at h8
  have hexp := Real.quadratic_le_exp_of_nonneg hy0
  have hsq : (c * m / 2) ^ 2 ≤ y ^ 2 := by
    have : 0 ≤ c * m / 2 := by positivity
    nlinarith
  nlinarith [mul_pos hm0 (sub_pos.mpr hcm)]
