import OMAStatements.S_mo_386352
import Mathlib

theorem Y386352s (m : ℕ) : ∑ s : Finset (Fin m), 2 ^ s.card = 3 ^ m := by
  have := Fin.sum_pow_mul_eq_add_pow (n := m) (R := ℕ) 2 1
  simpa using this

theorem Y386352o (m k : ℕ) : OMA.S_mo_386352.operations m k = 2 ^ k * 3 ^ m + 2 ^ m * 3 ^ k := by
  unfold OMA.S_mo_386352.operations
  rw [Finset.sum_add_distrib]
  simp only [Finset.card_powerset, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    Fintype.card_finset, Fintype.card_fin]
  rw [← Finset.mul_sum, Y386352s, Y386352s]

theorem Y386352i (m k : ℕ) (f : OMA.S_mo_386352.Mask m × OMA.S_mo_386352.Mask k → ZMod 2)
    (y : OMA.S_mo_386352.Mask m × OMA.S_mo_386352.Mask k) :
    OMA.S_mo_386352.emit (OMA.S_mo_386352.row f y.1) y.2 = OMA.S_mo_386352.zeta f y := by
  unfold OMA.S_mo_386352.emit OMA.S_mo_386352.row OMA.S_mo_386352.zeta
  rw [Finset.sum_product_right]

theorem OMA.solution : type_of% @OMA.S_mo_386352.main := by
  intro n
  have hc : ∀ k, OMA.S_mo_386352.cells k = 2 ^ k := by
    intro k; unfold OMA.S_mo_386352.cells; simp
  obtain ⟨j, hj | hj⟩ := Nat.even_or_odd' n
  · refine ⟨j, j, by omega, fun f y => Y386352i j j f y, ?_, ?_⟩
    · rw [Y386352o, hj]
      push_cast
      have h1 : ((2:ℝ) ^ j * 3 ^ j) = 6 ^ j := by rw [← mul_pow]; norm_num
      have h2 : (6:ℝ) ^ j ≤ (25/4) ^ j := pow_le_pow_left₀ (by norm_num) (by norm_num) j
      have h3 : ((5:ℝ)/2) ^ (2 * j) = (25/4) ^ j := by rw [pow_mul]; norm_num
      rw [h3]
      have h4 : (0:ℝ) ≤ (25/4) ^ j := by positivity
      linarith
    · rw [hc, hj]
      push_cast
      have h3 : ((3:ℝ)/2) ^ (2 * j) = (9/4) ^ j := by rw [pow_mul]; norm_num
      rw [h3]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) j
  · refine ⟨j + 1, j, by omega, fun f y => Y386352i (j+1) j f y, ?_, ?_⟩
    · rw [Y386352o, hj]
      push_cast
      have h1 : ((2:ℝ) ^ j * 3 ^ (j + 1) + 2 ^ (j + 1) * 3 ^ j) = 5 * 6 ^ j := by
        rw [pow_succ, pow_succ, show (6:ℝ) = 2 * 3 by norm_num, mul_pow]; ring
      have h2 : (6:ℝ) ^ j ≤ (25/4) ^ j := pow_le_pow_left₀ (by norm_num) (by norm_num) j
      have h3 : ((5:ℝ)/2) ^ (2 * j + 1) = (25/4) ^ j * (5/2) := by rw [pow_succ, pow_mul]; norm_num
      rw [h1, h3]
      have h4 : (0:ℝ) ≤ (25/4) ^ j := by positivity
      linarith
    · rw [hc, hj]
      push_cast
      have h3 : ((3:ℝ)/2) ^ (2 * j + 1) = (9/4) ^ j * (3/2) := by rw [pow_succ, pow_mul]; norm_num
      rw [h3]
      have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (2:ℝ) ≤ 9/4) j
      nlinarith [pow_pos (by norm_num : (0:ℝ) < 2) j]
