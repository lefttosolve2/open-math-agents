import OMAStatements.S_oeis_a195350
import Mathlib

/-!
# OEIS A195350: the conjectured identity fails at n = 4

The entry's line a(n) = A301483(n) - A303647(n-2) + A195339(n-4) is refuted at n = 4, from the
definitions of the four sequences:

* a(4) = 37 and A195339(0) = 1, by comparing coefficients in G * D = N for the two power series;
* A301483(4) = 42 and A303647(2) = 5, from 20/77 < 2^(1/3) - 1 < 25/96, which follows by cubing
  97/77 and 121/96.

So the identity would say 37 = 42 - 5 + 1.

Controls proved on the way, as listed in the entries: a(0..4) = 1, 1, 3, 10, 37;
A301483(1..4) = 1, 3, 11, 42; A303647(1..2) = 1, 5; A195339(0) = 1.
-/

namespace OMA.A195350Proof

open OMA.S_oeis_a195350 PowerSeries

/-! ## The cube root -/

/-- 2^(1/3) - 1, the divisor in the recursions of A301483 and A303647. -/
noncomputable def q : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 3) - 1

theorem cube : (q + 1) ^ 3 = 2 := by
  unfold q
  rw [sub_add_cancel, ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

theorem q_range : 20 / 77 < q ∧ q < 25 / 96 := by
  have h0 : 0 ≤ q + 1 := by
    unfold q
    rw [sub_add_cancel]
    positivity
  constructor
  · by_contra hn
    rw [not_lt] at hn
    have hp : (q + 1) ^ 3 ≤ (97 / 77 : ℝ) ^ 3 := pow_le_pow_left₀ h0 (by linarith) 3
    rw [cube] at hp
    norm_num at hp
  · by_contra hn
    rw [not_lt] at hn
    have hp : (121 / 96 : ℝ) ^ 3 ≤ (q + 1) ^ 3 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 3
    rw [cube] at hp
    norm_num at hp

theorem q_pos : 0 < q := by
  linarith [q_range.1]

theorem floor_div (x k : ℤ) (h1 : (k : ℝ) * q ≤ x) (h2 : (x : ℝ) < ((k : ℝ) + 1) * q) :
    ⌊(x : ℝ) / q⌋ = k := by
  rw [Int.floor_eq_iff]
  exact ⟨(le_div_iff₀ q_pos).2 h1, (div_lt_iff₀ q_pos).2 h2⟩

theorem ceil_div (x k : ℤ) (h1 : ((k : ℝ) - 2) * q < x) (h2 : (x : ℝ) ≤ ((k : ℝ) - 1) * q) :
    ⌈(x : ℝ) / q + 1⌉ = k := by
  rw [Int.ceil_eq_iff]
  have e1 := (lt_div_iff₀ q_pos).2 h1
  have e2 := (div_le_iff₀ q_pos).2 h2
  constructor <;> linarith

/-! ## A301483 and A303647 -/

theorem step483 (n : ℕ) : a301483 (n + 2) = ⌊(a301483 (n + 1) : ℝ) / q⌋ := rfl

theorem step647 (n : ℕ) : a303647 (n + 2) = ⌈(a303647 (n + 1) : ℝ) / q + 1⌉ := rfl

theorem v483_1 : a301483 1 = 1 := rfl

theorem v483_2 : a301483 2 = 3 := by
  have h := step483 0
  rw [show a301483 (0 + 1) = 1 from v483_1] at h
  rw [show a301483 2 = a301483 (0 + 2) from rfl, h]
  apply floor_div 1 3 <;> push_cast <;> linarith [q_range.1, q_range.2]

theorem v483_3 : a301483 3 = 11 := by
  have h := step483 1
  rw [show a301483 (1 + 1) = 3 from v483_2] at h
  rw [show a301483 3 = a301483 (1 + 2) from rfl, h]
  apply floor_div 3 11 <;> push_cast <;> linarith [q_range.1, q_range.2]

theorem v483_4 : a301483 4 = 42 := by
  have h := step483 2
  rw [show a301483 (2 + 1) = 11 from v483_3] at h
  rw [show a301483 4 = a301483 (2 + 2) from rfl, h]
  apply floor_div 11 42 <;> push_cast <;> linarith [q_range.1, q_range.2]

theorem v647_1 : a303647 1 = 1 := rfl

theorem v647_2 : a303647 2 = 5 := by
  have h := step647 0
  rw [show a303647 (0 + 1) = 1 from v647_1] at h
  rw [show a303647 2 = a303647 (0 + 2) from rfl, h]
  apply ceil_div 1 5 <;> push_cast <;> linarith [q_range.1, q_range.2]

/-! ## The two power series -/

theorem expand (G : ℚ⟦X⟧) : G * (1 - 4 * X + 2 * X ^ 3 + X ^ 4) =
    G - C (4 : ℚ) * (G * X ^ 1) + C (2 : ℚ) * (G * X ^ 3) + G * X ^ 4 := by
  simp only [map_ofNat]
  ring

/-- The first coefficients of a series G with G * (1 - 4x + 2x^3 + x^4) = 1 - 3x - x^2. -/
theorem coeffs_of_div (G : ℚ⟦X⟧) (h : G * (1 - 4 * X + 2 * X ^ 3 + X ^ 4) = 1 - 3 * X - X ^ 2) :
    coeff 0 G = 1 ∧ coeff 1 G = 1 ∧ coeff 2 G = 3 ∧ coeff 3 G = 10 ∧ coeff 4 G = 37 := by
  have e2 : (1 - 3 * X - X ^ 2 : ℚ⟦X⟧) = C (1 : ℚ) - C (3 : ℚ) * X ^ 1 - C (1 : ℚ) * X ^ 2 := by
    simp only [map_ofNat, map_one]
    ring
  rw [expand, e2] at h
  have key : ∀ k : ℕ, coeff k (G - C (4 : ℚ) * (G * X ^ 1) + C (2 : ℚ) * (G * X ^ 3) + G * X ^ 4) =
      coeff k (C (1 : ℚ) - C (3 : ℚ) * X ^ 1 - C (1 : ℚ) * X ^ 2) := fun k => by rw [h]
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℚ, ∀ k, coeff k G = c k := ⟨fun k => coeff k G, fun k => rfl⟩
  simp only [map_add, map_sub, coeff_mul_X_pow', coeff_C_mul, coeff_C, hc] at key ⊢
  have k0 := key 0
  have k1 := key 1
  have k2 := key 2
  have k3 := key 3
  have k4 := key 4
  norm_num at k0 k1 k2 k3 k4
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- The constant coefficient of a series G with G * (1 - 4x + 2x^3 + x^4) = 1. -/
theorem coeff_zero_of_inv (G : ℚ⟦X⟧) (h : G * (1 - 4 * X + 2 * X ^ 3 + X ^ 4) = 1) :
    coeff 0 G = 1 := by
  have e2 : (1 : ℚ⟦X⟧) = C (1 : ℚ) := (map_one _).symm
  rw [expand, e2] at h
  have key : coeff 0 (G - C (4 : ℚ) * (G * X ^ 1) + C (2 : ℚ) * (G * X ^ 3) + G * X ^ 4) =
      coeff 0 (C (1 : ℚ)) := by rw [h]
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℚ, ∀ k, coeff k G = c k := ⟨fun k => coeff k G, fun k => rfl⟩
  simp only [map_add, map_sub, coeff_mul_X_pow', coeff_C_mul, coeff_C, hc] at key ⊢
  norm_num at key
  linarith

theorem denom_ne : constantCoeff (1 - 4 * X + 2 * X ^ 3 + X ^ 4 : ℚ⟦X⟧) ≠ 0 := by
  simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, constantCoeff_X]
  norm_num

/-- Controls: a(0..4) = 1, 1, 3, 10, 37. -/
theorem a_vals : a 0 = 1 ∧ a 1 = 1 ∧ a 2 = 3 ∧ a 3 = 10 ∧ a 4 = 37 :=
  coeffs_of_div ((1 - 3 * X - X ^ 2) * (1 - 4 * X + 2 * X ^ 3 + X ^ 4 : ℚ⟦X⟧)⁻¹)
    (by rw [mul_assoc, PowerSeries.inv_mul_cancel _ denom_ne, mul_one])

/-- Control: A195339(0) = 1. -/
theorem b_zero : a195339 0 = 1 :=
  coeff_zero_of_inv ((1 - 4 * X + 2 * X ^ 3 + X ^ 4 : ℚ⟦X⟧)⁻¹)
    (PowerSeries.inv_mul_cancel _ denom_ne)

end OMA.A195350Proof

open OMA.S_oeis_a195350 OMA.A195350Proof in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a195350.main) := by
  intro h
  have h4 := h 4 (le_refl 4)
  rw [a_vals.2.2.2.2, v483_4, show (4 - 2 : ℕ) = 2 from rfl, v647_2,
    show (4 - 4 : ℕ) = 0 from rfl, b_zero] at h4
  norm_num at h4
