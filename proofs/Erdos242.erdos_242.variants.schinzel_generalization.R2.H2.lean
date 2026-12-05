import OMAReductions.R_Erdos242_erdos_242_variants_schinzel_generalization_R2
import Mathlib

/-!
Step H2 of reduction Erdos242.erdos_242.variants.schinzel_generalization.R2.
Whenever 0 < a < n and n has divisors u < v with a ∣ u + v, writing u + v = a * k
and n = u * qu = v * qv gives the 2-term decomposition a / n = 1 / (qv * k) + 1 / (qu * k),
and splitting the second term via 1 / y = 1 / (y + 1) + 1 / (y * (y + 1)) yields
three strictly increasing positive denominators.
-/

theorem OMA.solution :
    OMA.R_Erdos242_erdos_242_variants_schinzel_generalization_R2.H2 := by
  intro a n ha hna ⟨u, v, hu, hv, huv, hsum⟩
  have hn0 : 0 < n := by omega
  rcases hu with ⟨qu, hqu⟩
  rcases hv with ⟨qv, hqv⟩
  rcases hsum with ⟨k, hk⟩
  have hu0 : 0 < u := by
    rcases Nat.eq_zero_or_pos u with rfl | hp
    · simp at hqu; omega
    · exact hp
  have hk0 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hp
    · simp at hk; omega
    · exact hp
  have hqv0 : 0 < qv := by
    rcases Nat.eq_zero_or_pos qv with rfl | hp
    · simp at hqv; omega
    · exact hp
  have hqu0 : 0 < qu := by
    rcases Nat.eq_zero_or_pos qu with rfl | hp
    · simp at hqu; omega
    · exact hp
  have hqlt : qv < qu := by
    by_cases h : qv < qu
    · exact h
    · have hle : qu ≤ qv := by omega
      have h1 : u * qu < v * qu := Nat.mul_lt_mul_of_pos_right huv hqu0
      have h2 : v * qu ≤ v * qv := Nat.mul_le_mul_left v hle
      omega
  let x := qv * k
  let y := qu * k
  have hx1 : 1 ≤ x := Nat.mul_pos hqv0 hk0
  have hxy : x < y := Nat.mul_lt_mul_of_pos_right hqlt hk0
  have hy2 : 2 ≤ y := by omega
  refine ⟨x, y + 1, y * (y + 1), hx1, by omega, ?_, ?_⟩
  · have : 1 * (y + 1) < y * (y + 1) := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    omega
  · have hnq : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hxq : (x : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hyq : (y : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hy1q : (y : ℚ) + 1 ≠ 0 := by positivity
    have h2term : (a : ℚ) * x * y = n * (x + y) := by
      have hnat : a * x * y = n * (x + y) := by
        dsimp only [x, y]
        have h1 : a * (qv * k) * (qu * k) = (a * k) * (qv * qu * k) := by ring
        have h2 : n * (qv * k + qu * k) = (u * qu) * (qv * k) + (v * qv) * (qu * k) := by
          rw [mul_add, ← hqu, ← hqv]
        have h3 : (u * qu) * (qv * k) + (v * qv) * (qu * k) = (u + v) * (qv * qu * k) := by ring
        rw [h1, ← hk, ← h3, ← h2]
      exact_mod_cast hnat
    have hsplit : (1 : ℚ) / y = 1 / (y + 1) + 1 / (y * (y + 1)) := by
      field_simp
      ring
    have hbase : (a : ℚ) / n = 1 / x + 1 / y := by
      field_simp
      linear_combination h2term
    push_cast
    rw [add_assoc, ← hsplit, hbase]
