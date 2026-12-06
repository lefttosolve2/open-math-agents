import OMAStatements.S_mo_202621
import Mathlib

open MvPolynomial OMA.S_mo_202621

namespace OMA.P_mo_202621

lemma y_prime : Prime y := X_prime

lemma y_not_dvd_x : ¬ y ∣ x := by
  rintro ⟨c, hc⟩
  have := congrArg (eval ![1, 0]) hc
  simp at this

lemma y_dvd_of_dvd_mul_x_pow {p : R} {k : ℕ} (h : y ∣ p * x ^ k) : y ∣ p := by
  rcases y_prime.dvd_or_dvd h with h | h
  · exact h
  · exact absurd (y_prime.dvd_of_dvd_pow h) y_not_dvd_x

end OMA.P_mo_202621

open OMA.P_mo_202621 in
theorem OMA.solution : type_of% @OMA.S_mo_202621.main := by
  have hx0 : (x : R) ≠ 0 := X_ne_zero 0
  have hy0 : (y : R) ≠ 0 := X_ne_zero 1
  have part2 : ∀ p q : R, p * x ^ 2 + q * y ^ 2 = 0 ↔ ∃ r : R, p = r * y ^ 2 ∧ q = -(r * x ^ 2) := by
    intro p q
    constructor
    · intro h
      have h1 : y ∣ p * x ^ 2 := ⟨-(q * y), by linear_combination h⟩
      obtain ⟨p1, rfl⟩ := y_dvd_of_dvd_mul_x_pow h1
      have h2 : y * (p1 * x ^ 2 + q * y) = 0 := by linear_combination h
      have h3 : p1 * x ^ 2 + q * y = 0 := (mul_eq_zero.mp h2).resolve_left hy0
      have h4 : y ∣ p1 * x ^ 2 := ⟨-q, by linear_combination h3⟩
      obtain ⟨r, rfl⟩ := y_dvd_of_dvd_mul_x_pow h4
      refine ⟨r, by ring, ?_⟩
      have h5 : y * (r * x ^ 2 + q) = 0 := by linear_combination h3
      have := (mul_eq_zero.mp h5).resolve_left hy0
      linear_combination this
    · rintro ⟨r, rfl, rfl⟩; ring
  refine ⟨fun p q => ⟨fun h => ?_, ?_⟩, part2, ⟨y, -x, hy0, ?_, ?_, by ring⟩, ?_⟩
  · have h2 : x * (p * x + q * y) = 0 := by linear_combination h
    have h3 : p * x + q * y = 0 := (mul_eq_zero.mp h2).resolve_left hx0
    have h4 : y ∣ p * x ^ 1 := ⟨-q, by linear_combination h3⟩
    obtain ⟨r, rfl⟩ := y_dvd_of_dvd_mul_x_pow h4
    refine ⟨r, by ring, ?_⟩
    have h5 : y * (r * x + q) = 0 := by linear_combination h3
    have := (mul_eq_zero.mp h5).resolve_left hy0
    linear_combination this
  · rintro ⟨r, rfl, rfl⟩; ring
  · simp [y, totalDegree_X]
  · rw [totalDegree_neg]; simp [x, totalDegree_X]
  · intro p q hp h
    obtain ⟨r, rfl, -⟩ := (part2 p q).mp h
    have hr : r ≠ 0 := by rintro rfl; simp at hp
    rw [totalDegree_mul_of_isDomain hr (pow_ne_zero 2 hy0), pow_two,
      totalDegree_mul_of_isDomain hy0 hy0]
    simp [y, totalDegree_X]
