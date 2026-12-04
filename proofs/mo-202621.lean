import OMAStatements.S_mo_202621
import Mathlib

open MvPolynomial OMA.S_mo_202621

lemma mo202621_y_ndvd_x : ¬ ((X 1 : R) ∣ (X 0 : R)) := by
  rw [X_dvd_X]
  decide

lemma mo202621_dvd_of_dvd_mul_x {s : R} (h : (X 1 : R) ∣ s * X 0) : (X 1 : R) ∣ s := by
  have hp : Prime (X 1 : R) := X_prime
  exact (hp.dvd_or_dvd h).resolve_right mo202621_y_ndvd_x

lemma mo202621_dvd_of_dvd_mul_x_sq {s : R} (h : (X 1 : R) ∣ s * X 0 ^ 2) :
    (X 1 : R) ∣ s := by
  have hp : Prime (X 1 : R) := X_prime
  exact (hp.dvd_or_dvd h).resolve_right
    (fun h' => mo202621_y_ndvd_x (hp.dvd_of_dvd_pow h'))

lemma mo202621_part1 (p q : R) :
    p * (X 0 : R) ^ 2 + q * ((X 0 : R) * (X 1 : R)) = 0 ↔
      ∃ r : R, p = r * (X 1 : R) ∧ q = -(r * (X 0 : R)) := by
  constructor
  · intro h
    have hx : (X 0 : R) ≠ 0 := X_ne_zero 0
    have hy : (X 1 : R) ≠ 0 := X_ne_zero 1
    have h1 : (X 0 : R) * (p * X 0 + q * X 1) = 0 := by
      linear_combination h
    have h2 : p * (X 0 : R) + q * X 1 = 0 := by
      rcases mul_eq_zero.mp h1 with h' | h'
      · exact absurd h' hx
      · exact h'
    have h3 : (X 1 : R) ∣ p * X 0 := ⟨-q, by linear_combination h2⟩
    obtain ⟨r, rfl⟩ := mo202621_dvd_of_dvd_mul_x h3
    refine ⟨r, mul_comm _ _, ?_⟩
    have h4 : (X 1 : R) * (r * X 0 + q) = 0 := by linear_combination h2
    rcases mul_eq_zero.mp h4 with h' | h'
    · exact absurd h' hy
    · linear_combination h'
  · rintro ⟨r, rfl, rfl⟩
    ring

lemma mo202621_part2 (p q : R) :
    p * (X 0 : R) ^ 2 + q * (X 1 : R) ^ 2 = 0 ↔
      ∃ r : R, p = r * (X 1 : R) ^ 2 ∧ q = -(r * (X 0 : R) ^ 2) := by
  constructor
  · intro h
    have hy : (X 1 : R) ≠ 0 := X_ne_zero 1
    have h3 : (X 1 : R) ∣ p * X 0 ^ 2 := ⟨-(q * X 1), by linear_combination h⟩
    obtain ⟨p1, rfl⟩ := mo202621_dvd_of_dvd_mul_x_sq h3
    have h4 : (X 1 : R) * (p1 * X 0 ^ 2 + q * X 1) = 0 := by linear_combination h
    have h5 : p1 * (X 0 : R) ^ 2 + q * X 1 = 0 := by
      rcases mul_eq_zero.mp h4 with h' | h'
      · exact absurd h' hy
      · exact h'
    have h6 : (X 1 : R) ∣ p1 * X 0 ^ 2 := ⟨-q, by linear_combination h5⟩
    obtain ⟨r, rfl⟩ := mo202621_dvd_of_dvd_mul_x_sq h6
    refine ⟨r, by ring, ?_⟩
    have h7 : (X 1 : R) * (r * X 0 ^ 2 + q) = 0 := by linear_combination h5
    rcases mul_eq_zero.mp h7 with h' | h'
    · exact absurd h' hy
    · linear_combination h'
  · rintro ⟨r, rfl, rfl⟩
    ring

theorem OMA.solution : type_of% @OMA.S_mo_202621.main := by
  refine ⟨mo202621_part1, mo202621_part2, ?_, ?_⟩
  · refine ⟨X 1, -X 0, X_ne_zero 1, totalDegree_X 1, ?_, ?_⟩
    · rw [totalDegree_neg, totalDegree_X]
    · ring
  · intro p q hp h
    obtain ⟨r, rfl, -⟩ := (mo202621_part2 p q).mp h
    have hr : r ≠ 0 := by
      rintro rfl
      exact hp (zero_mul _)
    have hy2 : (X 1 : R) ^ 2 ≠ 0 := pow_ne_zero 2 (X_ne_zero 1)
    have hdeg : (r * (X 1 : R) ^ 2).totalDegree = r.totalDegree + 2 := by
      rw [totalDegree_mul_of_isDomain hr hy2, totalDegree_X_pow]
    show 2 ≤ (r * (X 1 : R) ^ 2).totalDegree
    rw [hdeg]
    exact Nat.le_add_left 2 _
