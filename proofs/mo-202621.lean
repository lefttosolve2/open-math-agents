import OMAStatements.S_mo_202621
import Mathlib

open MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_202621.main := by
  have hx : (X 0 : MvPolynomial (Fin 2) ℚ) ≠ 0 := X_ne_zero _
  have hp := X_prime (R := ℚ) (i := (0 : Fin 2))
  have hn : ¬ (X 0 : MvPolynomial (Fin 2) ℚ) ∣ X 1 := fun ⟨c, hc⟩ => by
    simpa using congrArg (eval fun i : Fin 2 => (i : ℚ)) hc
  have p2 : ∀ p q : MvPolynomial (Fin 2) ℚ, p * X 0 ^ 2 + q * X 1 ^ 2 = 0 ↔
      ∃ r, p = r * X 1 ^ 2 ∧ q = -(r * X 0 ^ 2) := fun p q => by
    refine ⟨fun h => ?_, ?_⟩
    · obtain ⟨s, rfl⟩ := hp.pow_dvd_of_dvd_mul_right 2 (fun h => hn (hp.dvd_of_dvd_pow h))
        (⟨-p, by linear_combination h⟩ : X 0 ^ 2 ∣ q * X 1 ^ 2)
      have := (mul_eq_zero.mp (by linear_combination h : X 0 ^ 2 * (p + s * X 1 ^ 2) = 0)).resolve_left
        (pow_ne_zero 2 hx)
      exact ⟨-s, by linear_combination this, by ring⟩
    · rintro ⟨r, rfl, rfl⟩; ring
  refine ⟨fun p q => ⟨fun h => ?_, ?_⟩, p2, ⟨X 1, -X 0, X_ne_zero _, ?_, ?_, by ring⟩, ?_⟩
  · have h1 := (mul_eq_zero.mp (by linear_combination h : X 0 * (p * X 0 + q * X 1) = 0)).resolve_left hx
    obtain ⟨s, rfl⟩ := (hp.dvd_or_dvd (⟨-p, by linear_combination h1⟩ : X 0 ∣ q * X 1)).resolve_right hn
    have := (mul_eq_zero.mp (by linear_combination h1 : X 0 * (p + s * X 1) = 0)).resolve_left hx
    exact ⟨-s, by linear_combination this, by ring⟩
  · rintro ⟨r, rfl, rfl⟩; ring
  · exact totalDegree_X _
  · rw [totalDegree_neg]; exact totalDegree_X _
  · intro p q hp h
    obtain ⟨r, rfl, -⟩ := (p2 p q).mp h
    have hr : r ≠ 0 := by rintro rfl; simp at hp
    rw [totalDegree_mul_of_isDomain hr (pow_ne_zero _ (X_ne_zero _)), totalDegree_X_pow]
    omega
