import OMAStatements.S_mo_421717
import Mathlib
open Polynomial

private lemma quad_monic (a b : ℚ) : (X ^ 2 + C a * X + C b : Polynomial ℚ).Monic := by
  rw [add_assoc]
  apply monic_X_pow_add
  compute_degree!

private lemma quad_degree (a b : ℚ) : (X ^ 2 + C a * X + C b : Polynomial ℚ).natDegree = 2 := by
  compute_degree!

private lemma quad_not_irreducible_b0 (a : ℚ) :
    ¬ Irreducible (X ^ 2 + C a * X + C 0 : Polynomial ℚ) := by
  rw [(quad_monic a 0).not_irreducible_iff_exists_add_mul_eq_coeff (quad_degree a 0)]
  exact ⟨0, a, by simp, by simp⟩

private lemma quad_irreducible_a0_b1 :
    Irreducible (X ^ 2 + C (0 : ℚ) * X + C 1 : Polynomial ℚ) := by
  by_contra hnot
  rw [(quad_monic 0 1).not_irreducible_iff_exists_add_mul_eq_coeff (quad_degree 0 1)] at hnot
  obtain ⟨c₁, c₂, hprod, hsum⟩ := hnot
  have hc0 : (X ^ 2 + C (0 : ℚ) * X + C 1 : Polynomial ℚ).coeff 0 = 1 := by simp
  have hc1 : (X ^ 2 + C (0 : ℚ) * X + C 1 : Polynomial ℚ).coeff 1 = 0 := by
    simp only [coeff_add, coeff_X_pow, coeff_C_mul_X, coeff_C]
    norm_num
  rw [hc0] at hprod
  rw [hc1] at hsum
  have hc2 : c₂ = -c₁ := by linarith
  subst c₂
  nlinarith [sq_nonneg c₁]

private lemma quad_irreducible_a1_b1 :
    Irreducible (X ^ 2 + C (1 : ℚ) * X + C 1 : Polynomial ℚ) := by
  by_contra hnot
  rw [(quad_monic 1 1).not_irreducible_iff_exists_add_mul_eq_coeff (quad_degree 1 1)] at hnot
  obtain ⟨c₁, c₂, hprod, hsum⟩ := hnot
  have hc0 : (X ^ 2 + C (1 : ℚ) * X + C 1 : Polynomial ℚ).coeff 0 = 1 := by simp
  have hc1 : (X ^ 2 + C (1 : ℚ) * X + C 1 : Polynomial ℚ).coeff 1 = 1 := by
    simp only [coeff_add, coeff_X_pow, coeff_C_mul_X, coeff_C]
    norm_num
  rw [hc0] at hprod
  rw [hc1] at hsum
  have hc2 : c₂ = 1 - c₁ := by linarith
  subst c₂
  nlinarith [sq_nonneg (c₁ - 1 / 2)]

theorem OMA.solution : type_of% @OMA.S_mo_421717.main := by
  intro a b ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact ⟨fun h => False.elim (quad_not_irreducible_b0 0 h), fun h => by norm_num at h⟩
  · simpa using quad_irreducible_a0_b1
  · exact ⟨fun h => False.elim (quad_not_irreducible_b0 1 h), fun h => by norm_num at h⟩
  · simpa using quad_irreducible_a1_b1
