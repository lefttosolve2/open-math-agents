import OMAStatements.S_mo_472713
import Mathlib

open Polynomial

theorem OMA.mo472713_cube {K : Type} [Field K] (a b : K) :
    (X ^ 2 + C a * X + C b) ^ 3 = C 1 * X ^ 6 + C (3 * a) * X ^ 5 + C (3 * a ^ 2 + 3 * b) * X ^ 4
      + C (a ^ 3 + 6 * a * b) * X ^ 3 + C (3 * a ^ 2 * b + 3 * b ^ 2) * X ^ 2
      + C (3 * a * b ^ 2) * X ^ 1 + C (b ^ 3) * X ^ 0 := by
  simp only [map_add, map_mul, map_pow, map_one, map_ofNat, pow_zero, pow_one, mul_one]
  ring

theorem OMA.mo472713_rep {K : Type} [Field K] (g : K[X]) (hg : g.Monic) (hd : g.natDegree = 2) :
    g = X ^ 2 + C (g.coeff 1) * X + C (g.coeff 0) := by
  have h2 : g.coeff 2 = 1 := by
    have := hg.leadingCoeff
    rw [Polynomial.leadingCoeff, hd] at this
    exact this
  ext n
  simp only [coeff_add, coeff_X_pow, coeff_C_mul_X, coeff_C]
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ 3 ≤ n by omega) with h | h | h | h
  · subst h; simp
  · subst h; simp
  · subst h; simp [h2]
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    simp

theorem OMA.mo472713_cond {K : Type} [Field K] (p : K[X]) (hp : p.Monic) (hdeg : p.natDegree = 6)
    (a b : K) :
    (p - (X ^ 2 + C a * X + C b) ^ 3).natDegree ≤ 3 ↔
      p.coeff 5 = 3 * a ∧ p.coeff 4 = 3 * a ^ 2 + 3 * b := by
  have h6 : p.coeff 6 = 1 := by
    have := hp.leadingCoeff
    rw [Polynomial.leadingCoeff, hdeg] at this
    exact this
  rw [natDegree_le_iff_coeff_eq_zero, OMA.mo472713_cube]
  constructor
  · intro h
    have h5 := h 5 (by norm_num)
    have h4 := h 4 (by norm_num)
    simp only [coeff_sub, coeff_add, coeff_C_mul_X_pow] at h5 h4
    norm_num at h5 h4
    constructor
    · linear_combination h5
    · linear_combination h4
  · rintro ⟨h5, h4⟩ N hN
    simp only [coeff_sub, coeff_add, coeff_C_mul_X_pow]
    rcases (show N = 4 ∨ N = 5 ∨ N = 6 ∨ 7 ≤ N by omega) with h | h | h | h
    · subst h; norm_num; linear_combination h4
    · subst h; norm_num; linear_combination h5
    · subst h; norm_num; rw [h6]; ring
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      ring

theorem OMA.solution : type_of% @OMA.S_mo_472713.main := by
  intro K _ _ p hp hdeg
  have h3 : (3 : K) ≠ 0 := by exact_mod_cast (show (3 : ℕ) ≠ 0 by norm_num)
  set a := p.coeff 5 / 3 with ha
  set b := (p.coeff 4 - 3 * a ^ 2) / 3 with hb
  have hform : (X ^ 2 + C a * X + C b : K[X]) = C 1 * X ^ 2 + C a * X + C b := by simp
  refine ⟨X ^ 2 + C a * X + C b, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [add_assoc]
    apply Polynomial.monic_X_pow_add
    refine lt_of_le_of_lt degree_linear_le ?_
    exact WithBot.coe_lt_coe.mpr (by norm_num)
  · rw [hform]
    exact natDegree_quadratic one_ne_zero
  · rw [OMA.mo472713_cond p hp hdeg]
    constructor
    · rw [ha]; field_simp
    · rw [hb]; field_simp; ring
  · rintro g ⟨hm, hd, hc⟩
    rw [OMA.mo472713_rep g hm hd] at hc ⊢
    obtain ⟨h5, h4⟩ := (OMA.mo472713_cond p hp hdeg _ _).mp hc
    have e1 : g.coeff 1 = a := by
      rw [ha, h5]; field_simp
    have e0 : g.coeff 0 = b := by
      rw [hb, h4, ← e1]; field_simp; ring
    rw [e1, e0]
