import FormalConjectures.Arxiv.«2602.05192».FirstProof4

open Polynomial ENNReal Arxiv.«2602.05192» in
theorem OMA.solution : type_of% @Arxiv.«2602.05192».four_2 := by
  have invPhi (a b : ℝ) : 1 / Φ ((X - C a) * (X - C b)) = .ofReal ((a - b) ^ 2 / 2) := by
    have hr : ((X - C a) * (X - C b)).roots = {a, b} := by
      rw [roots_mul (mul_ne_zero (X_sub_C_ne_zero a) (X_sub_C_ne_zero b)), roots_X_sub_C, roots_X_sub_C]; rfl
    unfold Φ; rw [hr]
    by_cases hab : a = b
    · subst hab; simp
    · rw [if_pos (by simp [hab])]
      have ht : ({a, b} : Multiset ℝ).toFinset = {a, b} := by ext; simp
      simp only [ht]
      rw [
        Finset.sum_pair hab, Finset.erase_insert (by simpa using hab), Finset.pair_comm a b,
        Finset.erase_insert (by simpa using Ne.symm hab), Finset.sum_singleton, Finset.sum_singleton]
      have hd : a - b ≠ 0 := sub_ne_zero.2 hab
      rw [show (1 / (a - b)) ^ 2 + (1 / (b - a)) ^ 2 = 2 / (a - b) ^ 2 by rw [show b - a = -(a - b) by ring]; field_simp; ring,
        one_div, ← ENNReal.ofReal.eq_def, ← ofReal_inv_of_pos (by positivity)]
      congr 1; field_simp
  have qeq (a b : ℝ) : (X - C a) * (X - C b) = X ^ 2 - C (a + b) * X + C (a * b) := by
    simp only [C_add, C_mul]; ring
  intro p q hpd hpr hqd hqr hpm hqm
  have hp := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hpm
    (by rw [hpr, natDegree_eq_of_degree_eq_some hpd])
  have hq := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hqm
    (by rw [hqr, natDegree_eq_of_degree_eq_some hqd])
  obtain ⟨a, b, hab⟩ := Multiset.card_eq_two.1 (mod_cast hpr)
  obtain ⟨c, d, hcd⟩ := Multiset.card_eq_two.1 (mod_cast hqr)
  rw [hab] at hp; rw [hcd] at hq
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.prod_cons, Multiset.prod_singleton] at hp hq
  have conv (s u t v : ℝ) :
      finiteAdditiveConvolution 2 (X ^ 2 - C s * X + C u : ℝ[X]) (X ^ 2 - C t * X + C v) =
        X ^ 2 - C (s + t) * X + C (u + v + s * t / 2) := by
    simp [finiteAdditiveConvolution, Finset.sum_range_succ, Finset.Nat.antidiagonal_succ,
      coeff_X, coeff_C, Nat.factorial, smul_eq_C_mul]
    rw [show s * t / 2 = 2⁻¹ * s * t by ring, C_mul, C_mul]; ring
  rw [← hp, ← hq, invPhi, invPhi, qeq, qeq, conv]
  let S := a + b + (c + d); let D := (a - b) ^ 2 + (c - d) ^ 2
  have hsq : √D ^ 2 = D := Real.sq_sqrt (by positivity)
  have hfac : (X ^ 2 - C S * X + C (a * b + c * d + (a + b) * (c + d) / 2) : ℝ[X]) =
      (X - C ((S + √D) / 2)) * (X - C ((S - √D) / 2)) := by
    rw [qeq, show (S + √D) / 2 + (S - √D) / 2 = S by ring,
      show (S + √D) / 2 * ((S - √D) / 2) = a * b + c * d + (a + b) * (c + d) / 2 by
        dsimp [S, D] at hsq ⊢; nlinarith]
  rw [hfac, invPhi, ← ofReal_add (by positivity) (by positivity)]
  exact le_of_eq (congrArg ENNReal.ofReal (by rw [show (S + √D) / 2 - (S - √D) / 2 = √D by ring, hsq]; ring))
