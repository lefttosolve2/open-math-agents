import FormalConjectures.Arxiv.«2602.05192».FirstProof4

/-! The quadratic convolution inequality from its explicit real roots. -/
-- Shortening: @mnewlin; original proof credit retained below.

-- Problem: First Proof, Theorem 4 — four 2
-- Upstream: formal-conjectures FormalConjectures/Arxiv/2602.05192/FirstProof4.lean:167 (declaration Arxiv.«2602.05192».four_2)
-- Credit: @Genbox (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Polynomial ENNReal Arxiv.«2602.05192»

theorem q1 (a b : ℝ) : 1 / Φ ((X - C a) * (X - C b)) = ENNReal.ofReal ((a - b) ^ 2 / 2) := by
  have z1 : ((X - C a) * (X - C b)).roots = {a, b} := by
    rw [roots_mul (by exact mul_ne_zero (X_sub_C_ne_zero a) (X_sub_C_ne_zero b)),
      roots_X_sub_C, roots_X_sub_C]; rfl
  unfold Φ
  rw [z1]
  by_cases hab : a = b
  · subst hab
    simp
  · have z6 : ({a, b} : Multiset ℝ).Nodup := by simp [hab]
    rw [if_pos z6]
    have ht : ({a, b} : Multiset ℝ).toFinset = {a, b} := by ext; simp
    simp only [ht]
    have z0 {x y : ℝ} (h : x ≠ y) : ({x, y} : Finset ℝ).erase x = {y} :=
      Finset.erase_insert (by simpa using h)
    rw [Finset.sum_pair hab, z0 hab, Finset.pair_comm a b, z0 (Ne.symm hab)]
    simp only [Finset.sum_singleton]
    have hd : (a - b) ≠ 0 := sub_ne_zero.mpr hab
    have z11 : 0 < (a - b) ^ 2 := by positivity
    have z5 : (1 / (a - b)) ^ 2 + (1 / (b - a)) ^ 2 = 2 / (a - b) ^ 2 := by
      have : b - a = -(a - b) := by ring
      rw [this]; field_simp; ring
    rw [z5]
    have h2 : (0 : ℝ) < 2 / (a - b) ^ 2 := by positivity
    rw [one_div, ← ENNReal.ofReal.eq_def, ← ENNReal.ofReal_inv_of_pos h2]
    congr 1
    field_simp

theorem q2 (a b : ℝ) : (X - C a) * (X - C b) = X ^ 2 - C (a + b) * X + C (a * b) := by
  simp only [C_add, C_mul]; ring

theorem q3 (s p t q : ℝ) :
    finiteAdditiveConvolution 2 (X ^ 2 - C s * X + C p : ℝ[X]) (X ^ 2 - C t * X + C q) =
      X ^ 2 - C (s + t) * X + C (p + q + s * t / 2) := by
  simp only [finiteAdditiveConvolution, Finset.sum_range_succ, Finset.sum_range_zero,
    Finset.Nat.antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_cons,
    Finset.sum_map, Finset.sum_singleton]
  simp [coeff_X, coeff_C, Nat.factorial, smul_eq_C_mul]
  rw [show s * t / 2 = 2⁻¹ * s * t by ring, C_mul, C_mul]
  ring

theorem q4 (p q : ℝ[X]) : FourProp p q 2 := by
  intro z7 z2 z9 z3 z8 z10
  have hp := prod_multiset_X_sub_C_of_monic_of_roots_card_eq z8 (by rw [z2, natDegree_eq_of_degree_eq_some z7])
  have hq := prod_multiset_X_sub_C_of_monic_of_roots_card_eq z10 (by rw [z3, natDegree_eq_of_degree_eq_some z9])
  obtain ⟨a, b, hab⟩ := Multiset.card_eq_two.mp (by exact_mod_cast z2)
  obtain ⟨c, d, hcd⟩ := Multiset.card_eq_two.mp (by exact_mod_cast z3)
  rw [hab] at hp
  rw [hcd] at hq
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.prod_cons, Multiset.prod_singleton] at hp hq
  rw [← hp, ← hq, q1, q1, q2, q2, q3]
  set S := a + b + (c + d)
  set D := (a - b) ^ 2 + (c - d) ^ 2
  have hD : 0 ≤ D := by positivity
  have z4 : (X ^ 2 - C S * X + C (a * b + c * d + (a + b) * (c + d) / 2) : ℝ[X]) =
      (X - C ((S + √D) / 2)) * (X - C ((S - √D) / 2)) := by
    rw [q2]
    have e1 : (S + √D) / 2 + (S - √D) / 2 = S := by ring
    have e2 : (S + √D) / 2 * ((S - √D) / 2) = a * b + c * d + (a + b) * (c + d) / 2 := by
      nlinarith [Real.sq_sqrt hD]
    rw [e1, e2]
  rw [z4, q1, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply le_of_eq
  congr 1
  nlinarith [Real.sq_sqrt hD]


theorem OMA.solution : type_of% @Arxiv.«2602.05192».four_2 := q4
