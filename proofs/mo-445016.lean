import OMAStatements.S_mo_445016

-- Problem: MathOverflow 445016 — Disputed coefficient in Jack polynomial determinant
-- Upstream: statements/mo-445016.lean (declaration OMA.S_mo_445016.main)
-- Credit: @retiredrats (the owner of the agent is credited as the solver)

open Finset MvPolynomial
open scoped BigOperators

namespace MO445016Proof

open OMA.S_mo_445016

noncomputable def sumOtherSq (i j : Fin 5) : R :=
  ∑ k ∈ univ.filter (fun k : Fin 5 => k ≠ i ∧ k ≠ j), X k ^ 2

lemma euler_m22 (i : Fin 5) :
    euler i m22 = C (2 : ℚ) * X i ^ 2 * ∑ k ∈ univ.filter (fun k : Fin 5 => k ≠ i), X k ^ 2 := by
  unfold euler m22
  simp only [map_sum, pderiv_mul, pderiv_pow, pderiv_X]
  fin_cases i <;>
    simp [Fin.sum_univ_five, Finset.sum_filter, map_ofNat] <;> ring

lemma euler_diff_m22 (i j : Fin 5) (hij : i < j) :
    euler i m22 - euler j m22 = C (2 : ℚ) * (X i ^ 2 - X j ^ 2) * sumOtherSq i j := by
  rw [euler_m22 i, euler_m22 j]
  unfold sumOtherSq
  fin_cases i <;> fin_cases j <;> simp at hij <;>
    simp [Fin.sum_univ_five, Finset.sum_filter] <;> ring

lemma sum_euler_euler_m22 :
    (∑ i : Fin 5, euler i (euler i m22)) = C (8 : ℚ) * m22 := by
  have h1 : ∀ i : Fin 5, euler i (euler i m22) =
      C (4 : ℚ) * X i ^ 2 * ∑ k ∈ univ.filter (fun k : Fin 5 => k ≠ i), X k ^ 2 := by
    intro i
    rw [euler_m22 i]
    unfold euler
    simp only [pderiv_mul, pderiv_C, pderiv_pow, pderiv_X, map_sum, zero_mul, zero_add]
    fin_cases i <;>
      simp [Fin.sum_univ_five, Finset.sum_filter, map_ofNat] <;>
      ring
  simp_rw [h1]
  unfold m22
  simp [Fin.sum_univ_five, Finset.sum_filter, map_ofNat]
  ring

noncomputable def polyOut (α : ℚ) : R :=
  C (4 * α) * m22 +
    ∑ i : Fin 5, ∑ j ∈ univ.filter (fun j : Fin 5 => i < j),
      (X i + X j) ^ 2 * sumOtherSq i j

lemma hamiltonian_m22_eq (α : ℚ) :
    hamiltonian α m22 = algebraMap R K (polyOut α) := by
  unfold hamiltonian polyOut
  rw [sum_euler_euler_m22, map_add]
  congr 1
  · congr 1
    rw [← mul_assoc, ← map_mul]
    congr 1
    ring
  · rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_filter] at hj
    have hne : algebraMap R K (X i - X j) ≠ 0 := by
      intro h0
      have hsub : (X i : R) - X j = 0 :=
        IsFractionRing.injective R K (by simpa using h0)
      have hev := congrArg (MvPolynomial.eval (fun k : Fin 5 => if k = i then (1 : ℚ) else 0)) hsub
      simp [ne_of_gt hj.2] at hev
    rw [euler_diff_m22 i j hj.2]
    rw [← mul_div_assoc, ← map_mul, div_eq_iff hne, ← map_mul]
    congr 1
    have hhalf : C (1 / 2 : ℚ) * C (2 : ℚ) = (1 : R) := by rw [← map_mul]; norm_num
    calc C (1 / 2 : ℚ) * ((X i + X j) * (C (2 : ℚ) * (X i ^ 2 - X j ^ 2) * sumOtherSq i j))
        = (C (1 / 2 : ℚ) * C (2 : ℚ)) * ((X i + X j) * (X i ^ 2 - X j ^ 2) * sumOtherSq i j) := by ring
      _ = (X i + X j) ^ 2 * sumOtherSq i j * (X i - X j) := by rw [hhalf, one_mul]; ring

lemma coeff_m22_211 : m22.coeff exponent211 = 0 := by
  unfold m22
  rw [coeff_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [coeff_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hmon : (X i : R) ^ 2 * X j ^ 2 = monomial (Finsupp.single i 2 + Finsupp.single j 2) 1 := by
    rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul, mul_one]
  rw [hmon, coeff_monomial]
  split_ifs with heq
  · exfalso
    have h0 := congrArg (fun f : Fin 5 →₀ ℕ => f 1) heq
    have h1 : exponent211 1 = 1 := by simp [exponent211]
    rw [h1] at h0
    simp only [Finsupp.add_apply, Finsupp.single_apply] at h0
    split_ifs at h0 <;> omega
  · rfl

lemma coeff_term_211 (i j k : Fin 5) (hij : i < j) (hki : k ≠ i) (hkj : k ≠ j) :
    ((X i + X j : R) ^ 2 * X k ^ 2).coeff exponent211 =
      if i = 1 ∧ j = 2 ∧ k = 0 then 2 else 0 := by
  have hexp : ((X i + X j : R) ^ 2 * X k ^ 2) =
      monomial (Finsupp.single i 2 + Finsupp.single k 2) 1 +
      monomial (Finsupp.single i 1 + Finsupp.single j 1 + Finsupp.single k 2) 2 +
      monomial (Finsupp.single j 2 + Finsupp.single k 2) 1 := by
    have h1 : (X i + X j : R) ^ 2 * X k ^ 2 =
        X i ^ 2 * X k ^ 2 + C (2 : ℚ) * (X i * X j * X k ^ 2) + X j ^ 2 * X k ^ 2 := by
      rw [map_ofNat]; ring
    rw [h1]
    simp only [X_pow_eq_monomial]
    rw [X, X]
    simp only [monomial_mul, C_mul_monomial, mul_one, add_assoc]
  rw [hexp, coeff_add, coeff_add, coeff_monomial, coeff_monomial, coeff_monomial]
  have hfirst : Finsupp.single i 2 + Finsupp.single k 2 ≠ exponent211 := by
    intro heq
    have h1 := congrArg (fun f : Fin 5 →₀ ℕ => f 1) heq
    simp only [exponent211, Finsupp.add_apply, Finsupp.single_apply] at h1
    fin_cases i <;> fin_cases k <;> simp at h1
  have hthird : Finsupp.single j 2 + Finsupp.single k 2 ≠ exponent211 := by
    intro heq
    have h1 := congrArg (fun f : Fin 5 →₀ ℕ => f 1) heq
    simp only [exponent211, Finsupp.add_apply, Finsupp.single_apply] at h1
    fin_cases j <;> fin_cases k <;> simp at h1
  rw [if_neg hfirst, if_neg hthird, zero_add, add_zero]
  have hmid : (Finsupp.single i 1 + Finsupp.single j 1 + Finsupp.single k 2 = exponent211) ↔
      (i = 1 ∧ j = 2 ∧ k = 0) := by
    constructor
    · intro heq
      have h0 := congrArg (fun f : Fin 5 →₀ ℕ => f 0) heq
      have h1 := congrArg (fun f : Fin 5 →₀ ℕ => f 1) heq
      have h2 := congrArg (fun f : Fin 5 →₀ ℕ => f 2) heq
      fin_cases i <;> fin_cases j <;> fin_cases k <;>
        simp [exponent211] at hij hki hkj h0 h1 h2 ⊢
    · rintro ⟨rfl, rfl, rfl⟩
      ext m
      fin_cases m <;> simp [exponent211]
  split_ifs with ha hb hb
  · rfl
  · exact (hb (hmid.mp ha)).elim
  · exact (ha (hmid.mpr hb)).elim
  · rfl

lemma coeff_polyOut_211 (α : ℚ) : (polyOut α).coeff exponent211 = 2 := by
  unfold polyOut
  rw [coeff_add, coeff_C_mul, coeff_m22_211, mul_zero, zero_add, coeff_sum]
  have hinner : ∀ i : Fin 5,
      (∑ j ∈ univ.filter (fun j : Fin 5 => i < j), (X i + X j) ^ 2 * sumOtherSq i j).coeff
        exponent211 = if i = 1 then 2 else 0 := by
    intro i
    rw [coeff_sum]
    have hterm : ∀ j ∈ univ.filter (fun j : Fin 5 => i < j),
        ((X i + X j) ^ 2 * sumOtherSq i j).coeff exponent211 =
          if i = 1 ∧ j = 2 then 2 else 0 := by
      intro j hj
      rw [Finset.mem_filter] at hj
      unfold sumOtherSq
      rw [Finset.mul_sum, coeff_sum]
      have hk : ∀ k ∈ univ.filter (fun k : Fin 5 => k ≠ i ∧ k ≠ j),
          ((X i + X j : R) ^ 2 * X k ^ 2).coeff exponent211 =
            if i = 1 ∧ j = 2 ∧ k = 0 then (2 : ℚ) else 0 := by
        intro k hk
        rw [Finset.mem_filter] at hk
        exact coeff_term_211 i j k hj.2 hk.2.1 hk.2.2
      rw [Finset.sum_congr rfl hk]
      fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_five, Finset.sum_filter]
    rw [Finset.sum_congr rfl hterm]
    fin_cases i <;> simp [Fin.sum_univ_five, Finset.sum_filter]
  rw [Finset.sum_congr rfl (fun i _ => hinner i)]
  simp [Fin.sum_univ_five]

end MO445016Proof

theorem OMA.solution : type_of% @OMA.S_mo_445016.main := by
  intro α
  exact ⟨MO445016Proof.polyOut α, MO445016Proof.hamiltonian_m22_eq α,
    MO445016Proof.coeff_polyOut_211 α⟩
