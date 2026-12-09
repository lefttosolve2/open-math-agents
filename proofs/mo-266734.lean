import OMAStatements.S_mo_266734

open OMA.S_mo_266734 MvPolynomial

namespace Mo266734

/-- `P̃` scales with the absolute value of a scalar factor. -/
lemma tilde_smul {m : ℕ} (c : ℂ) (P : MvPolynomial (Fin m) ℂ) (ξ : Fin m → ℝ) :
    tilde (c • P) ξ = ‖c‖ * tilde P ξ := by
  unfold tilde
  have h : ∀ α : Fin m → ℕ, ‖eval (fun i => (ξ i : ℂ)) (dAlpha α (c • P))‖ ^ 2 =
      ‖c‖ ^ 2 * ‖eval (fun i => (ξ i : ℂ)) (dAlpha α P)‖ ^ 2 := by
    intro α
    rw [map_smul, smul_eval, norm_mul, mul_pow]
  simp_rw [h]
  rw [tsum_mul_left, Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)]

lemma pow_apply_succ {M : Type*} [AddCommGroup M] [Module ℂ M] (f : Module.End ℂ M) (k : ℕ)
    (x : M) : (f ^ (k + 1)) x = (f ^ k) (f x) := by
  rw [pow_succ, Module.End.mul_apply]

lemma pow_apply_zero' {M : Type*} [AddCommGroup M] [Module ℂ M] (f : Module.End ℂ M) (x : M) :
    (f ^ 0) x = x := by
  rw [pow_zero, Module.End.one_apply]

lemma pow_zero_vec {M : Type*} [AddCommGroup M] [Module ℂ M] (f : Module.End ℂ M) (k : ℕ) :
    (f ^ k) 0 = 0 :=
  map_zero _

lemma dAlpha_two (α : Fin 2 → ℕ) (p : MvPolynomial (Fin 2) ℂ) :
    dAlpha α p = ((pderiv (0 : Fin 2)).toLinearMap ^ (α 0))
      (((pderiv (1 : Fin 2)).toLinearMap ^ (α 1)) p) := by
  have hl : List.finRange 2 = [0, 1] := by decide
  simp only [dAlpha, hl, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    Module.End.mul_apply]

section Lin

variable (a b : ℂ)

/-- The linear symbol `a ξ₀ + b ξ₁`. -/
noncomputable def lin : MvPolynomial (Fin 2) ℂ := a • X 0 + b • X 1

lemma d0_lin : (pderiv (0 : Fin 2)).toLinearMap (lin a b) = a • (1 : MvPolynomial (Fin 2) ℂ) := by
  rw [lin, map_add, map_smul, map_smul, Derivation.coeFn_coe, pderiv_X_self,
    pderiv_X_of_ne (show (1 : Fin 2) ≠ 0 by decide), smul_zero, add_zero]

lemma d1_lin : (pderiv (1 : Fin 2)).toLinearMap (lin a b) = b • (1 : MvPolynomial (Fin 2) ℂ) := by
  rw [lin, map_add, map_smul, map_smul, Derivation.coeFn_coe, pderiv_X_self,
    pderiv_X_of_ne (show (0 : Fin 2) ≠ 1 by decide), smul_zero, zero_add]

lemma d_const (i : Fin 2) (c : ℂ) :
    (pderiv i).toLinearMap (c • (1 : MvPolynomial (Fin 2) ℂ)) = 0 := by
  rw [map_smul, Derivation.coeFn_coe, pderiv_one, smul_zero]

/-- All derivatives of the linear symbol. -/
lemma dAlpha_lin_zero (α : Fin 2 → ℕ) (h00 : ¬ (α 0 = 0 ∧ α 1 = 0))
    (h10 : ¬ (α 0 = 1 ∧ α 1 = 0)) (h01 : ¬ (α 0 = 0 ∧ α 1 = 1)) :
    dAlpha α (lin a b) = 0 := by
  rw [dAlpha_two]
  rcases Nat.lt_or_ge (α 1) 2 with h1 | h1
  · rcases Nat.lt_or_ge (α 1) 1 with h1' | h1'
    · -- α 1 = 0
      have e1 : α 1 = 0 := by omega
      rw [e1, pow_apply_zero']
      have h0 : 2 ≤ α 0 := by
        rcases Nat.lt_or_ge (α 0) 2 with h | h
        · exfalso
          rcases Nat.lt_or_ge (α 0) 1 with h' | h'
          · exact h00 ⟨by omega, e1⟩
          · exact h10 ⟨by omega, e1⟩
        · exact h
      obtain ⟨j, hj⟩ : ∃ j, α 0 = j + 1 + 1 := ⟨α 0 - 2, by omega⟩
      rw [hj, pow_apply_succ, pow_apply_succ, d0_lin, d_const, pow_zero_vec]
    · -- α 1 = 1
      have e1 : α 1 = 0 + 1 := by omega
      rw [e1, pow_apply_succ, pow_apply_zero', d1_lin]
      have h0 : 1 ≤ α 0 := by
        rcases Nat.lt_or_ge (α 0) 1 with h | h
        · exact absurd ⟨by omega, by omega⟩ h01
        · exact h
      obtain ⟨j, hj⟩ : ∃ j, α 0 = j + 1 := ⟨α 0 - 1, by omega⟩
      rw [hj, pow_apply_succ, d_const, pow_zero_vec]
  · obtain ⟨j, hj⟩ : ∃ j, α 1 = j + 1 + 1 := ⟨α 1 - 2, by omega⟩
    rw [hj, pow_apply_succ, pow_apply_succ, d1_lin, d_const, pow_zero_vec, pow_zero_vec]

lemma vec_ne {u v w z : ℕ} (h : u ≠ w) : (![u, v] : Fin 2 → ℕ) ≠ ![w, z] := by
  intro e
  have := congrFun e 0
  simp only [Matrix.cons_val_zero] at this
  exact h this

lemma vec_ne' {u v w z : ℕ} (h : v ≠ z) : (![u, v] : Fin 2 → ℕ) ≠ ![w, z] := by
  intro e
  have := congrFun e 1
  simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at this
  exact h this

lemma tilde_lin (ξ : Fin 2 → ℝ) :
    tilde (lin a b) ξ =
      Real.sqrt (‖a * (ξ 0 : ℂ) + b * (ξ 1 : ℂ)‖ ^ 2 + (‖a‖ ^ 2 + ‖b‖ ^ 2)) := by
  unfold tilde
  congr 1
  rw [tsum_eq_sum (s := {![0, 0], ![1, 0], ![0, 1]})]
  · rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
    · simp only [dAlpha_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        pow_apply_zero']
      have e1 : ((pderiv (0 : Fin 2)).toLinearMap ^ 1) (lin a b) = a • 1 := by
        rw [pow_one, d0_lin]
      have e2 : ((pderiv (1 : Fin 2)).toLinearMap ^ 1) (lin a b) = b • 1 := by
        rw [pow_one, d1_lin]
      rw [e1, e2]
      simp only [lin, map_add, smul_eval, eval_X, map_one, mul_one]
    · simp only [Finset.mem_singleton]
      exact vec_ne (by decide)
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨vec_ne (by decide), vec_ne' (by decide)⟩
  · intro α hα
    have hval : α = ![α 0, α 1] := by
      funext i
      fin_cases i <;> rfl
    rw [dAlpha_lin_zero a b α ?_ ?_ ?_, map_zero, norm_zero]
    · norm_num
    · rintro ⟨h0, h1⟩
      apply hα
      rw [hval, h0, h1]
      simp
    · rintro ⟨h0, h1⟩
      apply hα
      rw [hval, h0, h1]
      simp
    · rintro ⟨h0, h1⟩
      apply hα
      rw [hval, h0, h1]
      simp

end Lin

end Mo266734

open Mo266734

theorem OMA.solution : type_of% @OMA.S_mo_266734.main := by
  intro H
  have hP : EqualStrength (X 0 : MvPolynomial (Fin 1) ℂ) (X 0) :=
    ⟨1, fun ξ => ⟨by rw [one_mul], by rw [one_mul]⟩⟩
  have hQ : EqualStrength (X 0 : MvPolynomial (Fin 1) ℂ) ((2 : ℂ) • X 0) := by
    refine ⟨2, fun ξ => ?_⟩
    rw [tilde_smul]
    have h0 : 0 ≤ tilde (X 0 : MvPolynomial (Fin 1) ℂ) ξ := Real.sqrt_nonneg _
    have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [h2]
    constructor <;> nlinarith
  obtain ⟨C, hC⟩ := H 1 1 (X 0) (X 0) (X 0) ((2 : ℂ) • X 0) hP hQ
  have eR : tensorSum (X 0 : MvPolynomial (Fin 1) ℂ) (X 0 : MvPolynomial (Fin 1) ℂ) =
      (lin 1 1 : MvPolynomial (Fin 2) ℂ) := by
    simp only [tensorSum, lin, rename_X, one_smul]
    rfl
  have eR' : tensorSum (X 0 : MvPolynomial (Fin 1) ℂ) ((2 : ℂ) • X 0 : MvPolynomial (Fin 1) ℂ) =
      (lin 1 2 : MvPolynomial (Fin 2) ℂ) := by
    simp only [tensorSum, lin, rename_X, one_smul, map_smul]
    rfl
  set t : ℝ := 2 * |C| + 1 with ht
  have hineq := (hC ![-t, t]).2
  rw [eR, eR', tilde_lin, tilde_lin] at hineq
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul,
    Complex.ofReal_neg] at hineq
  have hz1 : -(t : ℂ) + (t : ℂ) = 0 := by ring
  have hz2 : -(t : ℂ) + 2 * (t : ℂ) = (t : ℂ) := by ring
  rw [hz1, hz2] at hineq
  have hn1 : ‖(1 : ℂ)‖ = 1 := by norm_num
  have hn2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  have htn : ‖(t : ℂ)‖ = t := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rw [hn1, hn2, htn, norm_zero] at hineq
  have hlow : t ≤ Real.sqrt (t ^ 2 + (1 ^ 2 + 2 ^ 2)) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith
  have hup : Real.sqrt ((0 : ℝ) ^ 2 + (1 ^ 2 + 1 ^ 2)) ≤ 2 := by
    rw [Real.sqrt_le_iff]
    constructor <;> norm_num
  have hs0 : 0 ≤ Real.sqrt ((0 : ℝ) ^ 2 + (1 ^ 2 + 1 ^ 2)) := Real.sqrt_nonneg _
  have hCabs : C * Real.sqrt ((0 : ℝ) ^ 2 + (1 ^ 2 + 1 ^ 2)) ≤ |C| * 2 := by
    calc C * Real.sqrt ((0 : ℝ) ^ 2 + (1 ^ 2 + 1 ^ 2))
        ≤ |C| * Real.sqrt ((0 : ℝ) ^ 2 + (1 ^ 2 + 1 ^ 2)) :=
          mul_le_mul_of_nonneg_right (le_abs_self C) hs0
      _ ≤ |C| * 2 := mul_le_mul_of_nonneg_left hup (abs_nonneg C)
  linarith
