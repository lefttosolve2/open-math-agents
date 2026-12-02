import OMAStatements.S_mo_280610
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_280610.main) := by
  intro H
  have hgcd : Finset.univ.gcd (OMA.S_mo_280610.exponent (![1, 0, 0] : Fin 3 → ℕ)) = 1 := by
    decide
  have hanti : Antitone (![1, 0, 0] : Fin 3 → ℕ) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all
  have hθ : ∀ j, (![0, 2 * Real.pi / 3, 4 * Real.pi / 3] : Fin 3 → ℝ) j ∈ Set.Icc 0 (2 * Real.pi) := by
    intro j
    have hp := Real.pi_pos
    fin_cases j <;> simp <;> (try constructor) <;> linarith
  have key := H 2 ![1, 0, 0] hanti rfl hgcd _ hθ
  set w : ℂ := Complex.exp (2 * Real.pi * Complex.I / (3 : ℕ)) with hw
  have hprim : IsPrimitiveRoot w 3 := Complex.isPrimitiveRoot_exp 3 (by norm_num)
  have hsum : 1 + w + w ^ 2 = 0 := by
    have := hprim.geom_sum_eq_zero (by norm_num)
    simpa [Finset.sum_range_succ, add_assoc] using this
  have hz1 : Complex.exp (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) = w := by
    rw [hw]; congr 1; push_cast; ring
  have hz2 : Complex.exp (((4 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) = w ^ 2 := by
    rw [hw, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hlhs : OMA.S_mo_280610.schur (![1, 0, 0] : Fin 3 → ℕ)
      (fun j => Complex.exp (((![0, 2 * Real.pi / 3, 4 * Real.pi / 3] : Fin 3 → ℝ) j : ℂ)
        * Complex.I)) = 0 := by
    have hc : OMA.S_mo_280610.columnHeight (![1, 0, 0] : Fin 3 → ℕ) 0 = 1 := by decide
    unfold OMA.S_mo_280610.schur
    change Matrix.det (Matrix.of fun i j : Fin 1 => OMA.S_mo_280610.elementary
      (fun j => Complex.exp (((![0, 2 * Real.pi / 3, 4 * Real.pi / 3] : Fin 3 → ℝ) j : ℂ)
        * Complex.I)) ((OMA.S_mo_280610.columnHeight (![1, 0, 0] : Fin 3 → ℕ) i.val : ℤ)
          - i.val + j.val)) = 0
    rw [Matrix.det_fin_one]
    simp only [Matrix.of_apply, Fin.val_zero, hc]
    unfold OMA.S_mo_280610.elementary
    simp only [Nat.cast_one, CharP.cast_eq_zero, sub_zero, add_zero, zero_le_one, if_true,
      Int.toNat_one, Finset.powersetCard_one, Finset.sum_map, Function.Embedding.coeFn_mk,
      Finset.prod_singleton, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    rw [hz1, hz2]
    simpa using hsum
  obtain ⟨i, hi, hk⟩ := key.mp hlhs
  have h0 := hk 0
  have hp := Real.pi_pos
  fin_cases i
  · simp [OMA.S_mo_280610.exponent] at h0
    linarith
  · simp at hi
  · simp at hi
