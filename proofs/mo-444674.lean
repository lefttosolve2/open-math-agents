import OMAStatements.S_mo_444674
import Mathlib

open Matrix in
theorem mo444674_exp (t : ℂ) (z : Fin 2 → ℂ) :
    NormedSpace.exp (t • OMA.S_mo_444674.systemMatrix) *ᵥ z =
      ![(Complex.exp (2 * t) * (z 0 + z 1) + Complex.exp (-t) * (2 * z 0 - z 1)) / 3,
        (2 * Complex.exp (2 * t) * (z 0 + z 1) - Complex.exp (-t) * (2 * z 0 - z 1)) / 3] := by
  let U : (Matrix (Fin 2) (Fin 2) ℂ)ˣ :=
    ⟨!![1, 1; 2, -1], !![1/3, 1/3; 2/3, -1/3], by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num,
     by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num⟩
  have hA : t • OMA.S_mo_444674.systemMatrix =
      (U : Matrix (Fin 2) (Fin 2) ℂ) * diagonal ![2 * t, -t] * ((U⁻¹ : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [U, OMA.S_mo_444674.systemMatrix, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul_diagonal] <;> ring
  have hv : NormedSpace.exp ![2 * t, -t] = ![Complex.exp (2 * t), Complex.exp (-t)] := by
    rw [Pi.exp_def]; ext i; fin_cases i <;> simp [Complex.exp_eq_exp_ℂ]
  rw [hA, Matrix.exp_units_conj, Matrix.exp_diagonal, hv, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec]
  ext i; fin_cases i <;>
    simp [U, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.diagonal_apply] <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_444674.main := by
  intro z₀ hz
  have hc : ∀ z : Fin 2 → ℂ, OMA.S_mo_444674.cubic z = (2 * z 0 - z 1) ^ 2 * (z 0 + z 1) := fun z => rfl
  ext w
  simp only [Set.mem_range, Set.mem_ofPred_eq, mo444674_exp]
  constructor
  · rintro ⟨t, rfl⟩
    rw [hc, hc]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have e : Complex.exp (-t) ^ 2 * Complex.exp (2 * t) = 1 := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_add]; ring_nf; simp
    linear_combination (2 * z₀ 0 - z₀ 1) ^ 2 * (z₀ 0 + z₀ 1) * e
  · intro hw
    rw [hc, hc z₀] at hw
    rw [hc] at hz
    set u₀ := 2 * z₀ 0 - z₀ 1
    set v₀ := z₀ 0 + z₀ 1
    set u := 2 * w 0 - w 1
    set v := w 0 + w 1
    have hu₀ : u₀ ≠ 0 := fun h => hz (by rw [h]; ring)
    have hu : u ≠ 0 := fun h => hz (by rw [← hw, h]; ring)
    refine ⟨-Complex.log (u / u₀), ?_⟩
    have e1 : Complex.exp (-(-Complex.log (u / u₀))) = u / u₀ := by
      rw [neg_neg, Complex.exp_log (div_ne_zero hu hu₀)]
    have e2 : Complex.exp (2 * -Complex.log (u / u₀)) = (u₀ / u) ^ 2 := by
      rw [show 2 * -Complex.log (u / u₀) = -(2:ℕ) * Complex.log (u / u₀) by push_cast; ring,
        neg_mul, Complex.exp_neg, Complex.exp_nat_mul, Complex.exp_log (div_ne_zero hu hu₀)]
      field_simp
    rw [e1, e2]
    have hv : (u₀ / u) ^ 2 * v₀ = v := by
      field_simp; linear_combination -hw
    have k2 : u / u₀ * u₀ = u := div_mul_cancel₀ u hu₀
    ext i; fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]
      rw [hv, k2]; simp only [u, v]; ring
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [mul_assoc, hv, k2]; simp only [u, v]; ring
