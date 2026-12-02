import OMAStatements.S_mo_376639
import Mathlib

open OMA.S_mo_376639 Polynomial

theorem OMA.det376639 : ∀ t : Fin 7, (Matrix.scalar (Fin 6) ((t : ℕ) : ℤ) - cartanE6).det
    = (((t : ℕ) : ℤ) - 1) * (((t : ℕ) : ℤ) - 3)
      * (((t : ℕ) : ℤ) ^ 4 - 8 * ((t : ℕ) : ℤ) ^ 3 + 20 * ((t : ℕ) : ℤ) ^ 2
        - 16 * ((t : ℕ) : ℤ) + 1) := by
  decide +kernel

theorem OMA.int376639 : cartanE6.charpoly
    = (X - 1) * (X - 3) * (X ^ 4 - 8 * X ^ 3 + 20 * X ^ 2 - 16 * X + 1) := by
  have hinj : Function.Injective (fun t : Fin 7 => ((t : ℕ) : ℤ)) :=
    fun a b h => Fin.ext (by
      have h' : ((a : ℕ) : ℤ) = ((b : ℕ) : ℤ) := h
      exact_mod_cast h')
  have hcard : ((Finset.univ : Finset (Fin 7)).image (fun t : Fin 7 => ((t : ℕ) : ℤ))).card = 7 := by
    rw [Finset.card_image_of_injective _ hinj]
    simp
  apply Polynomial.eq_of_degrees_lt_of_eval_finset_eq
    ((Finset.univ : Finset (Fin 7)).image (fun t : Fin 7 => ((t : ℕ) : ℤ)))
  · rw [Matrix.charpoly_degree_eq_dim, hcard, Fintype.card_fin]
    exact_mod_cast (by norm_num : (6 : ℕ) < 7)
  · have hdeg : ((X - 1) * (X - 3) * (X ^ 4 - 8 * X ^ 3 + 20 * X ^ 2 - 16 * X + 1) : ℤ[X]).degree
        ≤ 6 := by
      compute_degree
    refine lt_of_le_of_lt hdeg ?_
    rw [hcard]
    exact_mod_cast (by norm_num : (6 : ℕ) < 7)
  · intro x hx
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hx
    rw [Matrix.eval_charpoly, OMA.det376639 t]
    simp

theorem OMA.solution : type_of% @OMA.S_mo_376639.main := by
  refine ⟨OMA.int376639, ?_⟩
  rw [Matrix.charpoly_map, OMA.int376639]
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hs2 : Real.sqrt 3 ≤ 2 := by nlinarith
  have hp : Real.sqrt (2 + Real.sqrt 3) ^ 2 = 2 + Real.sqrt 3 := Real.sq_sqrt (by positivity)
  have hm : Real.sqrt (2 - Real.sqrt 3) ^ 2 = 2 - Real.sqrt 3 := Real.sq_sqrt (by linarith)
  apply Polynomial.funext
  intro t
  simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_one, Polynomial.map_ofNat, eval_mul, eval_sub, eval_add,
    eval_pow, eval_X, eval_one, eval_ofNat, eval_C]
  linear_combination (t - 1) * (t - 3) * (hs + ((t - 2) ^ 2 - 2 - Real.sqrt 3) * hm
    + ((t - 2) ^ 2 - Real.sqrt (2 - Real.sqrt 3) ^ 2) * hp)
