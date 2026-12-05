import OMAStatements.S_mo_403770
import Mathlib

/-!
By surjectivity pick g, h with ρ g = [[1,1],[0,1]] and ρ h = [[1,0],[1,1]]. Their commutator
lies in the kernel of q (A is commutative) and maps to [[3,-1],[1,0]]. A vector fixed by this
matrix modulo ℓ^n satisfies 3 v0 - v1 = v0 and v0 = v1, hence v = 0.
-/

theorem OMA.solution : type_of% @OMA.S_mo_403770.main := by
  intro ℓ _ G A _ _ ρ hs q n v hv
  have hU1 : (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) (PadicInt ℓ)) * !![1, -1; 0, 1] = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hU2 : (!![1, -1; 0, 1] : Matrix (Fin 2) (Fin 2) (PadicInt ℓ)) * !![1, 1; 0, 1] = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hL1 : (!![1, 0; 1, 1] : Matrix (Fin 2) (Fin 2) (PadicInt ℓ)) * !![1, 0; -1, 1] = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hL2 : (!![1, 0; -1, 1] : Matrix (Fin 2) (Fin 2) (PadicInt ℓ)) * !![1, 0; 1, 1] = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  obtain ⟨g, hg⟩ := hs ⟨_, _, hU1, hU2⟩
  obtain ⟨h, hh⟩ := hs ⟨_, _, hL1, hL2⟩
  have hker : g * h * g⁻¹ * h⁻¹ ∈ q.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv, mul_comm (q g) (q h)]
    simp
  have hM : ((ρ (g * h * g⁻¹ * h⁻¹)).val) = !![3, -1; 1, 0] := by
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, hg, hh]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  have hv' := hv _ hker
  rw [hM] at hv'
  have e1 : 3 * v 0 - v 1 = v 0 := by
    have h3 : PadicInt.toZModPow n (3 : PadicInt ℓ) = 3 := map_ofNat _ 3
    have := congrFun hv' 0
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg, h3] using this
  have e2 : v 0 = v 1 := by
    have := congrFun hv' 1
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
  have h0 : v 0 = 0 := by linear_combination e1 - e2
  have h1 : v 1 = 0 := by rw [← e2, h0]
  funext i
  fin_cases i
  · exact h0
  · exact h1
