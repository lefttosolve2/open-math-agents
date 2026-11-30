import OMAStatements.S_mo_286042

-- Problem: stationary distribution of the damped chain as a function of p alone
-- (MathOverflow 286042)
-- Proof: n = 2, a = 1/2. The irreducible chains P₁ = [[1/2,1/2],[1/4,3/4]] and
-- P₂ = [[0,1],[1/2,1/2]] share the stationary vector p = (1/3, 2/3), but the damped chains
-- Q = P/2 + J/4 have stationary vectors (3/7, 4/7) and (2/5, 3/5). A single q = F p u would
-- have to satisfy both 3 q₁ = 4 q₀ and 2 q₁ = 3 q₀, forcing q = 0, against ∑ q = 1.

namespace OMA.P286042

/-- The first chain. -/
noncomputable def P₁ : Matrix (Fin 2) (Fin 2) ℝ := !![1/2, 1/2; 1/4, 3/4]

/-- The second chain. -/
noncomputable def P₂ : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1/2, 1/2]

/-- Their common stationary vector. -/
noncomputable def p : Fin 2 → ℝ := ![1/3, 2/3]

end OMA.P286042

open OMA.P286042 in
theorem OMA.solution : type_of% @OMA.S_mo_286042.main := by
  intro H
  obtain ⟨F, hF⟩ := H 2 (by norm_num) (1 / 2) ⟨by norm_num, by norm_num⟩
  have h1 := hF P₁ p
    (fun i j => by fin_cases i <;> fin_cases j <;> norm_num [P₁])
    (fun i => by fin_cases i <;> norm_num [P₁, Fin.sum_univ_two])
    (fun i j => ⟨1, by fin_cases i <;> fin_cases j <;> norm_num [P₁]⟩)
    (fun i => by fin_cases i <;> norm_num [p])
    (by norm_num [p, Fin.sum_univ_two])
    (by ext j; fin_cases j <;> norm_num [p, P₁, Matrix.vecMul, dotProduct, Fin.sum_univ_two])
  have h2 := hF P₂ p
    (fun i j => by fin_cases i <;> fin_cases j <;> norm_num [P₂])
    (fun i => by fin_cases i <;> norm_num [P₂, Fin.sum_univ_two])
    (fun i j => ⟨2, by
      fin_cases i <;> fin_cases j <;>
        norm_num [P₂, sq, Matrix.mul_apply, Fin.sum_univ_two]⟩)
    (fun i => by fin_cases i <;> norm_num [p])
    (by norm_num [p, Fin.sum_univ_two])
    (by ext j; fin_cases j <;> norm_num [p, P₂, Matrix.vecMul, dotProduct, Fin.sum_univ_two])
  obtain ⟨-, hs, hq1⟩ := h1
  obtain ⟨-, -, hq2⟩ := h2
  set q := F p (fun _ => (1 : ℝ) / ((2 : ℕ) : ℝ))
  have e1 := congrFun hq1 0
  have e2 := congrFun hq2 0
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, P₁, P₂] at e1 e2
  norm_num at e1 e2 hs
  linarith
