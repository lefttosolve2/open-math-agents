import OMAStatements.S_mse_3506375

open OMA.S_mse_3506375

def OMA.signedStep (z : ℤ) : ℤ :=
  if z % 2 = 0 then 3 * (z / 2) else -(3 * (z / 2) + 2)

lemma OMA.signedStep_grows (z : ℤ) (hz : 2 ≤ z.natAbs) :
    z.natAbs < (signedStep z).natAbs := by
  unfold signedStep
  split <;> omega

lemma OMA.signedStep_growth (n : ℕ) :
    n + 2 ≤ ((signedStep^[n]) 2).natAbs := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have h := signedStep_grows ((signedStep^[n]) 2) (by omega)
    omega

theorem OMA.solution : type_of% @OMA.S_mse_3506375.main := by
  refine ⟨2, ![3, -3], ![0, -2], signedStep, 2, by decide, ?_, ?_, ?_, ?_, ?_⟩
  · intro x k
    fin_cases k <;> simp [signedStep] <;> omega
  · intro k
    fin_cases k <;> decide
  · norm_num [Fin.prod_univ_two]
  · exact ⟨0, by norm_num⟩
  · intro B
    exact ⟨B, by have := signedStep_growth B; omega⟩
