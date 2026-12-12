import OMAStatements.S_oeis_a034917

-- The order-two swap matrix attains the minimum and has a zero entry.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7e2233e221f062002bbe4773af570aa12a401177/proofs/oeis-a034917.lean (via LTS Wiki)
open OMA.S_oeis_a034917 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a034917.main) := by
  intro h
  have adm : Adm 2 !![0,1;1,0] := by constructor <;> intro i j <;> fin_cases i <;> fin_cases j <;> decide
  refine h.1 2 (by decide) _ adm ?_ 0 0 (by decide)
  rw [a, neg_neg]
  symm
  apply IsLeast.csInf_eq
  refine ⟨⟨_,adm,rfl⟩, ?_⟩
  rintro _ ⟨M,hm,rfl⟩
  simp only [Matrix.det_fin_two, show M 0 0 = M 1 1 from hm.1 0 0]
  have := hm.2 0 1
  have := hm.2 1 0
  simp
  have := mul_self_nonneg (M 1 1)
  grind
