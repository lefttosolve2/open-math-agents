import OMAStatements.S_arxiv_2609_13346
import Mathlib

/-!
Expand both traces by linearity. The only term that is not literally the same on both sides is
`tr (A ξ L†) = tr (L† A ξ)`, which is cyclicity of the trace.
-/

open Matrix in
theorem OMA.solution : type_of% @OMA.S_arxiv_2609_13346.main := by
  intro d _ L A γ ξ _ _
  have h1 : (A * (ξ * Lᴴ)).trace = (Lᴴ * A * ξ).trace := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  have e1 : (A * (L * ξ + ξ * Lᴴ - ((L + Lᴴ) * ξ).trace • γ
        - ((L + Lᴴ) * γ).trace • ξ)).trace
      = (A * L * ξ).trace + (Lᴴ * A * ξ).trace - ((L + Lᴴ) * ξ).trace * (A * γ).trace
        - ((L + Lᴴ) * γ).trace * (A * ξ).trace := by
    rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_add, Matrix.trace_sub, Matrix.trace_sub,
      Matrix.trace_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
      smul_eq_mul, smul_eq_mul, h1, Matrix.mul_assoc A L ξ]
  have e2 : ((A * L + Lᴴ * A - ((L + Lᴴ) * γ).trace • A
        - (A * γ).trace • (L + Lᴴ)) * ξ).trace
      = (A * L * ξ).trace + (Lᴴ * A * ξ).trace - ((L + Lᴴ) * γ).trace * (A * ξ).trace
        - (A * γ).trace * ((L + Lᴴ) * ξ).trace := by
    rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.add_mul, Matrix.trace_sub, Matrix.trace_sub,
      Matrix.trace_add, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_smul,
      smul_eq_mul, smul_eq_mul]
  show (A * (L * ξ + ξ * Lᴴ - ((L + Lᴴ) * ξ).trace • γ - ((L + Lᴴ) * γ).trace • ξ)).trace
    = ((A * L + Lᴴ * A - ((L + Lᴴ) * γ).trace • A - (A * γ).trace • (L + Lᴴ)) * ξ).trace
  rw [e1, e2]
  ring
