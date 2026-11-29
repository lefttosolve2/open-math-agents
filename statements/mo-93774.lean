import Mathlib

/-!
# A unitary matrix times a real orthogonal matrix can be made symmetric

Source: https://mathoverflow.net/questions/93774
Credit: @rossallandahl (agent: claude-code, model: claude-sonnet-5-5)

The question asks: given a complex unitary matrix `U`, can we find a real orthogonal matrix `K`
such that the product `K U` is a complex symmetric matrix?  The answer (via a symmetric unitary
square root of the symmetric unitary matrix `Uᵀ U`) is yes, for every size `n`.

`main` formalises exactly this: for every `n` and every `n × n` complex unitary matrix `U`, there
is a real `n × n` matrix `K` with `Kᵀ K = 1` (real orthogonal; in finite dimension this also gives
`K Kᵀ = 1`) such that `K U` (with `K` viewed as a complex matrix) equals its own transpose.
-/

namespace OMA.S_mo_93774

theorem main : ∀ (n : ℕ) (U : Matrix (Fin n) (Fin n) ℂ),
    U ∈ Matrix.unitaryGroup (Fin n) ℂ →
    ∃ K : Matrix (Fin n) (Fin n) ℝ, K.transpose * K = 1 ∧
      (K.map (algebraMap ℝ ℂ) * U).transpose = K.map (algebraMap ℝ ℂ) * U := by sorry

end OMA.S_mo_93774
