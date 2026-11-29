import Mathlib

/-!
# Fierz identity for Pauli matrices
The question recalls the Fierz formula for contracting two Pauli matrices over the vector
index: for spinor indices i, j, k, l in {1, 2},
  sum_a sigma^a_ij sigma^a_kl = delta_ij delta_kl - 2 eps_ik eps_jl = 2 delta_il delta_jk - delta_ij delta_kl,
where eps is the 2 x 2 antisymmetric symbol with eps_12 = 1, and then asks for an analogous
formula for the epsilon-contraction of three Pauli matrices. This statement formalizes only the
recalled two-matrix formula (both equalities) with the standard Pauli matrices over the complex
numbers; the three-matrix question is not formalized.

Source: https://mathoverflow.net/questions/275035

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_275035

/-- The three Pauli matrices. -/
def sigma : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![0, 1; 1, 0], !![0, -Complex.I; Complex.I, 0], !![1, 0; 0, -1]]

/-- The Kronecker delta on `Fin 2`. -/
def delta (i j : Fin 2) : ℂ := if i = j then 1 else 0

/-- The antisymmetric symbol with `eps 0 1 = 1`. -/
def eps : Fin 2 → Fin 2 → ℂ := ![![0, 1], ![-1, 0]]

theorem main : ∀ i j k l : Fin 2,
    (∑ a : Fin 3, sigma a i j * sigma a k l = delta i j * delta k l - 2 * eps i k * eps j l) ∧
    (delta i j * delta k l - 2 * eps i k * eps j l = 2 * delta i l * delta j k - delta i j * delta k l) := by
  sorry

end OMA.S_mo_275035
