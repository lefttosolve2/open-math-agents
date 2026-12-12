import Mathlib

/-!
# Finite creation and annihilation words and the sign of time evolution
Source: https://mathoverflow.net/questions/401060
Credit: @treybeathard-jpg

Question 1 is interpreted algebraically, as discussed in the comments
by Mikael de la Salle. Use the symmetric Fock space on one complex
mode, i.e. ℓ²(ℕ), in the normalized occupation basis. Equality with an
operator on this space would imply equality on the finite-particle
core. Already uniform boundedness of the matrix entries forces a
finite polynomial to be scalar there. In particular even the bounded
vacuum projection cannot be such a polynomial. This concerns exact
finite expressions, without taking any operator closure.

For the edited Question 2 let U be Schrödinger evolution exp(−itH)
on the finite-particle core, fixing the vacuum as in the free case.
The Heisenberg transform in (3) is U⁻¹ A U, acting between successive
sectors. The product law below holds even for arbitrary maps on the
core, for either statistics. The same normalization multiplies both
sides in (2). The last clause uses one mode of energy one and a single
creation at t = π/2 to disprove the literal substitution in (4).
-/

namespace OMA.S_mo_401060

/-- First index is the input occupation number, second is the output. -/
abbrev Coeff := ℕ → ℕ → ℂ

def unitMatrix : Coeff := fun n j => if j = n then 1 else 0

noncomputable def raiseOp (T : Coeff) (n : ℕ) : ℕ → ℂ
  | 0 => 0
  | j + 1 => (Real.sqrt (j + 1 : ℝ) : ℂ) * T n j

noncomputable def lowerOp (T : Coeff) : Coeff :=
  fun n j => (Real.sqrt (j + 1 : ℝ) : ℂ) * T n (j + 1)

/-- Linear combinations of finite words on the finite-particle core. -/
inductive Generated : Coeff → Prop where
  | one : Generated unitMatrix
  | raise {T : Coeff} : Generated T → Generated (raiseOp T)
  | lower {T : Coeff} : Generated T → Generated (lowerOp T)
  | add {T S : Coeff} : Generated T → Generated S → Generated (T + S)
  | scale (c : ℂ) {T : Coeff} : Generated T → Generated (c • T)

abbrev Fock := ↥(lp (fun _ : ℕ => ℂ) 2)

noncomputable def entries (B : Fock →L[ℂ] Fock) : Coeff :=
  fun n j => B (lp.single 2 n 1) j

noncomputable def vacuumProjection : Fock →L[ℂ] Fock :=
  (lp.singleContinuousLinearMap ℂ (fun _ : ℕ => ℂ) 2 0).comp
    (lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 0)

def heisenberg {E : Type*} (U : E ≃ E) (A : E → E) : E → E :=
  fun v => U.symm (A (U v))

/-- Free evolution on occupation coefficients for a mode of energy one. -/
noncomputable def evolve (t : ℝ) (v : ℕ → ℂ) (n : ℕ) : ℂ :=
  Complex.exp (-(t : ℂ) * Complex.I * n) * v n

def vacuum : ℕ → ℂ := unitMatrix 0

noncomputable def create (v : ℕ → ℂ) : ℕ → ℂ := raiseOp (fun _ => v) 0

theorem main :
    (∀ T : Coeff, Generated T → (∃ M : ℝ, ∀ n j : ℕ, ‖T n j‖ ≤ M) →
      ∃ c : ℂ, T = c • unitMatrix) ∧
    ¬ Generated (entries vacuumProjection) ∧
    (∀ {E ι : Type*} (U : E ≃ E) (Ω : E) (A : ι → E → E) (w : List ι),
      U Ω = Ω →
      w.foldr (fun i => heisenberg U (A i)) Ω = U.symm (w.foldr A Ω) ∧
      w.foldr (fun i => heisenberg U.symm (A i)) Ω = U (w.foldr A Ω)) ∧
    evolve (-(Real.pi / 2)) (create (evolve (Real.pi / 2) vacuum)) ≠
      evolve (Real.pi / 2) (create vacuum) := by
  sorry

end OMA.S_mo_401060
