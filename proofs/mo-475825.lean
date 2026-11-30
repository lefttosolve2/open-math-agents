import OMAStatements.S_mo_475825
import Mathlib

-- Problem: MathOverflow 475825 (Nontrivial triangular weak Hopf algebra)
-- Credit: @scott-cmd11

namespace OMA.P_mo_475825

open OMA.S_mo_475825

/-- Structure constants for `H = Fin 2 → ℚ` with standard basis `e₀, e₁`:
`eᵢ * eⱼ = δᵢⱼ eᵢ`, `1 = e₀ + e₁`, `Δ(eₐ) = eₐ ⊗ eₐ`, `ε(eₐ) = 1`, `S = id`, `R = e₀ ⊗ e₀ + e₁ ⊗ e₁`. -/
def m0 (i j k : Fin 2) : ℚ := if i = j ∧ j = k then 1 else 0
def D0 (a i j : Fin 2) : ℚ := if a = i ∧ i = j then 1 else 0
def u0 (_ : Fin 2) : ℚ := 1
def ε0 (_ : Fin 2) : ℚ := 1
def R0 (i j : Fin 2) : ℚ := if i = j then 1 else 0

private lemma weakBialgebraLaws_0 : weakBialgebraLaws m0 D0 u0 ε0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a i j k
    fin_cases a <;> fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [D0]
  · intro a i
    fin_cases a <;> fin_cases i <;>
      simp [D0, ε0, delta] <;> decide
  · intro a b i j
    fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_two, m0, D0, tensorMul]
  · intro i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [Fin.sum_univ_two, m0, D0, u0] <;> decide
  · intro a b c
    fin_cases a <;> fin_cases b <;> fin_cases c <;>
      simp [Fin.sum_univ_two, m0, D0, ε0] <;> decide

private lemma antipodeLaws_0 : antipodeLaws m0 D0 u0 ε0 (fun a i => if a = i then 1 else 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a i
    fin_cases a <;> fin_cases i <;>
      simp [Fin.sum_univ_two, m0, D0, u0, ε0, delta, convolution] <;> norm_cast <;> decide
  · intro a i
    fin_cases a <;> fin_cases i <;>
      simp [Fin.sum_univ_two, m0, D0, u0, ε0, delta, convolution] <;> norm_cast <;> decide
  · intro a i
    fin_cases a <;> fin_cases i <;>
      simp [Fin.sum_univ_two, m0, D0, delta, convolution]

private lemma triangularLaws_0 : triangularLaws m0 D0 u0 R0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_two, m0, D0, u0, R0, tensorMul] <;> norm_cast <;> decide
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_two, m0, D0, u0, R0, tensorMul] <;> norm_cast <;> decide
  · intro a i j
    fin_cases a <;> fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_two, m0, D0, R0, tensorMul]
  · intro i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [Fin.sum_univ_two, m0, D0, R0]
  · intro i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [Fin.sum_univ_two, m0, D0, R0]
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_two, m0, D0, u0, R0, tensorMul]

end OMA.P_mo_475825

theorem OMA.solution : type_of% @OMA.S_mo_475825.main := by
  open OMA.S_mo_475825 OMA.P_mo_475825 in
  refine ⟨ℚ, inferInstance, Fin 2 → ℚ, inferInstance, inferInstance, inferInstance,
    2, Pi.basisFun ℚ (Fin 2), D0, ε0, LinearEquiv.refl ℚ (Fin 2 → ℚ), R0, ?_⟩
  have hm : (fun i j k : Fin 2 =>
      (Pi.basisFun ℚ (Fin 2)).repr ((Pi.basisFun ℚ (Fin 2)) i * (Pi.basisFun ℚ (Fin 2)) j) k) =
      m0 := by
    funext i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [Pi.basisFun_apply, Pi.basisFun_repr, m0]
  have hu : (fun i : Fin 2 => (Pi.basisFun ℚ (Fin 2)).repr (1 : Fin 2 → ℚ) i) = u0 := by
    funext i
    simp [Pi.basisFun_repr, u0]
  have hS : (fun a i : Fin 2 =>
      (Pi.basisFun ℚ (Fin 2)).repr ((LinearEquiv.refl ℚ (Fin 2 → ℚ)) ((Pi.basisFun ℚ (Fin 2)) a)) i) =
      (fun a i => if a = i then 1 else 0) := by
    funext a i
    fin_cases a <;> fin_cases i <;>
      simp [Pi.basisFun_apply, Pi.basisFun_repr]
  dsimp only
  rw [hm, hu, hS]
  refine ⟨weakBialgebraLaws_0, antipodeLaws_0, triangularLaws_0, 0, 1, ?_⟩
  simp [Fin.sum_univ_two, Pi.basisFun_repr, D0]
