import OMAStatements.S_mo_405292
import Mathlib

open MvPolynomial

namespace OMA.S_mo_405292_proof

noncomputable def fwdHom (p : ℕ) (n : ℕ) :
    MvPolynomial (Fin 2) (ZMod p) →ₐ[ZMod p] MvPolynomial (Fin 2) (ZMod p) :=
  aeval (fun i : Fin 2 => if i = 0 then X 0 else X 1 + X 0 ^ n)

noncomputable def invHom (p : ℕ) (n : ℕ) :
    MvPolynomial (Fin 2) (ZMod p) →ₐ[ZMod p] MvPolynomial (Fin 2) (ZMod p) :=
  aeval (fun i : Fin 2 => if i = 0 then X 0 else X 1 - X 0 ^ n)

lemma fwd_comp_inv (p : ℕ) (n : ℕ) :
    (fwdHom p n).comp (invHom p n) = AlgHom.id (ZMod p) (MvPolynomial (Fin 2) (ZMod p)) := by
  apply algHom_ext
  intro i
  fin_cases i <;> simp [fwdHom, invHom]

lemma inv_comp_fwd (p : ℕ) (n : ℕ) :
    (invHom p n).comp (fwdHom p n) = AlgHom.id (ZMod p) (MvPolynomial (Fin 2) (ZMod p)) := by
  apply algHom_ext
  intro i
  fin_cases i <;> simp [fwdHom, invHom]

noncomputable def shiftEquiv (p : ℕ) (n : ℕ) :
    MvPolynomial (Fin 2) (ZMod p) ≃ₐ[ZMod p] MvPolynomial (Fin 2) (ZMod p) :=
  AlgEquiv.ofAlgHom (fwdHom p n) (invHom p n) (fwd_comp_inv p n) (inv_comp_fwd p n)

lemma shiftEquiv_injective (p : ℕ) [Fact p.Prime] :
    Function.Injective (shiftEquiv p) := by
  intro n m h
  have h1 : shiftEquiv p n (X 1) = shiftEquiv p m (X 1) := congrArg (fun e => e (X 1)) h
  simp only [shiftEquiv, AlgEquiv.ofAlgHom_apply, fwdHom, aeval_X, Fin.isValue,
    one_ne_zero, ↓reduceIte] at h1
  have h2 : (X (0 : Fin 2) : MvPolynomial (Fin 2) (ZMod p)) ^ n = X 0 ^ m :=
    add_left_cancel h1
  have h3 := congrArg (coeff (Finsupp.single (0 : Fin 2) n)) h2
  rw [X_pow_eq_monomial, X_pow_eq_monomial, coeff_monomial, coeff_monomial] at h3
  simp only [↓reduceIte] at h3
  by_contra hne
  have hneq : Finsupp.single (0 : Fin 2) m ≠ Finsupp.single (0 : Fin 2) n := by
    intro heq
    apply hne
    have := congrArg (fun f => f 0) heq
    simpa using this.symm
  rw [if_neg hneq] at h3
  exact one_ne_zero h3

end OMA.S_mo_405292_proof

theorem OMA.solution : type_of% @OMA.S_mo_405292.main := by
  intro p _
  exact Infinite.of_injective (OMA.S_mo_405292_proof.shiftEquiv p)
    (OMA.S_mo_405292_proof.shiftEquiv_injective p)
