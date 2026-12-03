import OMAStatements.S_mo_364814

namespace D8Derivation
open Polynomial
lemma formula {R : Type*} [CommRing R] (c : R) (p : R[X]) (n : ℕ) :
    (fun q : R[X] => C c*derivative q)^[n] p=C (c^n)*derivative^[n] p := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Function.iterate_succ_apply',ih,derivative_C_mul,pow_succ,map_mul]
    ring

lemma whole : ∀ (c : Polynomial ℂ) (p : Polynomial (Polynomial ℂ)),
    ∃ n : ℕ,(fun q : Polynomial (Polynomial ℂ) => C c*derivative q)^[n] p=0 := by
  intro c p
  refine ⟨p.natDegree+1,?_⟩
  rw [formula,iterate_derivative_eq_zero (by omega : p.natDegree < p.natDegree+1),mul_zero]
end D8Derivation
theorem OMA.solution : type_of% @OMA.S_mo_364814.main := D8Derivation.whole
