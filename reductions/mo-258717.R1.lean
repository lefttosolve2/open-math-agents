import OMAStatements.S_mo_258717

-- Reduction mo-258717.R1 of Projective tensor squares of uniform algebras
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_258717_R1

open scoped TensorProduct
open OMA.S_mo_258717

/-- Uniform norm comparison for finite tensors with analytic polynomial factors. -/
def H1 : Prop :=
  letI : SeminormedAddCommGroup (⨂[ℂ] _ : Fin 2, bidiskAlgebra) :=
    @PiTensorProduct.instSeminormedAddCommGroup (Fin 2) inferInstance ℂ
      (fun _ ↦ bidiskAlgebra) (fun _ ↦ inferInstance) inferInstance (fun _ ↦ inferInstance)
  ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (p q : Fin N → bidiskAlgebra),
    (∀ j, (p j).val ∈ Submodule.span ℂ (Set.range monomial)) →
    (∀ j, (q j).val ∈ Submodule.span ℂ (Set.range monomial)) →
    let u := ∑ j, PiTensorProduct.tprod ℂ ![p j, q j]
    ‖u‖ ≤ C * ‖PiTensorProduct.mapLIncl (fun _ : Fin 2 => bidiskAlgebra) u‖

/-- Finite tensors of analytic polynomials are dense in the projective tensor square. -/
def H2 : Prop :=
  letI : SeminormedAddCommGroup (⨂[ℂ] _ : Fin 2, bidiskAlgebra) :=
    @PiTensorProduct.instSeminormedAddCommGroup (Fin 2) inferInstance ℂ
      (fun _ ↦ bidiskAlgebra) (fun _ ↦ inferInstance) inferInstance (fun _ ↦ inferInstance)
  Dense {u : (⨂[ℂ] _ : Fin 2, bidiskAlgebra) |
    ∃ (N : ℕ) (p q : Fin N → bidiskAlgebra),
      (∀ j, (p j).val ∈ Submodule.span ℂ (Set.range monomial)) ∧
      (∀ j, (q j).val ∈ Submodule.span ℂ (Set.range monomial)) ∧
      u = ∑ j, PiTensorProduct.tprod ℂ ![p j, q j]}

theorem main : H1 → H2 → type_of% @OMA.S_mo_258717.main := by
  intro h1 h2
  let : SeminormedAddCommGroup (⨂[ℂ] _ : Fin 2, bidiskAlgebra) :=
    @PiTensorProduct.instSeminormedAddCommGroup (Fin 2) inferInstance ℂ
      (fun _ ↦ bidiskAlgebra) (fun _ ↦ inferInstance) inferInstance (fun _ ↦ inferInstance)
  obtain ⟨C, _, hC⟩ := h1
  refine ⟨C, fun u ↦ ?_⟩
  let L := PiTensorProduct.mapLIncl (fun _ : Fin 2 => bidiskAlgebra)
  have hclosed : IsClosed {v | ‖v‖ ≤ C * ‖L v‖} :=
    isClosed_le continuous_norm (continuous_const.mul (continuous_norm.comp L.continuous))
  refine closure_minimal ?_ hclosed (h2 u)
  rintro _ ⟨N, p, q, hp, hq, rfl⟩
  exact hC N p q hp hq

end OMA.R_mo_258717_R1
