import OMAStatements.S_mo_377725
import Mathlib

open OMA.S_mo_377725
open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_377725.main := by
  intro A _ _ n b dual hrec
  classical
  let _ : FiniteDimensional ℂ A := Module.Finite.of_basis b
  let e := coordinates b
  let T := Submodule.orderIsoMapComap e
  have hsemi : IsSemisimpleRing A := by
    change IsSemisimpleModule A A
    rw [isSemisimpleModule_iff]
    constructor
    intro I
    let J := T (I.restrictScalars ℂ)
    let K := T.symm Jᗮ
    have hK (x : A) : x ∈ K ↔ e x ∈ Jᗮ := Iff.rfl
    have hmul_basis (i : Fin n) (x : A) (hx : x ∈ K) : b i * x ∈ K := by
      rw [hK, Submodule.mem_orthogonal]
      intro z hz
      obtain ⟨y, hy, rfl⟩ := hz
      change ⟪e y, e (b i * x)⟫_ℂ = 0
      rw [hrec i y x]
      exact (Submodule.mem_orthogonal J (e x)).mp ((hK x).mp hx) _
        ⟨b (dual i) * y, I.smul_mem (b (dual i)) hy, rfl⟩
    let L : Submodule A A :=
      { carrier := (K : Set A)
        zero_mem' := K.zero_mem
        add_mem' := K.add_mem
        smul_mem' := by
          intro r x hx
          change r * x ∈ K
          rw [← b.sum_repr r, Finset.sum_mul]
          apply K.sum_mem
          intro i _
          rw [Algebra.smul_mul_assoc]
          exact K.smul_mem _ (hmul_basis i x hx) }
    refine ⟨L, (Submodule.isCompl_restrictScalars_iff ℂ).mp ?_⟩
    change IsCompl (I.restrictScalars ℂ) K
    have hc := T.symm.isCompl J.isCompl_orthogonal
    simpa [J, K] using hc
  exact IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed ℂ A
