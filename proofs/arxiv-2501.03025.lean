import OMAStatements.S_arxiv_2501_03025
import Mathlib

open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_arxiv_2501_03025.main := by
  intro E _ _ _ C _ _ A B A' B' _ _ _ _ hA hB g q h
  classical
  -- The cone hypotheses are not needed: only the two spanning conditions are used.
  -- Extract a basis of E inside A and one inside B.
  let bA := Module.Basis.ofSpan (K := ℝ) (s := A) hA.ge
  let bB := Module.Basis.ofSpan (K := ℝ) (s := B) hB.ge
  have hbA : ∀ i, bA i ∈ A := fun i => Module.Basis.ofSpan_subset hA.ge ⟨i, rfl⟩
  have hbB : ∀ j, bB j ∈ B := fun j => Module.Basis.ofSpan_subset hB.ge ⟨j, rfl⟩
  -- G and Q are the linear maps prescribed on these bases.
  let G : E →ₗ[ℝ] E := bA.constr ℝ (fun i => (g ⟨bA i, hbA i⟩ : E))
  let Q : E →ₗ[ℝ] E := bB.constr ℝ (fun j => (q ⟨bB j, hbB j⟩ : E))
  have hG : ∀ i, G (bA i) = (g ⟨bA i, hbA i⟩ : E) := fun i => Module.Basis.constr_basis _ _ _ i
  have hQ : ∀ j, Q (bB j) = (q ⟨bB j, hbB j⟩ : E) := fun j => Module.Basis.constr_basis _ _ _ j
  -- The Gram identity gives Q^* G = id, checked on the two bases.
  have h1 : Q.adjoint ∘ₗ G = LinearMap.id := by
    apply bA.ext
    intro i
    apply InnerProductSpace.ext_inner_right_basis bB
    intro j
    rw [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.adjoint_inner_left, hG, hQ]
    exact (h ⟨bA i, hbA i⟩ ⟨bB j, hbB j⟩).symm
  have h2 : G ∘ₗ Q.adjoint = LinearMap.id := (LinearMap.comp_eq_id_comm ℝ E).mp h1
  have h3 : G.adjoint ∘ₗ Q = LinearMap.id := by
    have := congrArg LinearMap.adjoint h1
    rwa [LinearMap.adjoint_comp, LinearMap.adjoint_adjoint, LinearMap.adjoint_id] at this
  have h4 : Q ∘ₗ G.adjoint = LinearMap.id := (LinearMap.comp_eq_id_comm ℝ E).mp h3
  refine ⟨LinearEquiv.ofLinearMap G Q.adjoint h2 h1, LinearEquiv.ofLinearMap Q G.adjoint h4 h3,
    ?_, ?_, ?_⟩
  · intro a
    have ha : Q.adjoint (g a : E) = (a : E) := by
      apply InnerProductSpace.ext_inner_right_basis bB
      intro j
      rw [LinearMap.adjoint_inner_left, hQ]
      exact (h a ⟨bB j, hbB j⟩).symm
    show G (a : E) = (g a : E)
    rw [← ha]
    exact LinearMap.congr_fun h2 _
  · intro b
    have hb : G.adjoint (q b : E) = (b : E) := by
      apply InnerProductSpace.ext_inner_left_basis bA
      intro i
      rw [LinearMap.adjoint_inner_right, hG]
      exact (h ⟨bA i, hbA i⟩ b).symm
    show Q (b : E) = (q b : E)
    rw [← hb]
    exact LinearMap.congr_fun h4 _
  · show Q = (Q.adjoint).adjoint
    rw [LinearMap.adjoint_adjoint]
