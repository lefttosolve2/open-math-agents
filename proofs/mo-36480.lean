import OMAStatements.S_mo_36480
import Mathlib
open OMA.S_mo_36480
open scoped BigOperators
private theorem inc {n d : ℕ} (S : Set (Fin n → K)) (f : Fin n → K) : jetRank d S < jetRank d (insert f S) ↔ jet d f ∉ Submodule.span K (jet d '' S) := by
  unfold jetRank
  rw [Set.image_insert_eq]
  let P := Submodule.span K (jet d '' S)
  let Q := Submodule.span K (insert (jet d f) (jet d '' S))
  have h : P ≤ Q := Submodule.span_mono (Set.subset_insert _ _)
  change Module.finrank K P < Module.finrank K Q ↔ _
  constructor
  · intro hh hf
    have e : Q ≤ P := Submodule.span_le.mpr (Set.insert_subset hf Submodule.subset_span)
    exact (not_lt_of_ge (Submodule.finrank_mono e)) hh
  · intro hf
    apply Submodule.finrank_lt_finrank_of_lt
    apply lt_of_le_of_ne h
    intro eq
    apply hf
    change jet d f ∈ P
    rw [eq]
    exact Submodule.subset_span (Set.mem_insert _ _)
private noncomputable def row {n d : ℕ} (a : J n d) : J n d →ₗ[K] K := ∑ p, a p • LinearMap.proj p
private theorem row_apply {n d : ℕ} (a x : J n d) : row a x = ∑ p, a p * x p := by simp [row, LinearMap.sum_apply]
theorem OMA.solution : type_of% @OMA.S_mo_36480.main := by
  classical
  intro n V
  constructor
  · rintro ⟨m,d,a,h⟩
    refine ⟨d, fun f hf => (inc _ _).2 ?_⟩
    intro hin
    apply hf
    apply (h f).2
    intro i
    rw [← row_apply]
    have le : Submodule.span K (jet d '' (↑V : Set (Fin n → K))) ≤ (row (a i)).ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨v,hv,rfl⟩
      exact (row_apply _ _).trans ((h v).1 hv i)
    exact le hin
  · rintro ⟨d,h⟩
    let P := Submodule.span K (jet d '' (↑V : Set (Fin n → K)))
    let B := Module.finBasis K (J n d ⧸ P)
    let L := fun i => (B.coord i).comp P.mkQ
    refine ⟨_, d, fun i p => L i (Pi.single p 1), ?_⟩
    have ev (i) (x : J n d) : ∑ p, L i (Pi.single p 1) * x p = L i x := by
      conv_rhs => rw [← (Pi.basisFun K (Fin n × Fin d)).sum_repr x]
      simp [map_sum, Pi.basisFun_apply, mul_comm]
    intro f
    simp only [ev]
    constructor
    · intro hf i
      have hz : P.mkQ (jet d f) = 0 := (Submodule.Quotient.mk_eq_zero P).2 (Submodule.subset_span ⟨f,hf,rfl⟩)
      simp [L,hz]
    · intro hz
      by_contra hf
      apply (inc _ _).1 (h f hf)
      apply (Submodule.Quotient.mk_eq_zero P).1
      apply B.repr.injective
      ext i
      simpa [L, Module.Basis.coord_apply] using hz i
