import OMAStatements.S_mo_398253
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Proof of `OMA.S_mo_398253.main`

Given `k` alternating bilinear forms `α : Fin k → V →ₗ[F] V →ₗ[F] F` on an `N`-dimensional
space `V` with `k + 2 ≤ N`, choose `u ≠ 0` in `V` and consider `L : V →ₗ[F] (Fin k → F)`
defined by `L v i = α i u v`. By rank-nullity, `dim(ker L) ≥ N - k ≥ 2`. Since `u ∈ ker L`
spans a `1`-dimensional subspace, there exists `v ∈ ker L` outside `F ∙ u`. Then `span {u, v}`
has dimension `2` and is isotropic for every `α i`.
-/

namespace Proof398253

lemma main_proof :
    ∀ (F : Type) [Field F] (V : Type) [AddCommGroup V] [Module F V] [FiniteDimensional F V]
      (k : ℕ) (α : Fin k → V →ₗ[F] V →ₗ[F] F),
      (∀ i x, α i x x = 0) → k + 2 ≤ Module.finrank F V →
        ∃ W : Submodule F V, Module.finrank F W = 2 ∧
          ∀ i, ∀ x ∈ W, ∀ y ∈ W, α i x y = 0 := by
  intro F _ V _ _ _ k α halt hdim
  have hpos : 0 < Module.finrank F V := by omega
  obtain ⟨u, hu⟩ : ∃ u : V, u ≠ 0 := by
    rw [Module.finrank_pos_iff] at hpos
    exact exists_ne 0
  let L : V →ₗ[F] (Fin k → F) := LinearMap.pi fun i => α i u
  have hrk : Module.finrank F (LinearMap.range L) + Module.finrank F (LinearMap.ker L) =
      Module.finrank F V := by
    rw [← (L.quotKerEquivRange).finrank_eq]
    exact Submodule.finrank_quotient_add_finrank (LinearMap.ker L)
  have hrange_le : Module.finrank F (LinearMap.range L) ≤ k := by
    calc
      Module.finrank F (LinearMap.range L) ≤ Module.finrank F (Fin k → F) :=
        Submodule.finrank_le (LinearMap.range L)
      _ = k := Module.finrank_fin_fun F
  have hker_ge : 2 ≤ Module.finrank F (LinearMap.ker L) := by omega
  have hu_ker : u ∈ LinearMap.ker L := by
    rw [LinearMap.mem_ker]
    ext i
    exact halt i u
  let U : Submodule F V := Submodule.span F {u}
  have hU_dim : Module.finrank F U = 1 := by
    have hli1 : LinearIndependent F (fun _ : Fin 1 => u) := by
      rw [linearIndependent_iff]
      intro l hl
      rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (fun _ => zero_smul F u),
        Fin.sum_univ_one] at hl
      have hl0 : l 0 = 0 := (smul_eq_zero.mp hl).resolve_right hu
      exact Finsupp.ext fun i => by rw [Fin.eq_zero i, hl0, Finsupp.coe_zero, Pi.zero_apply]
    have hset1 : Set.range (fun _ : Fin 1 => u) = ({u} : Set V) := by
      ext x
      simp only [Set.mem_range, exists_const, Set.mem_singleton_iff]
      exact eq_comm
    change Module.finrank F (Submodule.span F ({u} : Set V)) = 1
    rw [← hset1, finrank_span_eq_card hli1, Fintype.card_fin]
  have hnot_le : ¬ LinearMap.ker L ≤ U := by
    intro hle
    have hle_dim : Module.finrank F (LinearMap.ker L) ≤ Module.finrank F U :=
      Submodule.finrank_mono hle
    omega
  obtain ⟨v, hv_ker, hv_nmem⟩ : ∃ v ∈ LinearMap.ker L, v ∉ U := by
    by_contra h
    push Not at h
    exact hnot_le h
  have hv_ne : v ≠ 0 := fun h0 => hv_nmem (h0 ▸ U.zero_mem)
  let W : Submodule F V := Submodule.span F ({u, v} : Set V)
  refine ⟨W, ?_, ?_⟩
  · have hli : LinearIndependent F ![u, v] := by
      rw [linearIndependent_fin2]
      refine ⟨hv_ne, fun a ha => ?_⟩
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at ha
      have ha0 : a ≠ 0 := fun h0 => hu (by simpa [h0] using ha.symm)
      apply hv_nmem
      have hv_eq : v = a⁻¹ • u := by
        rw [← ha, smul_smul, inv_mul_cancel₀ ha0, one_smul]
      rw [hv_eq]
      exact Submodule.smul_mem U a⁻¹ (Submodule.subset_span (Set.mem_singleton u))
    have hset : Set.range ![u, v] = ({u, v} : Set V) := by
      ext x
      simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    change Module.finrank F (Submodule.span F ({u, v} : Set V)) = 2
    rw [← hset, finrank_span_eq_card hli, Fintype.card_fin]
  · intro i x hx y hy
    rw [Submodule.mem_span_pair] at hx hy
    rcases hx with ⟨a, b, rfl⟩
    rcases hy with ⟨c, d, rfl⟩
    have huv : α i u v = 0 := by
      have hLv : L v = 0 := LinearMap.mem_ker.mp hv_ker
      exact congrFun hLv i
    have hvu : α i v u = 0 := by
      have hsum : α i (u + v) (u + v) = 0 := halt i (u + v)
      simp only [map_add, LinearMap.add_apply, halt i u, halt i v, huv, zero_add, add_zero] at hsum
      exact hsum
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      halt i u, halt i v, huv, hvu, mul_zero, add_zero]

end Proof398253

theorem OMA.solution : type_of% @OMA.S_mo_398253.main :=
  Proof398253.main_proof
