import OMAStatements.S_mo_70139
import Mathlib

namespace OMA.P70139

open Topology

/-- The additive group of the reals, written multiplicatively. -/
abbrev N : Type := Multiplicative ℝ

/-- The abstract automorphism group of `N`, as a discrete topological group. -/
def H : Type := MulAut N

instance : Group H := inferInstanceAs (Group (MulAut N))

instance : TopologicalSpace H := ⊥

instance : DiscreteTopology H := ⟨rfl⟩

instance : IsTopologicalGroup H where
  continuous_mul := continuous_of_discreteTopology
  continuous_inv := continuous_of_discreteTopology

/-- The tautological action of `H` on `N`. -/
def act : H →* MulAut N := MonoidHom.id (MulAut N)

/-- The semidirect product `N ⋊ Aut N`. -/
abbrev E : Type := N ⋊[act] H

/-- The two real numbers `1` and `√2`. -/
noncomputable def S2 : Set ℝ := {1, Real.sqrt 2}

theorem S2_li : LinearIndepOn ℚ id S2 := by
  apply linearIndepOn_id_pair one_ne_zero
  intro a ha
  apply irrational_sqrt_two
  refine ⟨a, ?_⟩
  rw [← ha, Rat.smul_def, mul_one]

/-- A Hamel basis of `ℝ` over `ℚ` containing `1` and `√2`. -/
noncomputable def B := Module.Basis.extend S2_li

/-- The index type of `B`. -/
abbrev Ix : Type := ↥(S2_li.extend (Set.subset_univ S2))

theorem mem1 : (1 : ℝ) ∈ S2_li.extend (Set.subset_univ S2) :=
  Module.Basis.subset_extend S2_li (by simp [S2])

theorem mem2 : Real.sqrt 2 ∈ S2_li.extend (Set.subset_univ S2) :=
  Module.Basis.subset_extend S2_li (by simp [S2])

/-- The two basis indices. -/
def i1 : Ix := ⟨1, mem1⟩

noncomputable def i2 : Ix := ⟨Real.sqrt 2, mem2⟩

/-- The `ℚ`-linear automorphism of `ℝ` that swaps the basis vectors `1` and `√2`. -/
noncomputable def Lsw : ℝ ≃ₗ[ℚ] ℝ := B.equiv B (Equiv.swap i1 i2)

theorem Lsw_one : Lsw 1 = Real.sqrt 2 := by
  have h := B.equiv_apply i1 B (Equiv.swap i1 i2)
  rw [Equiv.swap_apply_left] at h
  have e1 : B i1 = 1 := Module.Basis.extend_apply_self S2_li _
  have e2 : B i2 = Real.sqrt 2 := Module.Basis.extend_apply_self S2_li _
  unfold Lsw
  rw [← e1, h, e2]

theorem Lsw_sqrt : Lsw (Real.sqrt 2) = 1 := by
  have h := B.equiv_apply i2 B (Equiv.swap i1 i2)
  rw [Equiv.swap_apply_right] at h
  have e1 : B i1 = 1 := Module.Basis.extend_apply_self S2_li _
  have e2 : B i2 = Real.sqrt 2 := Module.Basis.extend_apply_self S2_li _
  unfold Lsw
  rw [← e2, h, e1]

/-- The same automorphism, as an automorphism of `N`. -/
noncomputable def psi : H := Lsw.toAddEquiv.toMultiplicative

theorem not_cont : ¬ Continuous (fun x : N => (show MulAut N from psi) x) := by
  intro hc
  let f : ℝ →+ ℝ := Lsw.toAddEquiv.toAddMonoidHom
  have hf : Continuous f := by
    have : (f : ℝ → ℝ) =
        Multiplicative.toAdd ∘ (fun x : N => (show MulAut N from psi) x) ∘ Multiplicative.ofAdd := by
      funext x; rfl
    rw [this]
    exact continuous_toAdd.comp (hc.comp continuous_ofAdd)
  let g := f.toRealLinearMap hf
  have key : ∀ x : ℝ, Lsw x = x * Lsw 1 := by
    intro x
    have := g.map_smul x 1
    simp only [smul_eq_mul, mul_one] at this
    exact this
  have h2 := key (Real.sqrt 2)
  rw [Lsw_sqrt, Lsw_one, Real.mul_self_sqrt (by norm_num)] at h2
  norm_num at h2

end OMA.P70139

open OMA.P70139 Topology in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_70139.main) := by
  intro h
  obtain ⟨t, htg, hemb, -, -⟩ := h N H E SemidirectProduct.inl SemidirectProduct.rightHom
    SemidirectProduct.inl_injective SemidirectProduct.rightHom_surjective
    SemidirectProduct.range_inl_eq_ker_rightHom.symm
  let _ : TopologicalSpace E := t
  apply not_cont
  rw [hemb.continuous_iff]
  have hconj : Continuous
      (fun e : E => SemidirectProduct.inr psi * e * (SemidirectProduct.inr psi)⁻¹) :=
    (continuous_const.mul continuous_id).mul continuous_const
  have : (SemidirectProduct.inl : N →* E) ∘ (fun x : N => (show MulAut N from psi) x) =
      (fun e : E => SemidirectProduct.inr psi * e * (SemidirectProduct.inr psi)⁻¹) ∘
        (SemidirectProduct.inl : N →* E) := by
    funext x
    simp only [Function.comp]
    rw [← map_inv SemidirectProduct.inr psi]
    exact SemidirectProduct.inl_aut (φ := act) psi x
  rw [this]
  exact hconj.comp hemb.continuous
