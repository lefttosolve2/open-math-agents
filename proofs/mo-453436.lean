import OMAStatements.S_mo_453436
import Mathlib

open TensorProduct

namespace MO453436

private abbrev F := AddMonoidAlgebra ℚ (ZMod 4)
private abbrev G := AddMonoidAlgebra ℚ (ZMod 2)

private def f : ZMod 4 →+ ZMod 2 :=
  (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).toAddMonoidHom

private noncomputable def phi : F →ₐc[ℚ] G :=
  AddMonoidAlgebra.mapDomainBialgHom ℚ f

private lemma phi_antipode (x : F) :
    phi (HopfAlgebra.antipode ℚ x) = HopfAlgebra.antipode ℚ (phi x) := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single g r =>
    simp [phi, AddMonoidAlgebra.antipode_single, AddMonoidAlgebra.mapDomainBialgHom_single]

private lemma bot_isHopfSubalgebra :
    OMA.S_mo_453436.IsHopfSubalgebra (⊥ : Subalgebra ℚ G) := by
  refine ⟨?_, ?_⟩
  · intro y hy
    rw [Algebra.mem_bot] at hy
    rcases hy with ⟨r, rfl⟩
    refine ⟨r • ((1 : (⊥ : Subalgebra ℚ G)) ⊗ₜ[ℚ] (1 : (⊥ : Subalgebra ℚ G))), ?_⟩
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, Bialgebra.comul_one,
      Algebra.TensorProduct.one_def, TensorProduct.map_tmul]
    rfl
  · intro y hy
    rw [Algebra.mem_bot] at hy
    rcases hy with ⟨r, rfl⟩
    rw [Algebra.algebraMap_eq_smul_one, map_smul, HopfAlgebra.antipode_one,
      ← Algebra.algebraMap_eq_smul_one, Algebra.mem_bot]
    exact ⟨r, rfl⟩

private noncomputable def alpha : F →ₗ[ℚ] ℚ :=
  Finsupp.lapply (1 : ZMod 4) ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap

private noncomputable def beta : F →ₗ[ℚ] ℚ :=
  Finsupp.lapply (1 : ZMod 2) ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap ∘ₗ
    phi.toLinearMap

private noncomputable def psi : F ⊗[ℚ] F →ₗ[ℚ] ℚ :=
  LinearMap.mul' ℚ ℚ ∘ₗ TensorProduct.map alpha beta

private lemma beta_eq_zero_of_mem_comap {y : F}
    (hy : y ∈ (⊥ : Subalgebra ℚ G).comap (phi : F →ₐ[ℚ] G)) : beta y = 0 := by
  change phi y ∈ (⊥ : Subalgebra ℚ G) at hy
  rw [Algebra.mem_bot] at hy
  rcases hy with ⟨r, hr⟩
  have hphi : phi y = AddMonoidAlgebra.single (0 : ZMod 2) r := by
    rw [← hr, Algebra.algebraMap_eq_smul_one, AddMonoidAlgebra.one_def,
      AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  change (AddMonoidAlgebra.coeffLinearEquiv ℚ (phi y)) (1 : ZMod 2) = 0
  rw [hphi]
  change (Finsupp.single (0 : ZMod 2) r) (1 : ZMod 2) = 0
  rw [Finsupp.single_eq_of_ne (by decide : (1 : ZMod 2) ≠ 0)]

private lemma psi_eq_zero_on_range {S : Subalgebra ℚ F}
    (hS : S = (⊥ : Subalgebra ℚ G).comap (phi : F →ₐ[ℚ] G))
    {z : F ⊗[ℚ] F}
    (hz : z ∈ LinearMap.range (TensorProduct.map S.val.toLinearMap S.val.toLinearMap)) :
    psi z = 0 := by
  rcases hz with ⟨w, rfl⟩
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul u v =>
    have hv : v.1 ∈ (⊥ : Subalgebra ℚ G).comap (phi : F →ₐ[ℚ] G) := hS ▸ v.2
    simp [psi, beta_eq_zero_of_mem_comap hv]
  | add w₁ w₂ h₁ h₂ =>
    simp [map_add, h₁, h₂]

private lemma not_comap_isHopfSubalgebra :
    ¬ OMA.S_mo_453436.IsHopfSubalgebra ((⊥ : Subalgebra ℚ G).comap (phi : F →ₐ[ℚ] G)) := by
  intro hHopf
  set S : Subalgebra ℚ F := (⊥ : Subalgebra ℚ G).comap (phi : F →ₐ[ℚ] G)
  set x : F := AddMonoidAlgebra.single (1 : ZMod 4) (1 : ℚ) -
    AddMonoidAlgebra.single (3 : ZMod 4) (1 : ℚ)
  have hf13 : f (1 : ZMod 4) = f (3 : ZMod 4) := by decide
  have hxS : x ∈ S := by
    change (phi : F →ₐ[ℚ] G) x ∈ (⊥ : Subalgebra ℚ G)
    have hphix : phi x = 0 := by
      simp [x, phi, map_sub, AddMonoidAlgebra.mapDomainBialgHom_single, hf13]
    change phi x ∈ (⊥ : Subalgebra ℚ G)
    rw [hphix]
    exact zero_mem _
  have hcomul_mem : Coalgebra.comul (R := ℚ) x ∈
      LinearMap.range (TensorProduct.map S.val.toLinearMap S.val.toLinearMap) :=
    hHopf.1 x hxS
  have hpsi_zero : psi (Coalgebra.comul (R := ℚ) x) = 0 :=
    psi_eq_zero_on_range rfl hcomul_mem
  have hcomul_x : Coalgebra.comul (R := ℚ) x =
      AddMonoidAlgebra.single (1 : ZMod 4) (1 : ℚ) ⊗ₜ[ℚ]
        AddMonoidAlgebra.single (1 : ZMod 4) (1 : ℚ) -
      AddMonoidAlgebra.single (3 : ZMod 4) (1 : ℚ) ⊗ₜ[ℚ]
        AddMonoidAlgebra.single (3 : ZMod 4) (1 : ℚ) := by
    simp only [x, map_sub, (AddMonoidAlgebra.isGroupLikeElem_single_one (R := ℚ) (A := ℚ) (1 : ZMod 4)).comul_eq_tmul_self,
      (AddMonoidAlgebra.isGroupLikeElem_single_one (R := ℚ) (A := ℚ) (3 : ZMod 4)).comul_eq_tmul_self]
  have ha1 : alpha (AddMonoidAlgebra.single (1 : ZMod 4) (1 : ℚ)) = 1 := by
    change (Finsupp.single (1 : ZMod 4) (1 : ℚ)) (1 : ZMod 4) = 1
    simp
  have ha3 : alpha (AddMonoidAlgebra.single (3 : ZMod 4) (1 : ℚ)) = 0 := by
    change (Finsupp.single (3 : ZMod 4) (1 : ℚ)) (1 : ZMod 4) = 0
    rw [Finsupp.single_eq_of_ne (by decide : (1 : ZMod 4) ≠ 3)]
  have hf1 : f (1 : ZMod 4) = (1 : ZMod 2) := by decide
  have hb1 : beta (AddMonoidAlgebra.single (1 : ZMod 4) (1 : ℚ)) = 1 := by
    change (AddMonoidAlgebra.coeffLinearEquiv ℚ
      (phi (AddMonoidAlgebra.single (1 : ZMod 4) (1 : ℚ)))) (1 : ZMod 2) = 1
    rw [show phi (AddMonoidAlgebra.single (1 : ZMod 4) (1 : ℚ)) =
      AddMonoidAlgebra.single (1 : ZMod 2) (1 : ℚ) by
        simp [phi, AddMonoidAlgebra.mapDomainBialgHom_single, hf1]]
    change (Finsupp.single (1 : ZMod 2) (1 : ℚ)) (1 : ZMod 2) = 1
    simp
  have hpsi_one : psi (Coalgebra.comul (R := ℚ) x) = 1 := by
    rw [hcomul_x, map_sub]
    simp [psi, ha1, ha3, hb1]
  linarith

end MO453436

theorem OMA.solution : type_of% @OMA.S_mo_453436.main := by
  intro hall
  exact MO453436.not_comap_isHopfSubalgebra
    (hall ℚ MO453436.F MO453436.G MO453436.phi MO453436.phi_antipode ⊥
      MO453436.bot_isHopfSubalgebra)
