import OMAStatements.S_arxiv_1905_01868
import Mathlib

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_01868.main := by
  intro B C E _ _ _ rest extend incl approx co as hco has X Y W φ τ
  let hF := co.fullyFaithfulROfIsIsoCounit
  let hI := as.fullyFaithfulLOfIsIsoUnit
  let Z := rest.obj Y
  let g0 : rest.obj X ⟶ Z := (co.homEquiv X Z).symm (τ ≫ co.unit.app Y)
  have hg0 : co.homEquiv X Z g0 = τ ≫ co.unit.app Y := Equiv.apply_symm_apply _ _
  have hfac : ∀ k : incl.obj W ⟶ Z,
      incl.map (as.homEquiv W Z k) ≫ as.counit.app Z = k := by
    intro k
    have := Adjunction.homEquiv_counit as (g := as.homEquiv W Z k)
    rw [Equiv.symm_apply_apply] at this
    exact this.symm
  let ℓ0 : rest.obj X ⟶ incl.obj (approx.obj Z) := φ.inv ≫ incl.map (as.homEquiv W Z (φ.hom ≫ g0))
  have hℓ0 : ℓ0 ≫ as.counit.app Z = g0 := by
    simp only [ℓ0, Category.assoc, hfac, Iso.inv_hom_id_assoc]
  have hcond : ∀ ℓ : rest.obj X ⟶ incl.obj (approx.obj Z),
      co.unit.app X ≫ extend.map ℓ ≫ extend.map (as.counit.app Z) =
        co.homEquiv X Z (ℓ ≫ as.counit.app Z) := by
    intro ℓ
    rw [Adjunction.homEquiv_unit, Functor.map_comp]
  refine ⟨extend.map ℓ0, ?_, ?_⟩
  · show co.unit.app X ≫ extend.map ℓ0 ≫ extend.map (as.counit.app Z) = τ ≫ co.unit.app Y
    rw [hcond, hℓ0, hg0]
  · intro lift' hlift'
    have hpre : extend.map (hF.preimage lift') = lift' := hF.map_preimage lift'
    set ℓ := hF.preimage lift'
    rw [← hpre] at hlift' ⊢
    have h1 : ℓ ≫ as.counit.app Z = g0 := by
      apply (co.homEquiv X Z).injective
      rw [← hcond, hlift', hg0]
    have h2 : φ.hom ≫ ℓ = incl.map (as.homEquiv W Z (φ.hom ≫ g0)) := by
      have hm : incl.map (hI.preimage (φ.hom ≫ ℓ)) = φ.hom ≫ ℓ := hI.map_preimage _
      rw [← hm]
      congr 1
      apply (as.homEquiv W Z).symm.injective
      rw [Equiv.symm_apply_apply, Adjunction.homEquiv_counit, hm, Category.assoc, h1]
    have h3 : ℓ = ℓ0 := by
      simp only [ℓ0, ← h2, Iso.inv_hom_id_assoc]
    rw [h3]
