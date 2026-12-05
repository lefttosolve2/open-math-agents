import OMAStatements.S_mo_240379
import Mathlib

open CategoryTheory

namespace OMA.S_mo_240379.P

universe u

lemma mem_ker_iff {R : Type u} [CommRing R] {I J : Ideal R} (h : I ≤ J) (x : R ⧸ I) :
    x ∈ LinearMap.ker (Ideal.Quotient.factorₐ (R₁ := R) h).toLinearMap ↔
      x ∈ J.map (Ideal.Quotient.mk I) := by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [LinearMap.mem_ker, AlgHom.toLinearMap_apply, Ideal.mem_quotient_iff_mem h]
  show Ideal.Quotient.factor h (Ideal.Quotient.mk I r) = 0 ↔ r ∈ J
  rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem]

noncomputable def kerEquiv {R : Type u} [CommRing R] {I J : Ideal R} (h : I ≤ J) :
    LinearMap.ker (Ideal.Quotient.factorₐ (R₁ := R) h).toLinearMap ≃ₗ[R]
      J.map (Ideal.Quotient.mk I) where
  toFun x := ⟨x.1, (mem_ker_iff h x.1).1 x.2⟩
  invFun y := ⟨y.1, (mem_ker_iff h y.1).2 y.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

end OMA.S_mo_240379.P

open CategoryTheory OMA.S_mo_240379.P in
theorem OMA.solution : type_of% @OMA.S_mo_240379.main := by
  intro R _ I J h n
  let g := (Ideal.Quotient.factorₐ (R₁ := R) h).toLinearMap
  have hg : Function.Surjective g := by
    intro y
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨Ideal.Quotient.mk I r, rfl⟩
  have hS := LinearMap.shortExact_shortComplexKer hg
  let e : g.shortComplexKer.X₁ ≅ OMA.S_mo_240379.idealQuotient I J := (kerEquiv h).toModuleIso
  refine ⟨fun hB hC => ?_, fun hB hA => ?_, fun hA hC => ?_⟩
  · have := hS.hasProjectiveDimensionLT_X₁ (n + 1) hB hC
    exact hasProjectiveDimensionLT_of_iso e (n + 1)
  · have hA' : HasProjectiveDimensionLT g.shortComplexKer.X₁ (n + 1) :=
      hasProjectiveDimensionLT_of_iso e.symm (n + 1)
    exact hS.hasProjectiveDimensionLT_X₃ (n + 1) hA' hB
  · have hA' : HasProjectiveDimensionLT g.shortComplexKer.X₁ (n + 1) :=
      hasProjectiveDimensionLT_of_iso e.symm (n + 1)
    exact hS.hasProjectiveDimensionLT_X₂ (n + 1) hA' hC
