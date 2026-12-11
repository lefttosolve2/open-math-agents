import OMAStatements.S_mo_60883

open OMA.S_mo_60883
open TopologicalSpace
open scoped Manifold ContDiff

namespace OMA.P_mo_60883

lemma residue_nonzero {R K : Type*} [CommRing R] [Field K]
    (ev : R →+* K) (a b : R)
    (e : PullbackIdealStalk a b ≃ₗ[R] R) :
    (ev a, ev b) ≠ 0 := by
  intro hz
  have ha : ev a = 0 := congrArg Prod.fst hz
  have hb : ev b = 0 := congrArg Prod.snd hz
  let P := Submodule.span R ({(-b, a)} : Set (R × R))
  let L : (R × R) →ₗ[R] R := e.toLinearMap.comp P.mkQ
  have hL : Function.Surjective L := e.surjective.comp P.mkQ_surjective
  let α := L (1, 0)
  let β := L (0, 1)
  have formula (u v : R) : L (u, v) = u * α + v * β := by
    have h : (u, v) = u • ((1, 0) : R × R) + v • ((0, 1) : R × R) := by
      ext <;> simp
    conv_lhs => rw [h]
    rw [map_add, map_smul, map_smul]
    rfl
  have hker : L (β, -α) = 0 := by
    rw [formula]
    ring
  have hm : (β, -α) ∈ P := by
    rw [← Submodule.ker_mkQ P]
    apply LinearMap.mem_ker.mpr
    apply e.injective
    change L (β, -α) = e 0
    simpa only [map_zero] using hker
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hm
  have hc1 : c * (-b) = β := congrArg Prod.fst hc
  have hc2 : c * a = -α := congrArg Prod.snd hc
  have hβ : ev β = 0 := by
    have h := congrArg ev hc1
    simpa [hb] using h.symm
  have hα : ev α = 0 := by
    have h := congrArg ev hc2
    simpa [ha] using h.symm
  obtain ⟨⟨u, v⟩, huv⟩ := hL (1 : R)
  have h := congrArg ev huv
  rw [formula] at h
  simpa [hα, hβ] using h

end OMA.P_mo_60883

open OMA.P_mo_60883

theorem OMA.solution : type_of% @OMA.S_mo_60883.main := by
  intro d M N _ _ _ _ _ _ _ _ _ _ p f hf h
  let U := chartPreimage p f hf.1
  let g := smoothCenteredCoordinates p f hf
  have hn (x : U) : g x ≠ 0 := by
    obtain ⟨e⟩ := h x
    let ev := smoothSheafCommRing.eval (realModel d) 𝓘(ℝ, ℂ) M ℂ (x : M)
    have hn' := residue_nonzero ev (smoothGerm U x (firstCoordinate U g))
      (smoothGerm U x (secondCoordinate U g)) e
    have he₁ : ev (smoothGerm U x (firstCoordinate U g)) = (g x).1 :=
      smoothSheafCommRing.eval_germ (IM := realModel d) (I := 𝓘(ℝ, ℂ))
        U (x : M) x.2 (firstCoordinate U g)
    have he₂ : ev (smoothGerm U x (secondCoordinate U g)) = (g x).2 :=
      smoothSheafCommRing.eval_germ (IM := realModel d) (I := 𝓘(ℝ, ℂ))
        U (x : M) x.2 (secondCoordinate U g)
    rw [he₁, he₂] at hn'
    exact hn'
  change ∃ line : U → Submodule ℂ (ℂ × ℂ), _
  refine ⟨fun x ↦ Submodule.span ℂ {g x}, ?_, ?_⟩
  · intro x
    exact Submodule.mem_span_singleton_self (g x)
  · intro x
    refine ⟨⊤, by simp, ⟨fun y ↦ g y.1, g.contMDiff.comp contMDiff_subtype_val⟩, ?_⟩
    intro y
    exact ⟨hn y.1, rfl⟩
