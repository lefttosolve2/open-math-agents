import OMAStatements.S_mo_500747
import Mathlib

open AlgebraicGeometry CategoryTheory

namespace OMA.MO500747

open OMA.S_mo_500747 Polynomial

/-- The affine line over `ℂ`. -/
noncomputable abbrev A1 : Over (Spec (CommRingCat.of ℂ)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ[X])))

instance : Algebra.Smooth ℂ ℂ[X] := ⟨inferInstance, inferInstance⟩

theorem A1_smoothVariety : IsSmoothVariety ℂ A1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show IsIntegral (Spec (CommRingCat.of ℂ[X]))
    infer_instance
  · have : IsAffineHom A1.hom := by
      show IsAffineHom (Spec.map _)
      infer_instance
    exact IsSeparated.of_isAffineHom _
  · exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
      (RingHom.finiteType_algebraMap.mpr inferInstance)
  · show QuasiCompact (Spec.map _)
    infer_instance
  · exact (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
      (RingHom.smooth_algebraMap.mpr inferInstance)

/-- The `L`-point of `A1` with coordinate `c`. -/
noncomputable def pt (L : Type) [Field L] [Algebra ℂ L] (c : L) : Pts ℂ L A1 :=
  Over.homMk (Spec.map (CommRingCat.ofHom (aeval c).toRingHom)) (by
    simp only [SpecOver, A1, Over.mk_hom, ← Spec.map_comp]
    congr 1
    ext x
    simp)

/-- The coordinate of an `L`-point of `A1`. -/
noncomputable def coord {L : Type} [Field L] [Algebra ℂ L] (p : Pts ℂ L A1) : L :=
  (Spec.preimage (R := CommRingCat.of ℂ[X]) (S := CommRingCat.of L) p.left).hom X

lemma specMap_left {L L' : Type} [Field L] [Field L'] [Algebra ℂ L] [Algebra ℂ L']
    (ι : L →ₐ[ℂ] L') : (specMap ι).left = Spec.map (CommRingCat.ofHom ι.toRingHom) := rfl

lemma pt_left (L : Type) [Field L] [Algebra ℂ L] (c : L) :
    (pt L c).left = Spec.map (CommRingCat.ofHom (aeval c).toRingHom) := rfl

lemma coord_pt (L : Type) [Field L] [Algebra ℂ L] (c : L) : coord (pt L c) = c := by
  show (Spec.preimage (R := CommRingCat.of ℂ[X]) (S := CommRingCat.of L)
    (Spec.map (CommRingCat.ofHom (aeval c).toRingHom))).hom X = c
  rw [Spec.preimage_map]
  simp

lemma coord_comp {L L' : Type} [Field L] [Field L'] [Algebra ℂ L] [Algebra ℂ L']
    (ι : L →ₐ[ℂ] L') (p : Pts ℂ L A1) : coord (specMap ι ≫ p) = ι (coord p) := by
  set ψ := Spec.preimage (R := CommRingCat.of ℂ[X]) (S := CommRingCat.of L) p.left with hψ
  have key : Spec.preimage (R := CommRingCat.of ℂ[X]) (S := CommRingCat.of L')
      (specMap ι ≫ p).left = ψ ≫ CommRingCat.ofHom ι.toRingHom := by
    apply Spec.map_injective
    rw [Spec.map_preimage, Spec.map_comp, hψ, Spec.map_preimage, Over.comp_left, specMap_left]
  show (Spec.preimage (R := CommRingCat.of ℂ[X]) (S := CommRingCat.of L')
      (specMap ι ≫ p).left).hom X = ι (ψ.hom X)
  rw [key]
  rfl

lemma specMap_pt {L L' : Type} [Field L] [Field L'] [Algebra ℂ L] [Algebra ℂ L']
    (ι : L →ₐ[ℂ] L') (c : L) : specMap ι ≫ pt L c = pt L' (ι c) := by
  apply Over.OverMorphism.ext
  rw [Over.comp_left, specMap_left, pt_left, pt_left, ← Spec.map_comp]
  congr 1
  ext q
  · simp
  · show ι ((aeval c) X) = (aeval (ι c)) X
    simp

open Classical in
/-- The family of maps on points: `0 ↦ 1` and every other point `↦ 0`. -/
noncomputable def phi (L : Type) [Field L] [Algebra ℂ L] (p : Pts ℂ L A1) : Pts ℂ L A1 :=
  pt L (if coord p = 0 then 1 else 0)

lemma phi_nat {L L' : Type} [Field L] [Field L'] [Algebra ℂ L] [Algebra ℂ L']
    (ι : L →ₐ[ℂ] L') (p : Pts ℂ L A1) : phi L' (specMap ι ≫ p) = specMap ι ≫ phi L p := by
  unfold phi
  rw [specMap_pt, coord_comp]
  by_cases h : coord p = 0 <;> simp [h]

end OMA.MO500747

open OMA.MO500747 Polynomial in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_500747.main) := by
  intro h
  obtain ⟨f, hf⟩ := h ℂ A1 A1 A1_smoothVariety A1_smoothVariety (fun L _ _ p => phi L p)
    (by intro L L' _ _ _ _ ι p; exact phi_nat ι p)
  set g := Spec.preimage (R := CommRingCat.of ℂ[X]) (S := CommRingCat.of ℂ[X]) f.left with hg
  have key : ∀ a : ℂ, (g.hom X).eval a = if a = 0 then 1 else 0 := by
    intro a
    have h1 : phi ℂ (pt ℂ a) = pt ℂ a ≫ f := hf ℂ (pt ℂ a)
    have h1' := congrArg (fun q => q.left) h1
    have h2 : Spec.map (CommRingCat.ofHom (aeval (if a = 0 then (1 : ℂ) else 0)).toRingHom) =
        Spec.map (CommRingCat.ofHom (aeval a).toRingHom) ≫ Spec.map g := by
      have e1 : (phi ℂ (pt ℂ a)).left =
          Spec.map (CommRingCat.ofHom (aeval (if a = 0 then (1 : ℂ) else 0)).toRingHom) := by
        simp only [phi, coord_pt, pt_left]
      have h3 : f.left = Spec.map g := by rw [hg, Spec.map_preimage]
      rw [← e1, h1', Over.comp_left, pt_left, h3]
    rw [← Spec.map_comp, Spec.map_inj] at h2
    have h4 := congrArg (fun φ => φ.hom X) h2
    simp only at h4
    rw [show (g.hom X).eval a = (g ≫ CommRingCat.ofHom (aeval a).toRingHom).hom X by
      simp [coe_aeval_eq_eval], ← h4]
    simp
  have hP : g.hom X = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply Set.Infinite.mono (s := ({0}ᶜ : Set ℂ))
    · intro a ha
      have ha' : a ≠ 0 := ha
      simp [IsRoot, key a, ha']
    · exact (Set.finite_singleton (0 : ℂ)).infinite_compl
  have := key 0
  rw [hP] at this
  simp at this
