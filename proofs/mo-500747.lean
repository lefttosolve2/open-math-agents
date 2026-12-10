import OMAStatements.S_mo_500747

open OMA.S_mo_500747

open AlgebraicGeometry CategoryTheory

namespace OMA.P_mo_500747

/-- The affine line over `k` as a `k`-scheme. -/
noncomputable abbrev A1 (k : Type) [Field k] : Over (Spec (CommRingCat.of k)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k (Polynomial k))))

/-- The ideal of a point of the affine line. -/
def idl {k : Type} [Field k] (x : (A1 k).left) : Ideal (Polynomial k) :=
  PrimeSpectrum.asIdeal (R := Polynomial k) x

lemma smoothVar (k : Type) [Field k] : IsSmoothVariety k (A1 k) := by
  have hs : Smooth (Spec.map (CommRingCat.ofHom (algebraMap k (Polynomial k)))) := by
    rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
    exact RingHom.smooth_algebraMap.mpr ⟨inferInstance, inferInstance⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show IsIntegral (Spec (CommRingCat.of (Polynomial k)))
    infer_instance
  · show IsSeparated (Spec.map _)
    infer_instance
  · show LocallyOfFiniteType (Spec.map _)
    infer_instance
  · show QuasiCompact (Spec.map _)
    infer_instance
  · exact hs

lemma evalA1 (k : Type) [Field k] (a : k) :
    Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom a)) ≫ (A1 k).hom = 𝟙 _ := by
  simp only [A1, Over.mk_hom, ← Spec.map_comp]
  rw [← Spec.map_id]
  congr 1
  ext x
  simp

/-- The constant `L`-point with value `a`. -/
noncomputable def cst (k L : Type) [Field k] [Field L] [Algebra k L] (a : k) : Pts k L (A1 k) :=
  Over.homMk ((SpecOver k L).hom ≫ Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom a))) (by
    rw [Category.assoc, evalA1, Category.comp_id])

lemma cst_nat (k L L' : Type) [Field k] [Field L] [Field L'] [Algebra k L] [Algebra k L']
    (ι : L →ₐ[k] L') (a : k) : specMap ι ≫ cst k L a = cst k L' a := by
  ext1
  simp only [cst, Over.comp_left, Over.homMk_left]
  rw [← Category.assoc, Over.w]

lemma mem_cst (k L : Type) [Field k] [Field L] [Algebra k L] (a : k)
    (s : Spec (CommRingCat.of L)) (p : Polynomial k) :
    p ∈ idl ((cst k L a).left.base s) ↔ p.eval a = 0 := by
  have h : (SpecOver k L).hom.base s = (default : Spec (CommRingCat.of k)) :=
    Subsingleton.elim _ _
  have hs : PrimeSpectrum.asIdeal (R := L) s = ⊥ := by
    rw [Subsingleton.elim s default]
    rfl
  show p ∈ Ideal.comap (Polynomial.evalRingHom a)
    (Ideal.comap (algebraMap k L) (PrimeSpectrum.asIdeal (R := L) s)) ↔ _
  rw [hs]
  simp

/-- The generic point of the affine line. -/
noncomputable def gen (k : Type) [Field k] : Pts k (RatFunc k) (A1 k) :=
  Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap (Polynomial k) (RatFunc k)))) (by
    simp only [SpecOver, A1, Over.mk_hom, ← Spec.map_comp]
    rw [IsScalarTower.algebraMap_eq k (Polynomial k) (RatFunc k)]
    rfl)

lemma idl_gen (k : Type) [Field k] (s : Spec (CommRingCat.of (RatFunc k))) :
    idl ((gen k).left.base s) = ⊥ := by
  have h : s = (default : Spec (CommRingCat.of (RatFunc k))) := Subsingleton.elim _ _
  subst h
  ext p
  show p ∈ Ideal.comap (algebraMap (Polynomial k) (RatFunc k)) (⊥ : Ideal (RatFunc k)) ↔ _
  simp only [Ideal.mem_comap, Ideal.mem_bot]
  exact map_eq_zero_iff _ (IsFractionRing.injective (Polynomial k) (RatFunc k))

/-- The predicate: the point lies at the generic point. -/
def Q {k L : Type} [Field k] [Field L] [Algebra k L] (p : Pts k L (A1 k)) : Prop :=
  idl (p.left.base (default : Spec (CommRingCat.of L))) = ⊥

lemma Q_nat {k L L' : Type} [Field k] [Field L] [Field L'] [Algebra k L] [Algebra k L']
    (ι : L →ₐ[k] L') (p : Pts k L (A1 k)) : Q (specMap ι ≫ p) ↔ Q p := by
  have h : (specMap ι).left.base (default : Spec (CommRingCat.of L')) =
      (default : Spec (CommRingCat.of L)) :=
    Subsingleton.elim (α := Spec (CommRingCat.of L)) _ _
  simp only [Q, Over.comp_left, Scheme.Hom.comp_apply]
  rw [h]

/-- The natural, non-geometric family of maps: the generic point goes to the point `0`. -/
noncomputable def phi (k : Type) [Field k] (L : Type) [Field L] [Algebra k L]
    (p : Pts k L (A1 k)) : Pts k L (A1 k) :=
  @ite _ (Q p) (Classical.propDecidable _) (cst k L 0) p

lemma phi_nat (k : Type) [Field k] (L L' : Type) [Field L] [Field L'] [Algebra k L]
    [Algebra k L'] (ι : L →ₐ[k] L') (p : Pts k L (A1 k)) :
    phi k L' (specMap ι ≫ p) = specMap ι ≫ phi k L p := by
  by_cases hq : Q p
  · have hq' : Q (specMap ι ≫ p) := (Q_nat ι p).mpr hq
    rw [phi, phi, if_pos hq, if_pos hq', cst_nat]
  · have hq' : ¬ Q (specMap ι ≫ p) := fun h => hq ((Q_nat ι p).mp h)
    rw [phi, phi, if_neg hq, if_neg hq']

lemma key (k : Type) [Field k] (f : A1 k ⟶ A1 k)
    (hf : ∀ (L : Type) [Field L] [Algebra k L] (p : Pts k L (A1 k)), phi k L p = p ≫ f) :
    False := by
  have hq1 : ¬ Q (cst k k 1) := by
    intro h
    have hm : (Polynomial.X - Polynomial.C 1 : Polynomial k) ∈
        idl ((cst k k 1).left.base (default : Spec (CommRingCat.of k))) := by
      rw [mem_cst]
      simp
    rw [Q] at h
    rw [h, Ideal.mem_bot] at hm
    have := congrArg (Polynomial.eval 0) hm
    simp at this
  have hqg : Q (gen k) := idl_gen k _
  have h1 := hf k (cst k k 1)
  have h2 := hf (RatFunc k) (gen k)
  rw [phi, if_neg hq1] at h1
  rw [phi, if_pos hqg] at h2
  have e1 := congrArg (fun g => g.left.base (default : Spec (CommRingCat.of k))) h1
  have e2 := congrArg (fun g => g.left.base (default : Spec (CommRingCat.of (RatFunc k)))) h2
  simp only [Over.comp_left, Scheme.Hom.comp_apply] at e1 e2
  set x1 := (cst k k 1).left.base (default : Spec (CommRingCat.of k)) with hx1
  set g := (gen k).left.base (default : Spec (CommRingCat.of (RatFunc k))) with hg
  set y0 := (cst k (RatFunc k) 0).left.base (default : Spec (CommRingCat.of (RatFunc k)))
    with hy0
  have hsp : g ⤳ x1 := by
    refine (PrimeSpectrum.le_iff_specializes (R := Polynomial k) g x1).mp ?_
    show idl g ≤ idl x1
    rw [hg, idl_gen]
    exact bot_le
  have hsp2 := hsp.map f.left.continuous
  rw [← e1, ← e2] at hsp2
  have hle : idl y0 ≤ idl x1 := (PrimeSpectrum.le_iff_specializes (R := Polynomial k) _ _).mpr hsp2
  have hX : (Polynomial.X : Polynomial k) ∈ idl y0 := by
    rw [hy0, mem_cst]
    simp
  have hX1 := hle hX
  rw [hx1, mem_cst] at hX1
  simp at hX1

end OMA.P_mo_500747

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_500747.main) := by
  intro h
  obtain ⟨f, hf⟩ := h (AlgebraicClosure ℚ) (OMA.P_mo_500747.A1 (AlgebraicClosure ℚ))
    (OMA.P_mo_500747.A1 (AlgebraicClosure ℚ)) (OMA.P_mo_500747.smoothVar _)
    (OMA.P_mo_500747.smoothVar _) (OMA.P_mo_500747.phi _) (OMA.P_mo_500747.phi_nat _)
  exact OMA.P_mo_500747.key _ f hf
