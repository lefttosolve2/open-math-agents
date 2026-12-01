import OMAStatements.S_mo_75442

namespace NisnevichCounterexample

open AlgebraicGeometry CategoryTheory OMA.S_mo_75442

lemma topology_le : nisnevichTopology ≤ Scheme.fppfTopology := by
  apply Precoverage.toGrothendieck_mono
  have h₁ : nisnevichPrecoverage ≤ Scheme.etalePrecoverage := by
    intro X S h
    exact h.1
  refine h₁.trans ?_
  exact Scheme.precoverage_mono (fun _ _ f (hf : Etale f) => ⟨inferInstance, inferInstance⟩)

abbrev Dual := TrivSqZeroExt ℚ ℚ

def project : Dual →+* Dual :=
  (TrivSqZeroExt.inlHom ℚ ℚ).comp (TrivSqZeroExt.fstHom ℚ ℚ ℚ).toRingHom

lemma project_ne : CommRingCat.ofHom project ≠ 𝟙 (CommRingCat.of Dual) := by
  intro h
  have he := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h) (TrivSqZeroExt.inr (R := ℚ) 1)
  have hs := congrArg TrivSqZeroExt.snd he
  change (0 : ℚ) = 1 at hs
  exact zero_ne_one hs

lemma project_comp_field (K : Type) [Field K] (f : Dual →+* K) :
    f.comp project = f := by
  have hnil (r : ℚ) : f (TrivSqZeroExt.inr (R := ℚ) r) = 0 := by
    apply eq_zero_of_mul_self_eq_zero
    rw [← map_mul, TrivSqZeroExt.inr_mul_inr, map_zero]
  apply RingHom.ext
  intro a
  change f (TrivSqZeroExt.inl a.fst) = f a
  conv_rhs => rw [← a.inl_fst_add_inr_snd_eq]
  rw [map_add, hnil, add_zero]

lemma agree_residue (x : Spec (CommRingCat.of Dual)) :
    (Spec (CommRingCat.of Dual)).fromSpecResidueField x ≫ Spec.map (CommRingCat.ofHom project) =
      (Spec (CommRingCat.of Dual)).fromSpecResidueField x ≫ 𝟙 _ := by
  rw [Category.comp_id, ← Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField]
  rw [Category.assoc, ← Spec.map_comp]
  congr 2
  have : x.asIdeal.IsPrime := x.isPrime
  apply CommRingCat.hom_ext
  exact project_comp_field _ (algebraMap Dual x.asIdeal.ResidueField)

end NisnevichCounterexample

open AlgebraicGeometry CategoryTheory OMA.S_mo_75442 NisnevichCounterexample in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_75442.main) := by
  intro h
  let X := Spec (CommRingCat.of Dual)
  have hs : Presieve.IsSheaf nisnevichTopology (yoneda.obj X) :=
    Presieve.isSheaf_of_le _ topology_le
      (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable (J := Scheme.fppfTopology) _)
  have he : Spec.map (CommRingCat.ofHom project) = 𝟙 X :=
    h (yoneda.obj X) hs X (funext agree_residue)
  apply project_ne
  rw [← Spec.map_inj, Spec.map_id]
  exact he
