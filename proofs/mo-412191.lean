import OMAStatements.S_mo_412191

open OMA.S_mo_412191
open AlgebraicGeometry CategoryTheory

namespace OMA.P_mo_412191

universe u

abbrev K := ULift.{u} ℝ
noncomputable def upRealHom : K.{u} →+* ℂ := Complex.ofRealHom.comp ULift.ringEquiv.toRingHom

instance : NeZero (2 : K.{u}) := ⟨by
  intro h
  have hh : upRealHom.{u} 2 = upRealHom.{u} 0 := congrArg upRealHom.{u} h
  rw [map_ofNat, map_zero] at hh
  exact two_ne_zero hh⟩

abbrev P := MatrixCoordinates K.{u} 2
noncomputable abbrev D : P.{u} := (coordinateMatrix K.{u} 2).det
abbrev L := GeneralLinearCoordinateRing K.{u} 2
noncomputable abbrev Q := quotientCoordinateRing K.{u} 2
noncomputable abbrev A := universalInvertibleMatrix K.{u} 2

lemma det_ne : D.{u} ≠ 0 := by
  intro h
  have he := congrArg (MvPolynomial.eval (fun ij : Fin 2 × Fin 2 => if ij.1 = ij.2 then (1 : K.{u}) else 0)) h
  simp [D, Matrix.det_fin_two, coordinateMatrix] at he

noncomputable def gram : Q.{u} :=
  ⟨(A.{u} * (A.{u}).transpose) 0 0, Algebra.subset_adjoin (Or.inl ⟨(0,0), rfl⟩)⟩

lemma exists_eval (b : L.{u}) (hb : b ≠ 0) :
    ∃ (z : Fin 2 × Fin 2 → ℂ) (e : L.{u} →+* ℂ),
      (∀ j, (z j).re = 0) ∧
      (∀ i j, e (A.{u} i j) = z (i,j)) ∧
      e b ≠ 0 ∧
      (∀ q : Q.{u}, (e q.val).im = 0) := by
  classical
  obtain ⟨n, p, hp⟩ := IsLocalization.Away.surj D.{u} b
  have hp0 : p ≠ 0 := by
    intro h
    rw [h, map_zero] at hp
    have hu := IsLocalization.Away.algebraMap_isUnit (S := L.{u}) D.{u}
    exact hb ((hu.pow n).mul_right_cancel (by simpa using hp))
  have hnonzero : MvPolynomial.map upRealHom.{u} (p * D.{u}) ≠ 0 := by
    intro h
    apply mul_ne_zero hp0 det_ne.{u}
    apply MvPolynomial.map_injective upRealHom.{u} (upRealHom.{u}).injective
    simpa using h
  let T : Set ℂ := Set.range (fun r : ℝ => (r : ℂ) * Complex.I)
  have hT : T.Infinite := Set.infinite_range_of_injective (fun x y h => Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero h))
  obtain ⟨z, hz, hval⟩ : ∃ z : Fin 2 × Fin 2 → ℂ, z ∈ Set.pi Set.univ (fun _ => T) ∧
      MvPolynomial.eval z (MvPolynomial.map upRealHom.{u} (p * D.{u})) ≠ 0 := by
    by_contra! h
    apply hnonzero
    apply MvPolynomial.funext_set (fun _ => T) (fun _ => hT)
    simpa using h
  have hzre (j : Fin 2 × Fin 2) : (z j).re = 0 := by
    obtain ⟨r, hr⟩ := hz j (Set.mem_univ _)
    rw [← hr]
    simp [Complex.mul_re]
  let f : P.{u} →+* ℂ := MvPolynomial.eval₂Hom upRealHom.{u} z
  have hf : f (p * D.{u}) ≠ 0 := by
    change MvPolynomial.eval₂ upRealHom.{u} z (p * D.{u}) ≠ 0
    rw [MvPolynomial.eval₂_eq_eval_map]
    exact hval
  have hfd : f D.{u} ≠ 0 := by
    intro h
    exact hf (by simp [h])
  have hfp : f p ≠ 0 := by
    intro h
    exact hf (by simp [h])
  let e : L.{u} →+* ℂ := IsLocalization.Away.lift D.{u} (isUnit_iff_ne_zero.mpr hfd)
  have he (q : P.{u}) : e (algebraMap P.{u} L.{u} q) = f q := IsLocalization.Away.lift_eq _ _ _
  have heA (i j : Fin 2) : e (A.{u} i j) = z (i,j) := by
    change e (algebraMap P.{u} L.{u} (MvPolynomial.X (i,j))) = _
    rw [he]
    simp [f]
  have heb : e b ≠ 0 := by
    intro h
    have hh := congrArg e hp
    simp [h, map_pow, he] at hh
    exact hfp hh.symm
  have hdet : (e (A.{u}).det).im = 0 := by
    simp [Matrix.det_fin_two, heA, Complex.mul_im, hzre]
  have hdet' : e (algebraMap P.{u} L.{u} D.{u}) = e (A.{u}).det := by
    congr 1
    exact (algebraMap P.{u} L.{u}).map_det (coordinateMatrix K.{u} 2)
  refine ⟨z, e, hzre, heA, heb, ?_⟩
  intro q
  apply Algebra.adjoin_induction (p := fun x _ => (e x).im = 0) ?_ ?_ ?_ ?_ q.property
  · intro x hx
    rcases hx with ⟨⟨i,j⟩, rfl⟩ | hx
    · simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, heA, Complex.mul_im, hzre]
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact hdet
      · have hm := congrArg e (IsLocalization.Away.mul_invSelf (S := L.{u}) D.{u})
        simp only [map_mul, map_one] at hm
        have hi : e (IsLocalization.Away.invSelf (S := L.{u}) D.{u}) = (e (algebraMap P.{u} L.{u} D.{u}))⁻¹ := eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact hm)
        rw [hi, hdet']
        simp [Complex.inv_im, hdet]
  · intro r
    rw [IsScalarTower.algebraMap_eq K.{u} P.{u} L.{u}]
    rw [RingHom.comp_apply, he]
    change (MvPolynomial.eval₂ upRealHom.{u} z (MvPolynomial.C r)).im = 0
    simp [upRealHom]
  · intro x y hx hy hx' hy'
    simp [hx', hy']
  · intro x y hx hy hx' hy'
    simp [Complex.mul_im, hx', hy']

set_option maxHeartbeats 2000000 in
lemma noSection : ¬ (∃ s : (specialOrthogonalQuotient K.{u} 2).RationalMap (generalLinearVariety K.{u} 2),
    s.compHom (quotientProjection K.{u} 2) = Scheme.RationalMap.id (specialOrthogonalQuotient K.{u} 2)) := by
  classical
  rintro ⟨s, hs⟩
  letI : IsDomain L.{u} := Localization.Away.isDomain det_ne.{u}
  letI : IsDomain Q.{u} := inferInstance
  letI : IsIntegral (specialOrthogonalQuotient K.{u} 2) := by
    unfold specialOrthogonalQuotient
    infer_instance
  let X := Spec (CommRingCat.of Q.{u})
  let F := X.functionField
  letI : Field F := by
    change Field (Spec (CommRingCat.of Q.{u})).functionField
    infer_instance
  letI : Algebra Q.{u} F := (StructureSheaf.toStalk Q.{u} (genericPoint X)).hom.toAlgebra
  letI : IsFractionRing Q.{u} F := by
    exact functionField_isFractionRing_of_affine (CommRingCat.of Q.{u})
  obtain ⟨t, rfl⟩ := s.exists_rep
  have hc := congrArg Scheme.RationalMap.fromFunctionField hs
  simp only [← Scheme.RationalMap.compHom_toRationalMap, Scheme.RationalMap.id,
    Scheme.RationalMap.fromFunctionField_toRationalMap, Scheme.PartialMap.fromFunctionField,
    Scheme.PartialMap.fromSpecStalkOfMem_compHom, Scheme.PartialMap.id,
    Scheme.PartialMap.fromSpecStalkOfMem_toPartialMap, Category.comp_id] at hc
  change _ = X.fromSpecStalk (genericPoint X) at hc
  rw [Spec.fromSpecStalk_eq'] at hc
  let f : Spec F ⟶ Spec (CommRingCat.of L.{u}) := t.fromFunctionField
  let g : CommRingCat.of Q.{u} ⟶ CommRingCat.of L.{u} := CommRingCat.ofHom (Q.{u}).val.toRingHom
  let r' : CommRingCat.of L.{u} ⟶ F := Spec.preimage f
  have hr : g ≫ r' = StructureSheaf.toStalk Q.{u} (genericPoint X) := by
    apply Spec.map_injective
    rw [Spec.map_comp g r', show Spec.map r' = f from Spec.map_preimage f]
    exact hc
  let r : L.{u} →+* F := r'.hom
  have retract (q : Q.{u}) : r q.val = algebraMap Q.{u} F q := by
    exact congrArg (fun f : CommRingCat.of Q.{u} ⟶ F => f q) hr
  have hg : r (A.{u} 0 0) * r (A.{u} 0 0) + r (A.{u} 0 1) * r (A.{u} 0 1) =
      algebraMap Q.{u} F gram.{u} := by
    rw [← retract gram.{u}]
    simp [gram, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply]
  obtain ⟨a, c, b, ha, hc'⟩ := IsLocalization.surj₂ (nonZeroDivisors Q.{u}) F (r (A.{u} 0 0)) (r (A.{u} 0 1))
  have hq : a*a + c*c = gram.{u} * (b : Q.{u}) * (b : Q.{u}) := by
    apply IsFractionRing.injective Q.{u} F
    simp only [map_add, map_mul, ← ha, ← hc']
    linear_combination (algebraMap Q.{u} F (b : Q.{u}))^2 * hg
  have hb : (b : Q.{u}).val ≠ 0 := by
    intro h
    exact nonZeroDivisors.coe_ne_zero b (Subtype.ext h)
  obtain ⟨z, e, hz, he, hb', hreal⟩ := exists_eval.{u} (b : Q.{u}).val hb
  have hh := congrArg (fun q : Q.{u} => e q.val) hq
  change e (a.val * a.val + c.val * c.val) = e ((gram.{u}).val * (b : Q.{u}).val * (b : Q.{u}).val) at hh
  simp only [map_add, map_mul] at hh
  have hgram : e (gram.{u}).val = z (0,0) * z (0,0) + z (0,1) * z (0,1) := by
    simp [gram, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, he]
  have hneg : (e (gram.{u}).val).re ≤ 0 := by
    rw [hgram]
    simp only [Complex.add_re, Complex.mul_re, hz, zero_mul, zero_sub]
    nlinarith [sq_nonneg (z (0,0)).im, sq_nonneg (z (0,1)).im]
  have hstrict : (e (gram.{u}).val).re < 0 := by
    by_contra! h
    have h0 : (e (gram.{u}).val).re = 0 := le_antisymm hneg h
    rw [hgram] at h0
    simp only [Complex.add_re, Complex.mul_re, hz, zero_mul, zero_sub] at h0
    have hz0 : z (0,0) = 0 := by
      apply Complex.ext (by simp [hz])
      simp only [Complex.zero_im]
      nlinarith [sq_nonneg (z (0,1)).im]
    have hz1 : z (0,1) = 0 := by
      apply Complex.ext (by simp [hz])
      simp only [Complex.zero_im]
      nlinarith [sq_nonneg (z (0,0)).im]
    have hdetu : IsUnit (A.{u}).det := by
      have hd : algebraMap P.{u} L.{u} D.{u} = (A.{u}).det :=
        (algebraMap P.{u} L.{u}).map_det (coordinateMatrix K.{u} 2)
      rw [← hd]
      exact IsLocalization.Away.algebraMap_isUnit D.{u}
    have hn := isUnit_iff_ne_zero.mp (hdetu.map e)
    exact hn (by simp [Matrix.det_fin_two, he, hz0, hz1])
  have hbr : (e (b : Q.{u}).val).re ≠ 0 := by
    intro h
    exact hb' (Complex.ext h (hreal _))
  have hh' := congrArg Complex.re hh
  simp only [Complex.add_re, Complex.mul_re, hreal, zero_mul, sub_zero] at hh'
  nlinarith [sq_nonneg (e a.val).re, sq_nonneg (e c.val).re,
    mul_neg_of_neg_of_pos hstrict (sq_pos_of_ne_zero hbr)]

end OMA.P_mo_412191

open OMA.P_mo_412191

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_412191.main) := by
  intro H
  exact noSection (H (ULift ℝ) 2)
