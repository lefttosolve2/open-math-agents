import OMAStatements.S_mo_335355

open TrivSqZeroExt OMA.S_mo_335355
open scoped DualNumber WeierstrassCurve.Projective

private lemma tvInj {R : Type*} [CommRing R] (W : WeierstrassCurve R) : Function.Injective (tangentVector W) := fun a b hab => by
  obtain ⟨u, hu⟩ := Quotient.exact (congrArg (fun p : Lie W => p.val.val) hab : (⟦![inr a, 1, 0]⟧ : WeierstrassCurve.Projective.PointClass R[ε]) = ⟦![inr b, 1, 0]⟧)
  have hY := congrFun hu 1
  change (u : R[ε]) * 1 = 1 at hY
  rw [mul_one] at hY
  have hX := congrFun hu 0
  change (u : R[ε]) * inr b = inr a at hX
  rw [hY, one_mul] at hX
  exact (congrArg snd hX).symm

private lemma tvSurj {R : Type*} [CommRing R] (W : WeierstrassCurve R) : Function.Surjective (tangentVector W) := fun p => by
  obtain ⟨P, hP, hEq, _⟩ := p.val.property
  obtain ⟨u, hu⟩ := Quotient.exact <| (congrArg (mapPointClass (fstHom R R R).toRingHom) hP).trans (congrArg (fun q : CurvePoint W => q.val) p.property)
  have hX := congrFun hu 0
  change (u : R) * 0 = (P 0).fst at hX
  rw [mul_zero] at hX
  have hY := congrFun hu 1
  change (u : R) * 1 = (P 1).fst at hY
  rw [mul_one] at hY
  have hZ := congrFun hu 2
  change (u : R) * 0 = (P 2).fst at hZ
  rw [mul_zero] at hZ
  have hyU : IsUnit (P 1) := TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (hY ▸ u.isUnit)
  let v : R[ε]ˣ := hyU.unit
  let Q : Fin 3 → R[ε] := (↑v⁻¹ : R[ε]) • P
  have hQy : Q 1 = 1 := by change (↑v⁻¹ : R[ε]) * P 1 = 1; rw [← hyU.unit_spec]; exact Units.inv_mul v
  let a := (Q 0).snd
  let b := (Q 2).snd
  have hQx : Q 0 = inr a := TrivSqZeroExt.ext (by change (↑v⁻¹ : R[ε]).fst * (P 0).fst = 0; rw [← hX, mul_zero]) rfl
  have hQz : Q 2 = inr b := TrivSqZeroExt.ext (by change (↑v⁻¹ : R[ε]).fst * (P 2).fst = 0; rw [← hZ, mul_zero]) rfl
  have hQeq : (dualCurve W).toProjective.Equation Q := (WeierstrassCurve.Projective.equation_smul P v⁻¹.isUnit).mpr hEq
  rw [WeierstrassCurve.Projective.equation_iff] at hQeq
  have hz : (inr b : R[ε]) = 0 := by simpa [hQx, hQy, hQz, pow_succ, mul_assoc, TrivSqZeroExt.inr_mul_inr] using hQeq
  have hvec : Q = ![inr a, 1, 0] := by funext i; fin_cases i <;> [exact hQx; exact hQy; exact hQz.trans hz]
  refine ⟨a, Subtype.ext (Subtype.ext ?_)⟩
  change (⟦![inr a, 1, 0]⟧ : WeierstrassCurve.Projective.PointClass R[ε]) = p.val.val
  rw [← hvec]; exact (WeierstrassCurve.Projective.smul_eq P v⁻¹.isUnit).trans hP

private lemma scPt {R : Type*} [CommRing R] (W : WeierstrassCurve R) (r a : R) :
    scalePoint W r (tangentVector W a).val = (tangentVector W (r * a)).val := by
  apply Subtype.ext
  let f := TrivSqZeroExt.map (r • (LinearMap.id : R →ₗ[R] R))
  have hf : f.toRingHom (inr a) = (inr (r * a) : R[ε]) := by
    change TrivSqZeroExt.map (r • (LinearMap.id : R →ₗ[R] R)) (inr a) = _
    simp only [TrivSqZeroExt.map_inr, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
  change (⟦f.toRingHom ∘ ![inr a, 1, 0]⟧ : WeierstrassCurve.Projective.PointClass R[ε]) = ⟦![inr (r * a), 1, 0]⟧
  rw [WeierstrassCurve.Projective.comp_fin3, hf, map_one, map_zero]

private lemma actsIff {R : Type*} [CommRing R] (W : WeierstrassCurve R) (f : PointedAction W) (r : R) :
    ActsByScalar f r ↔ f.onLie (tangentVector W 1) = tangentVector W r := by
  refine ⟨fun h => Subtype.ext <| by simpa only [scPt, mul_one] using h (tangentVector W 1), fun h p => ?_⟩
  obtain ⟨a, rfl⟩ := tvSurj W p
  change f.onDual (tangentVector W a).val = scalePoint W r (tangentVector W a).val
  calc f.onDual (tangentVector W a).val = scalePoint W a (f.onLie (tangentVector W 1)).val := by
        rw [← show scalePoint W a (tangentVector W 1).val = (tangentVector W a).val by rw [scPt, mul_one]]; exact f.commutesScaling _ _
    _ = (tangentVector W (a * r)).val := by rw [h, scPt]
    _ = scalePoint W r (tangentVector W a).val := by rw [scPt, mul_comm]

theorem OMA.solution : type_of% @OMA.S_mo_335355.main := by
  constructor
  · intro R _ W
    refine ⟨⟨tvInj W, tvSurj W⟩, fun f => ?_⟩
    obtain ⟨r, hr⟩ := tvSurj W (f.onLie (tangentVector W 1))
    exact ⟨r, (actsIff W f r).mpr hr.symm, fun s hs => tvInj W (((actsIff W f s).mp hs).symm.trans hr.symm)⟩
  · intro A _ μ _ n hn E hE E₁ Eₙ Endₙ Sₙ action normalized δ deltaTilde
    ext φ
    change (∃ h : φ ∈ Sₙ, ActsByScalar (normalized ⟨φ, h⟩) _ ∧ ActsByScalar (action ⟨φ, h⟩) _) ↔ _
    simp only [actsIff]; rfl
