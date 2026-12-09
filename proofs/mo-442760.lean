import OMAStatements.S_mo_442760

open IsLocalRing Polynomial Function Set
open scoped NNReal

namespace OMA.S_mo_442760

variable (p : ℕ) [Fact p.Prime]

private noncomputable abbrev O := PadicComplexInt p

private abbrev k := ResidueField (O p)

private theorem valuation_eq_norm (x : ℂ_[p]) : ((Valued.v x : ℝ≥0) : ℝ) = ‖x‖ := by
  rw [PadicComplex.norm_eq_norm p x, Valued.v.norm_def, PadicComplex.RankOne.hom_eq_embedding,
    Valuation.embedding_restrict]

private theorem mem_int_iff (x : ℂ_[p]) : x ∈ O p ↔ ‖x‖ ≤ 1 := by
  change (Valued.v x : ℝ≥0) ≤ 1 ↔ ‖x‖ ≤ 1
  rw [← NNReal.coe_le_coe, NNReal.coe_one, valuation_eq_norm]

private theorem residue_eq_zero_iff_norm (x : O p) : residue (O p) x = 0 ↔ ‖(x : ℂ_[p])‖ < 1 := by
  have h := Valuation.mem_maximalIdeal_iff (v := (PadicComplex.valued p).v) (a := x)
  change x ∈ maximalIdeal (O p) ↔ (Valued.v (x : ℂ_[p]) : ℝ≥0) < 1 at h
  rw [residue_eq_zero_iff, h, ← NNReal.coe_lt_coe, NNReal.coe_one, valuation_eq_norm]

private noncomputable def intMap : ℤ_[p] →+* O p :=
  ((algebraMap ℚ_[p] ℂ_[p]).comp PadicInt.Coe.ringHom).codRestrict (O p).toSubring fun x =>
    (mem_int_iff p _).mpr <| by
      change ‖((x : ℚ_[p]) : ℂ_[p])‖ ≤ 1
      rw [PadicComplex.norm_extends']
      exact PadicInt.norm_le_one x

private theorem intMap_coeff (x : ℤ_[p]) : (intMap p x : ℂ_[p]) = (x : ℚ_[p]) := rfl

private local instance : IsLocalHom (intMap p) := by
  constructor
  intro x hx
  apply PadicInt.isUnit_iff.mpr
  have hn := (PadicComplexInt.integers p).isUnit_iff_valuation_eq_one.mp hx
  have hnorm := congrArg (fun u : ℝ≥0 => (u : ℝ)) hn
  rw [NNReal.coe_one, valuation_eq_norm] at hnorm
  change ‖(intMap p x : ℂ_[p])‖ = 1 at hnorm
  rw [intMap_coeff, PadicComplex.norm_extends'] at hnorm
  exact hnorm

private noncomputable def primeFieldMap : ZMod p →+* k p :=
  (ResidueField.map (intMap p)).comp (PadicInt.residueField (p := p)).symm.toRingHom

private noncomputable local instance : Algebra (ZMod p) (k p) := (primeFieldMap p).toAlgebra

private theorem residue_base (x : ℤ_[p]) :
    algebraMap (ZMod p) (k p) (PadicInt.residueField (residue ℤ_[p] x)) = residue (O p) (intMap p x) := by
  change ResidueField.map (intMap p) ((PadicInt.residueField (p := p)).symm
    (PadicInt.residueField (residue ℤ_[p] x))) = _
  rw [RingEquiv.symm_apply_apply]
  rfl

private theorem approximate (x : O p) :
    ∃ y : PadicAlgCl p, ∃ hy : (y : ℂ_[p]) ∈ O p,
      residue (O p) (⟨(y : ℂ_[p]), hy⟩ : O p) = residue (O p) x := by
  have hd : DenseRange ((↑) : PadicAlgCl p → ℂ_[p]) := UniformSpace.Completion.denseRange_coe
  obtain ⟨y, hy⟩ := hd.exists_dist_lt (x : ℂ_[p]) zero_lt_one
  have hy' : ‖(y : ℂ_[p]) - (x : ℂ_[p])‖ < 1 := by
    rw [dist_comm, dist_eq_norm] at hy
    exact hy
  have hxnorm : ‖(x : ℂ_[p])‖ ≤ 1 := (mem_int_iff p _).mp x.property
  have hynorm : ‖(y : ℂ_[p])‖ ≤ 1 := by
    calc
      ‖(y : ℂ_[p])‖ = ‖((y : ℂ_[p]) - (x : ℂ_[p])) + (x : ℂ_[p])‖ := by rw [sub_add_cancel]
      _ ≤ max ‖(y : ℂ_[p]) - (x : ℂ_[p])‖ ‖(x : ℂ_[p])‖ := PadicComplex.isNonarchimedean p _ _
      _ ≤ 1 := max_le hy'.le hxnorm
  let z : O p := ⟨(y : ℂ_[p]), (mem_int_iff p _).mpr hynorm⟩
  refine ⟨y, z.property, ?_⟩
  change residue (O p) z = residue (O p) x
  apply sub_eq_zero.mp
  rw [← map_sub, residue_eq_zero_iff_norm]
  exact hy'

private theorem minimal_polynomial_lifts (y : PadicAlgCl p) (hy : (y : ℂ_[p]) ∈ O p) :
    ∃ P : ℤ_[p][X], P.Monic ∧ P.map PadicInt.Coe.ringHom = minpoly ℚ_[p] y := by
  have hynorm := (mem_int_iff p _).mp hy
  rw [PadicComplex.norm_extends] at hynorm
  have hm : (minpoly ℚ_[p] y).Monic := minpoly.monic (Algebra.IsAlgebraic.isAlgebraic y).isIntegral
  have hv : spectralValue (minpoly ℚ_[p] y) ≤ 1 := hynorm
  have hc := (spectralValue_le_one_iff hm).mp hv
  have hl : minpoly ℚ_[p] y ∈ lifts (PadicInt.Coe.ringHom (p := p)) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    exact ⟨⟨(minpoly ℚ_[p] y).coeff n, hc n⟩, rfl⟩
  obtain ⟨P, hP, _, hmP⟩ := lifts_and_degree_eq_and_monic hl hm
  exact ⟨P, hmP, hP⟩

private theorem lifted_polynomial_root (y : PadicAlgCl p) (hy : (y : ℂ_[p]) ∈ O p)
    (P : ℤ_[p][X]) (hP : P.map PadicInt.Coe.ringHom = minpoly ℚ_[p] y) :
    (P.map (intMap p)).eval ⟨(y : ℂ_[p]), hy⟩ = 0 := by
  apply IsFractionRing.injective (O p) ℂ_[p]
  rw [map_zero, ← eval_map_apply, map_map]
  have he : (algebraMap (O p) ℂ_[p]).comp (intMap p) =
      (algebraMap ℚ_[p] ℂ_[p]).comp PadicInt.Coe.ringHom := rfl
  rw [he, ← map_map, hP, IsScalarTower.algebraMap_eq ℚ_[p] (PadicAlgCl p) ℂ_[p], ← map_map]
  change (((minpoly ℚ_[p] y).map (algebraMap ℚ_[p] (PadicAlgCl p))).map
    (algebraMap (PadicAlgCl p) ℂ_[p])).eval (algebraMap (PadicAlgCl p) ℂ_[p] y) = 0
  rw [eval_map_apply, eval_map, ← aeval_def, minpoly.aeval, map_zero]

private theorem residue_isAlgebraic : Algebra.IsAlgebraic (ZMod p) (k p) := by
  constructor
  intro t
  obtain ⟨x, rfl⟩ := residue_surjective (R := O p) t
  obtain ⟨y, hy, hyx⟩ := approximate p x
  obtain ⟨P, hmon, hP⟩ := minimal_polynomial_lifts p y hy
  have hroot := lifted_polynomial_root p y hy P hP
  let f := (PadicInt.residueField (p := p)).toRingHom.comp (residue ℤ_[p])
  refine ⟨P.map f, (hmon.map f).ne_zero, ?_⟩
  have hcomp : (algebraMap (ZMod p) (k p)).comp f = (residue (O p)).comp (intMap p) :=
    RingHom.ext (residue_base p)
  rw [aeval_def, eval₂_map, hcomp, ← eval_map, ← map_map, ← hyx, eval_map_apply, hroot, map_zero]

private theorem residue_isAlgClosed : IsAlgClosed (k p) := by
  apply IsAlgClosed.of_exists_root
  intro P hm hi
  have hl : P ∈ lifts (residue (O p)) := mem_lifts_of_surjective residue_surjective P
  obtain ⟨Q, hQ, hd, hmon⟩ := lifts_and_degree_eq_and_monic hl hm
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root (Q.map (algebraMap (O p) ℂ_[p]))
    (by rw [hmon.degree_map, hd]; exact degree_ne_of_natDegree_ne hi.natDegree_pos.ne')
  have hint : IsIntegral (O p) y := ⟨Q, hmon, by simpa [IsRoot, eval_map, aeval_def] using hy⟩
  obtain ⟨x, rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hint
  have hroot : Q.eval x = 0 := by
    apply IsFractionRing.injective (O p) ℂ_[p]
    simpa only [IsRoot, eval_map_apply, map_zero] using hy
  exact ⟨residue (O p) x, by rw [← hQ, eval_map_apply, hroot, map_zero]⟩

end OMA.S_mo_442760

open OMA.S_mo_442760

theorem OMA.solution : type_of% @OMA.S_mo_442760.main := by
  intro p hp
  letI : Algebra (ZMod p) (k p) := (primeFieldMap p).toAlgebra
  letI := residue_isAlgClosed p
  letI := residue_isAlgebraic p
  letI : IsAlgClosure (ZMod p) (k p) := ⟨inferInstance, inferInstance⟩
  exact ⟨(IsAlgClosure.equiv (ZMod p) (k p) (AlgebraicClosure (ZMod p))).toRingEquiv⟩
