import OMAStatements.S_mo_350783

namespace OMA.S_mo_350783

universe u
open scoped TensorProduct

namespace DilatationPoint

variable {A : Type*} [CommRing A] {t : A}

theorem ext {x y : DilatationPoint t} (h : x.coord = y.coord) : x = y :=
  coordEmbedding.injective h

theorem transport_unit {s : A} (h : t = s) (x : DilatationPoint t) :
    (h ▸ x : DilatationPoint s).unit = x.unit := by
  cases h
  rfl

theorem transport_coord {s : A} (h : t = s) (x : DilatationPoint t) :
    (h ▸ x : DilatationPoint s).coord = x.coord := by
  cases h
  rfl

noncomputable def genericEquiv (tunit : Aˣ) :
    DilatationPoint (tunit : A) ≃* Aˣ where
  toFun x := x.unit
  invFun u := ⟨((u : A) - 1) * (↑(tunit⁻¹) : A), u, by
    rw [← mul_left_comm]
    have h : (tunit : A) * (↑(tunit⁻¹) : A) = 1 := tunit.val_inv
    rw [h, mul_one, add_sub_cancel]⟩
  left_inv x := by
    apply ext
    change ((x.unit : A) - 1) * (↑(tunit⁻¹) : A) = x.coord
    have h : (tunit : A) * (↑(tunit⁻¹) : A) = 1 := tunit.val_inv
    rw [x.unit_eq, add_sub_cancel_left, mul_right_comm, h, one_mul]
  right_inv _ := rfl
  map_mul' _ _ := rfl

def specialEquiv : DilatationPoint (0 : A) ≃* Multiplicative A where
  toFun x := Multiplicative.ofAdd x.coord
  invFun x := ⟨x.toAdd, 1, by simp⟩
  left_inv x := ext rfl
  right_inv _ := rfl
  map_mul' x y := by
    change Multiplicative.ofAdd (x.coord + y.coord + 0 * x.coord * y.coord) =
      Multiplicative.ofAdd (x.coord + y.coord)
    simp

theorem no_special_iso (k : Type*) [CommRing k] [IsDomain k] (hchar : (1 : k) + 1 = 0) :
    ¬ Nonempty (DilatationPoint (0 : k) ≃* kˣ) := by
  rintro ⟨e⟩
  let a : DilatationPoint (0 : k) := ⟨1, 1, by simp⟩
  have ha_ne : a ≠ 1 := by
    intro h
    have h' := congrArg DilatationPoint.coord h
    exact one_ne_zero h'
  have ha_sq : a * a = 1 := by
    apply ext
    change (1 : k) + 1 + 0 * 1 * 1 = 0
    simp [hchar]
  have hsq : e a * e a = 1 := by rw [← map_mul, ha_sq, map_one]
  have hsq' : (↑(e a) : k) * (↑(e a) : k) = 1 :=
    congrArg (fun v : kˣ => (v : k)) hsq
  have hsquare : ((↑(e a) : k) - 1) ^ 2 = 0 := by
    linear_combination hsq' + (1 - (↑(e a) : k)) * hchar
  have hval : (↑(e a) : k) = 1 := sub_eq_zero.mp (by simpa [pow_two] using hsquare)
  apply ha_ne
  apply e.injective
  rw [map_one]
  exact Units.ext hval

end DilatationPoint

section Representability

variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R B]

theorem modelSmooth (t : R) : Algebra.Smooth R (ModelRing t) := by
  let : Algebra.Smooth R (MvPolynomial Unit R) :=
    ⟨inferInstance, inferInstance⟩
  let : Algebra.Smooth R (Polynomial R) :=
    Algebra.Smooth.of_equiv (MvPolynomial.uniqueAlgEquiv R Unit)
  let : Algebra.Smooth (Polynomial R) (ModelRing t) :=
    Algebra.Smooth.of_isLocalization_Away (denominator t)
  exact Algebra.Smooth.comp R (Polynomial R) (ModelRing t)

theorem modelFlat (t : R) : Module.Flat R (ModelRing t) := by
  infer_instance

private noncomputable def evalPoint {t : R}
    (x : DilatationPoint (algebraMap R A t)) : ModelRing t →ₐ[R] A :=
  IsLocalization.Away.liftAlgHom (denominator t) (f := Polynomial.aeval x.coord) (by
    simp [denominator, ← x.unit_eq])

private theorem pointHom_ext {t : R} {f g : ModelRing t →ₐ[R] A}
    (h : f (coordinate t) = g (coordinate t)) : f = g := by
  apply AlgHom.coe_ringHom_injective
  apply IsLocalization.ringHom_ext (Submonoid.powers (denominator t))
  let a : Polynomial R →ₐ[R] ModelRing t := IsScalarTower.toAlgHom R (Polynomial R) (ModelRing t)
  have hg : f.comp a = g.comp a := Polynomial.algHom_ext (by exact h)
  exact congrArg AlgHom.toRingHom hg

noncomputable def pointsRepresented (t : R) :
    (ModelRing t →ₐ[R] A) ≃ DilatationPoint (algebraMap R A t) where
  toFun := toPoint
  invFun := evalPoint
  left_inv f := by
    apply pointHom_ext
    simp [evalPoint, coordinate, toPoint]
  right_inv a := by
    apply DilatationPoint.ext
    simp [evalPoint, coordinate, toPoint]

/-- Naturality of the points of the principal open with their given group law. -/
theorem points_natural {t : R} (f : ModelRing t →ₐ[R] A) (g : A →ₐ[R] B) :
    toPoint (g.comp f) =
      (show DilatationPoint (algebraMap R B t) from
        g.commutes t ▸ DilatationPoint.map g.toRingHom (toPoint f)) := by
  apply DilatationPoint.ext
  rw [DilatationPoint.transport_coord]
  rfl

end Representability

section RankOneLattice

variable {A B : Type*} [CommRing A] [CommRing B]

theorem scalarAut_natural (r : A →+* B) (u : Aˣ) (a : A) :
    scalarAut (Units.map r u) (r a) = r (scalarAut u a) := by
  change r (u : A) * r a = r ((u : A) * a)
  exact (map_mul r _ _).symm

/-- The lattice is the standard rank-one lattice `R`; these are its base-change coordinates. -/
noncomputable def latticeCoords (R A : Type*) [CommRing R] [CommRing A] [Algebra R A] :
    (A ⊗[R] R) ≃ₗ[A] A := TensorProduct.AlgebraTensorModule.rid R A A

theorem latticeCoords_tmul (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]
    (a : A) (r : R) : latticeCoords R A (a ⊗ₜ[R] r) = algebraMap R A r * a := by
  simp [latticeCoords, Algebra.smul_def]

end RankOneLattice

section Padic

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

theorem allIntegralUnits : Function.Surjective (DilatationPoint.toUnits (2 : ℤ_[2])) := by
  intro u
  have hn : PadicInt.toZMod (u : ℤ_[2]) ≠ (0 : ZMod 2) :=
    ((u.isUnit.map PadicInt.toZMod).ne_zero)
  have hu : PadicInt.toZMod (u : ℤ_[2]) = (1 : ZMod 2) := by
    generalize PadicInt.toZMod (u : ℤ_[2]) = z at hn ⊢
    fin_cases z
    · exact (hn rfl).elim
    · rfl
  have hk : (u : ℤ_[2]) - 1 ∈ RingHom.ker (PadicInt.toZMod (p := 2)) := by
    rw [RingHom.mem_ker, map_sub, map_one, hu, sub_self]
  rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hk
  rcases hk with ⟨a, ha⟩
  exact ⟨⟨a, u, by linear_combination ha⟩, rfl⟩

theorem latticeImage : latticeImageMap.range = fieldUnits.range := by
  ext u
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨scalarAut.symm v, rfl⟩
  · rintro ⟨v, rfl⟩
    refine ⟨scalarAut v, ?_⟩
    change fieldUnits (scalarAut.symm (scalarAut v)) = fieldUnits v
    rw [MulEquiv.symm_apply_apply]

theorem memFieldUnits (u : ℚ_[2]ˣ) :
    u ∈ fieldUnits.range ↔ ‖(u : ℚ_[2])‖ = 1 := by
  constructor
  · rintro ⟨v, rfl⟩
    exact PadicInt.norm_units v
  · intro hu
    let v : ℤ_[2] := ⟨(u : ℚ_[2]), hu.le⟩
    have hv : IsUnit v := PadicInt.isUnit_iff.mpr hu
    refine ⟨hv.unit, Units.ext ?_⟩
    change ((↑(hv.unit) : ℤ_[2]) : ℚ_[2]) = (u : ℚ_[2])
    rw [hv.unit_spec]

theorem fieldUnitsCompact : IsCompact (fieldUnits.range : Set (ℚ_[2]ˣ)) := by
  have h : Continuous (algebraMap ℤ_[2] ℚ_[2]) := continuous_subtype_val
  have hc : Continuous fieldUnits := h.units_map _
  simpa only [MonoidHom.coe_range, Set.image_univ] using isCompact_univ.image hc

theorem fieldUnitsGreatestCompact (H : Subgroup (ℚ_[2]ˣ))
    (hH : IsCompact (H : Set (ℚ_[2]ˣ))) : H ≤ fieldUnits.range := by
  have hc : Continuous (fun u : ℚ_[2]ˣ => ‖(u : ℚ_[2])‖) :=
    continuous_norm.comp Units.continuous_val
  obtain ⟨b, hb⟩ := (hH.image hc).bddAbove
  have hbnd (u : ℚ_[2]ˣ) (hu : u ∈ H) : ‖(u : ℚ_[2])‖ ≤ 1 := by
    by_contra! ht
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt b ht
    have hle := hb ⟨u ^ n, H.pow_mem hu n, rfl⟩
    change ‖((u ^ n : ℚ_[2]ˣ) : ℚ_[2])‖ ≤ b at hle
    rw [Units.val_pow_eq_pow_val, norm_pow] at hle
    exact (not_lt_of_ge hle) hn
  intro u hu
  apply (memFieldUnits u).mpr
  refine le_antisymm (hbnd u hu) ?_
  have hinv := hbnd u⁻¹ (H.inv_mem hu)
  rw [Units.val_inv_eq_inv_val, norm_inv] at hinv
  exact (inv_le_one₀ (norm_pos_iff.mpr u.ne_zero)).mp hinv

theorem identicalIntegralImages :
    (fieldUnits.comp (DilatationPoint.toUnits (2 : ℤ_[2]))).range = fieldUnits.range := by
  ext u
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨v.unit, rfl⟩
  · rintro ⟨v, rfl⟩
    obtain ⟨w, hw⟩ := allIntegralUnits v
    exact ⟨w, congrArg fieldUnits hw⟩

/-- A residue field in characteristic two exists even for any nonzero finite algebra. -/
theorem finiteAlgebraResidue (S : Type*) [CommRing S] [Nontrivial S] [Algebra ℤ_[2] S]
    [Module.Finite ℤ_[2] S] :
    ∃ m : Ideal S, ∃ _ : m.IsMaximal,
      (2 : ℤ_[2]) ∈ m.comap (algebraMap ℤ_[2] S) := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal S
  let : m.IsMaximal := hm
  refine ⟨m, hm, ?_⟩
  have h : (m.comap (algebraMap ℤ_[2] S)).IsMaximal :=
    Ideal.isMaximal_comap_of_isIntegral_of_isMaximal m
  rw [IsLocalRing.eq_maximalIdeal h, PadicInt.maximalIdeal_eq_span_p]
  exact Ideal.mem_span_singleton_self _

/-- A group isomorphism over a finite extension would give an isomorphism on every
algebra of points. The residue field provides a contradiction to that consequence. -/
theorem noIsomorphismAfterFiniteExtension (S : Type u) [CommRing S] [Nontrivial S]
    [Algebra ℤ_[2] S] [Module.Finite ℤ_[2] S] :
    ¬ (∀ (A : Type u) [CommRing A] [Algebra S A],
      Nonempty (DilatationPoint
        ((algebraMap S A) ((algebraMap ℤ_[2] S) 2)) ≃* (A ≃ₗ[A] A))) := by
  intro h
  obtain ⟨m, hm, h2⟩ := finiteAlgebraResidue S
  let : m.IsMaximal := hm
  have hz : (algebraMap S (S ⧸ m)) ((algebraMap ℤ_[2] S) 2) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr h2
  have hchar : (1 : S ⧸ m) + 1 = 0 := by
    simpa only [map_ofNat, one_add_one_eq_two] using hz
  obtain ⟨e⟩ := h (S ⧸ m)
  rw [hz] at e
  exact DilatationPoint.no_special_iso (S ⧸ m) hchar ⟨e.trans scalarAut.symm⟩

private noncomputable def genericParameter : ℚ_[2]ˣ :=
  (isUnit_iff_ne_zero.mpr (show (2 : ℚ_[2]) ≠ 0 by norm_num)).unit

noncomputable def genericScalarEquiv {A : Type*} [CommRing A] [Algebra ℚ_[2] A] :
    DilatationPoint ((algebraMap ℚ_[2] A) ((algebraMap ℤ_[2] ℚ_[2]) 2)) ≃* Aˣ := by
  apply MulEquiv.ofBijective (DilatationPoint.toUnits _)
  let u := Units.map (algebraMap ℚ_[2] A).toMonoidHom genericParameter
  have heq : (u : A) = (algebraMap ℚ_[2] A) ((algebraMap ℤ_[2] ℚ_[2]) 2) := by
    change (algebraMap ℚ_[2] A) (genericParameter : ℚ_[2]) = _
    unfold genericParameter
    rw [IsUnit.unit_spec]
    simp only [map_ofNat]
  rw [← heq]
  exact (DilatationPoint.genericEquiv u).bijective

theorem genericScalarEquiv_apply {A : Type*} [CommRing A] [Algebra ℚ_[2] A]
    (x : DilatationPoint ((algebraMap ℚ_[2] A) ((algebraMap ℤ_[2] ℚ_[2]) 2))) :
    genericScalarEquiv x = x.unit := rfl

theorem genericScalarEquiv_natural {A B : Type*} [CommRing A] [CommRing B]
    [Algebra ℚ_[2] A] [Algebra ℚ_[2] B] (f : A →ₐ[ℚ_[2]] B)
    (x : DilatationPoint ((algebraMap ℚ_[2] A) ((algebraMap ℤ_[2] ℚ_[2]) 2))) :
    genericScalarEquiv (show DilatationPoint
      ((algebraMap ℚ_[2] B) ((algebraMap ℤ_[2] ℚ_[2]) 2)) from
        (f.commutes _ ▸ DilatationPoint.map f.toRingHom x)) =
      Units.map f (genericScalarEquiv x) := by
  simp only [genericScalarEquiv_apply, DilatationPoint.transport_unit]
  rfl

theorem canonicalIntegralToGeneric (x : DilatationPoint (2 : ℤ_[2])) :
    genericScalarEquiv (A := ℚ_[2])
        (DilatationPoint.map (algebraMap ℤ_[2] ℚ_[2]) x) =
      fieldUnits (DilatationPoint.toUnits _ x) := rfl

end Padic
end OMA.S_mo_350783

open OMA.S_mo_350783

theorem OMA.solution : type_of% @OMA.S_mo_350783.main := by
  rw [latticeImage]
  refine ⟨inferInstance, inferInstance, modelSmooth 2, modelFlat 2, ?_, fun _ _ _ _ _ _ f g =>
      points_natural f g, ?_,
    identicalIntegralImages, fieldUnitsCompact, fieldUnitsGreatestCompact, ?_⟩
  · intro A _ _
    exact (pointsRepresented (A := A) (2 : ℤ_[2])).bijective
  · intro A _ _
    exact (genericScalarEquiv (A := A)).bijective
  · intro S _ _ _ _
    exact noIsomorphismAfterFiniteExtension S
