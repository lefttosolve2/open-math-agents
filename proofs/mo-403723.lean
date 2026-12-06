import OMAStatements.S_mo_403723

open OMA.S_mo_403723

private abbrev L := LaurentSeries ℂ

noncomputable local instance : Algebra ℂ L := HahnSeries.instAlgebra

private noncomputable def t : L := HahnSeries.single (1 : ℤ) 1

private noncomputable def eulerFun (f : L) : L where
  coeff j := (j : ℂ) * f.coeff j
  isPWO_support' := f.isPWO_support.mono (by
    intro j hj
    change _ ≠ 0 at hj
    exact right_ne_zero_of_mul hj)

private theorem euler_support (f : L) : (eulerFun f).support ⊆ f.support := by
  intro j hj
  change (j : ℂ) * f.coeff j ≠ 0 at hj
  exact right_ne_zero_of_mul hj

private noncomputable def euler : Derivation ℂ L L where
  toFun := eulerFun
  map_add' a b := by
    ext j
    change (j : ℂ) * (a + b).coeff j = (eulerFun a + eulerFun b).coeff j
    simp [eulerFun, mul_add]
  map_smul' c a := by
    ext j
    simp only [RingHom.id_apply, eulerFun, HahnSeries.coeff_smul, smul_eq_mul]
    ring
  leibniz' a b := by
    ext j
    change (j : ℂ) * (a * b).coeff j =
      (a * eulerFun b + b * eulerFun a).coeff j
    rw [HahnSeries.coeff_add, mul_comm b (eulerFun a),
      HahnSeries.coeff_mul_right' b.isPWO_support (euler_support b),
      HahnSeries.coeff_mul_left' a.isPWO_support (euler_support a),
      HahnSeries.coeff_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro ij hij
    have h := (Finset.mem_antidiagonal.mp hij).2.2
    rw [← h, Int.cast_add]
    change _ = a.coeff ij.1 * ((ij.2 : ℂ) * b.coeff ij.2) +
      ((ij.1 : ℂ) * a.coeff ij.1) * b.coeff ij.2
    ring
  map_one_eq_zero' := by
    ext j
    change (j : ℂ) * (1 : L).coeff j = (0 : L).coeff j
    by_cases h : j = 0 <;> simp [HahnSeries.coeff_one, h]

private theorem euler_t : euler t = t := by
  ext j
  change (j : ℂ) * t.coeff j = t.coeff j
  by_cases h : j = 1 <;> simp [t, h]

private noncomputable def coordinates (n : ℕ) : Fin (n + 1) ⊕ Fin (n + 1) → L :=
  Sum.elim (fun i => if i = 0 then 1 else 0) (fun i => if i = 0 then t - 1 else 0)

private noncomputable def evaluate (n : ℕ) : Poly n →ₐ[ℂ] L :=
  MvPolynomial.aeval (coordinates n)

private theorem evalQuad (n : ℕ) : evaluate n (quad n) = t - 1 := by
  simp [quad, map_sum, evaluate, coordinates, Fin.sum_univ_succ]

private theorem evalDenom (n k : ℕ) :
    evaluate n (denom n k) = t - 1 + (k + 1 : ℕ) := by
  simp [denom, evalQuad]

private theorem evalUnits (n : ℕ) (s : denominators n) : IsUnit (evaluate n s) := by
  apply isUnit_iff_ne_zero.mpr
  have aux (x : Poly n) (hx : x ∈ denominators n) : evaluate n x ≠ 0 := by
    induction hx using Submonoid.closure_induction with
    | mem x hx =>
      obtain ⟨k, rfl⟩ := hx
      rw [evalDenom]
      apply HahnSeries.ne_zero_of_coeff_ne_zero (g := (1 : ℤ))
      rw [← HahnSeries.single_zero_natCast]
      simp [t, sub_eq_add_neg, HahnSeries.coeff_one]
    | one => simp
    | mul x y _ _ hx hy => simpa using mul_ne_zero hx hy
  exact aux s s.property

private noncomputable def specialize (n : ℕ) : A n →ₐ[ℂ] L :=
  IsLocalization.liftAlgHom (evalUnits n)

private theorem specialize_u (n : ℕ) : specialize n (u n) = t := by
  simp [specialize, u, evalDenom]

private theorem inverse_wedge {S : Type} [CommRing S] [Algebra ℂ S] {v u : S}
    (hv : v * u = 1) :
    ExteriorAlgebra.ι S (KaehlerDifferential.D ℂ S v) *
      ExteriorAlgebra.ι S (KaehlerDifferential.D ℂ S u) = 0 := by
  let dS := KaehlerDifferential.D ℂ S
  have h := congrArg dS hv
  rw [Derivation.leibniz, Derivation.map_one_eq_zero] at h
  have hd' : u • dS v = -(v • dS u) := eq_neg_of_add_eq_zero_right h
  have hd : dS v = (-(v * v) : S) • dS u := by
    calc
      dS v = (v * u) • dS v := by rw [hv, one_smul]
      _ = v • (u • dS v) := mul_smul v u (dS v)
      _ = (-(v * v) : S) • dS u := by rw [hd', smul_neg, ← mul_smul, neg_smul]
  change ExteriorAlgebra.ι S (dS v) * ExteriorAlgebra.ι S (dS u) = 0
  rw [hd, LinearMap.map_smul, smul_mul_assoc, ExteriorAlgebra.ι_sq_zero, smul_zero]

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_403723.main := by
  intro n
  have hu : IsUnit (u n) :=
    IsLocalization.map_units (A n)
      (⟨denom n 0, Submonoid.subset_closure ⟨0, rfl⟩⟩ : denominators n)
  let v : A n := ↑hu.unit⁻¹
  have hv : v * u n = 1 := by
    change ↑hu.unit⁻¹ * u n = 1
    calc
      ↑hu.unit⁻¹ * u n = ↑hu.unit⁻¹ * (hu.unit : A n) :=
        congrArg (fun w : A n => ↑hu.unit⁻¹ * w) hu.unit_spec.symm
      _ = 1 := Units.inv_mul hu.unit
  refine ⟨v, hv, inverse_wedge hv, ?_⟩
  intro f hf
  let φ := specialize n
  letI : Algebra (A n) L := φ.toRingHom.toAlgebra
  letI : IsScalarTower ℂ (A n) L := ⟨fun c x y => by
    change φ (c • x) * y = c • (φ x * y)
    rw [Algebra.smul_def, map_mul, φ.commutes, mul_assoc]
    exact (Algebra.smul_def c (φ x * y)).symm⟩
  let D : Derivation ℂ (A n) L := euler.compAlgebraMap (A n)
  have hEq := congrArg D.liftKaehlerDifferential hf
  change D.liftKaehlerDifferential (KaehlerDifferential.D ℂ (A n) f) =
    D.liftKaehlerDifferential (v • KaehlerDifferential.D ℂ (A n) (u n)) at hEq
  rw [LinearMap.map_smul, Derivation.liftKaehlerDifferential_comp_D,
    Derivation.liftKaehlerDifferential_comp_D] at hEq
  change euler (φ f) = φ v * euler (φ (u n)) at hEq
  have hEuler : euler (φ (u n)) = φ (u n) := by
    rw [show φ (u n) = t from specialize_u n, euler_t]
  rw [hEuler, ← map_mul, hv, map_one] at hEq
  have hCoeff := congrArg (fun z : L => z.coeff 0) hEq
  change ((0 : ℤ) : ℂ) * (φ f).coeff 0 = (1 : L).coeff 0 at hCoeff
  simp [HahnSeries.coeff_one] at hCoeff
