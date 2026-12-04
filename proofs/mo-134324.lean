import OMAStatements.S_mo_134324

namespace OMA.S_mo_134324

open QuadraticAlgebra

noncomputable section

abbrev B := QuadraticAlgebra A t 0

def baseIdeal (n : ℕ) : Ideal A := Ideal.span ({t^n} : Set A)
abbrev R (n : ℕ) := A ⧸ baseIdeal n

def bar (n : ℕ) : A →+* R n := Ideal.Quotient.mk (baseIdeal n)
abbrev Tr (n : ℕ) := QuadraticAlgebra (R n) (bar n t) 0
abbrev Q (n : ℕ) := B ⧸ truncIdeal B n

def reduceQuad (n : ℕ) : B →ₐ[A] Tr n where
  toFun z := ⟨bar n z.re, bar n z.im⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' z w := by ext <;> simp
  map_mul' z w := by ext <;> simp
  commutes' r := by
    change (⟨bar n (algebraMap A B r).re, bar n (algebraMap A B r).im⟩ : Tr n) =
      algebraMap A (Tr n) r
    rfl

lemma reduceQuad_re (n : ℕ) (z : B) : (reduceQuad n z).re = bar n z.re := rfl
lemma reduceQuad_im (n : ℕ) (z : B) : (reduceQuad n z).im = bar n z.im := rfl

lemma bar_eq_zero (n : ℕ) (r : A) : bar n r = 0 ↔ t^n ∣ r :=
  (Ideal.Quotient.eq_zero_iff_mem).trans Ideal.mem_span_singleton

lemma t_power_zero (n : ℕ) : (bar n t)^n = 0 := by
  rw [← map_pow, bar_eq_zero]

lemma reduceQuad_zero_iff (n : ℕ) (z : B) : reduceQuad n z = 0 ↔ z ∈ truncIdeal B n := by
  rw [QuadraticAlgebra.ext_iff]
  change (bar n z.re = 0 ∧ bar n z.im = 0) ↔ z ∈ truncIdeal B n
  rw [bar_eq_zero, bar_eq_zero, truncIdeal, Ideal.mem_span_singleton]
  have product (w : B) : (algebraMap A B t)^n * w = ⟨t^n * w.re, t^n * w.im⟩ := by
    rw [← map_pow, ← QuadraticAlgebra.C_eq_algebraMap, QuadraticAlgebra.C_mul_eq_smul]
    rfl
  constructor
  · rintro ⟨⟨x, hx⟩,⟨y, hy⟩⟩
    refine ⟨(⟨x,y⟩ : B), ?_⟩
    rw [product]
    exact QuadraticAlgebra.ext hx hy
  · rintro ⟨w,rfl⟩
    rw [product]
    exact ⟨⟨w.re, rfl⟩, ⟨w.im, rfl⟩⟩

def descend (n : ℕ) : Q n →ₐ[A] Tr n :=
  Ideal.Quotient.liftₐ (truncIdeal B n) (reduceQuad n)
    (fun x hx => (reduceQuad_zero_iff n x).mpr hx)

lemma descend_mk (n : ℕ) (x : B) :
    descend n (Ideal.Quotient.mk (truncIdeal B n) x) = reduceQuad n x := rfl

noncomputable def truncationCoordinates (n : ℕ) : Q n ≃ₐ[A] Tr n := by
  apply AlgEquiv.ofBijective (descend n)
  constructor
  · intro u v he
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective u
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective v
    have hxy : reduceQuad n (x-y) = 0 := by simpa only [descend_mk, map_sub, sub_eq_zero] using he
    exact (sub_eq_zero.mp (by
      rw [← map_sub, Ideal.Quotient.eq_zero_iff_mem]
      exact (reduceQuad_zero_iff n _).mp hxy))
  · intro z
    obtain ⟨x,hx⟩ := Ideal.Quotient.mk_surjective z.re
    obtain ⟨y,hy⟩ := Ideal.Quotient.mk_surjective z.im
    exact ⟨Ideal.Quotient.mk _ ⟨x,y⟩, QuadraticAlgebra.ext hx hy⟩

lemma truncationCoordinates_mk (n : ℕ) (x : B) :
    truncationCoordinates n (Ideal.Quotient.mk (truncIdeal B n) x) = reduceQuad n x := rfl

end

end OMA.S_mo_134324


namespace OMA.S_mo_134324

open QuadraticAlgebra

noncomputable section

def scaleHom (n : ℕ) (u : R n) (h : bar n t * (u*u) = bar n t) : Tr n →ₐ[A] Tr n where
  toFun z := ⟨z.re, u*z.im⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' z w := by ext <;> simp [mul_add]
  map_mul' z w := by
    apply QuadraticAlgebra.ext
    · change z.re*w.re + bar n t*z.im*w.im = z.re*w.re + bar n t*(u*z.im)*(u*w.im)
      calc
        _ = z.re*w.re + (bar n t*(u*u))*z.im*w.im := by rw [h]
        _ = _ := by ring
    · change u*(z.re*w.im + z.im*w.re + 0*z.im*w.im) =
        z.re*(u*w.im) + (u*z.im)*w.re + 0*(u*z.im)*(u*w.im)
      ring
  commutes' r := by
    apply QuadraticAlgebra.ext
    · rfl
    · change u*0 = 0
      simp

noncomputable def scaleEquiv (n : ℕ) (u : R n) (h : bar n t * (u*u) = bar n t)
    (hu : IsUnit u) : Tr n ≃ₐ[A] Tr n := by
  apply AlgEquiv.ofBijective (scaleHom n u h)
  obtain ⟨v,rfl⟩ := hu
  constructor
  · intro x y he
    apply QuadraticAlgebra.ext
    · have hh := congrArg (fun z : Tr n => z.re) he
      exact hh
    · have hv : (v : R n)*x.im = (v : R n)*y.im := congrArg QuadraticAlgebra.im he
      have hv' := congrArg (fun z : R n => (↑v⁻¹ : R n)*z) hv
      simpa [← mul_assoc] using hv'
  · intro z
    refine ⟨⟨z.re, (↑v⁻¹ : R n)*z.im⟩, QuadraticAlgebra.ext rfl ?_⟩
    change (v : R n) * ((↑v⁻¹ : R n)*z.im) = z.im
    simp [← mul_assoc]

def scaleFactor (k : ℕ) : R (k+1) := bar (k+1) (1+t^k)

lemma factor_preserves_square (k : ℕ) :
    bar (k+1) t * (scaleFactor k * scaleFactor k) = bar (k+1) t := by
  let d := (bar (k+1) t)^k
  have hz : bar (k+1) t * d = 0 := by
    rw [show bar (k+1) t*d = (bar (k+1) t)^(k+1) by simp [d,pow_succ']]
    exact t_power_zero _
  have he : scaleFactor k = 1 + d := by simp [scaleFactor,d]
  rw [he]
  calc
    _ = bar (k+1) t + 2*(bar (k+1) t*d) + (bar (k+1) t*d)*d := by ring
    _ = bar (k+1) t := by simp [hz]

lemma factor_isUnit (k : ℕ) : IsUnit (scaleFactor k) := by
  have h : IsUnit (1+t^k) := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    apply isUnit_iff_ne_zero.mpr
    cases k <;> simp [t]
  exact h.map (bar _)

lemma factor_not_constant (k : ℕ) (r : ℚ) (hr : r ≤ 1) :
    scaleFactor k ≠ bar (k+1) (PowerSeries.C r) := by
  intro he
  have hrz : bar (k+1) ((1+t^k) - PowerSeries.C r) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact he
  have hdiv := (bar_eq_zero (k+1) _).mp hrz
  have h := (PowerSeries.X_pow_dvd_iff.mp hdiv) k (Nat.lt_succ_self k)
  cases k with
  | zero =>
      simp at h
      linarith
  | succ k =>
      simp [t, PowerSeries.coeff_X_pow] at h

noncomputable def counterAut (k : ℕ) : Q (k+1) ≃ₐ[A] Q (k+1) :=
  ((truncationCoordinates (k+1)).trans
    (scaleEquiv (k+1) (scaleFactor k) (factor_preserves_square k) (factor_isUnit k))).trans
      (truncationCoordinates (k+1)).symm

lemma counterAut_coordinates (k : ℕ) (x : B) :
    truncationCoordinates (k+1)
      (counterAut k (Ideal.Quotient.mk (truncIdeal B (k+1)) x)) =
    scaleHom (k+1) (scaleFactor k) (factor_preserves_square k) (reduceQuad (k+1) x) := by
  simp only [counterAut, AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply, truncationCoordinates_mk]
  rfl

lemma no_lift (k : ℕ) : ¬ LiftsAt B (k+1) (counterAut k) := by
  rintro ⟨f, hf⟩
  let ω₀ : B := QuadraticAlgebra.omega
  let z : B := f ω₀
  have his : bar (k+1) z.im = scaleFactor k := by
    have h := congrArg (truncationCoordinates (k+1)) (hf ω₀)
    rw [truncationCoordinates_mk, counterAut_coordinates] at h
    have hh := congrArg QuadraticAlgebra.im h
    change bar (k+1) z.im = scaleFactor k * bar (k+1) 1 at hh
    simpa only [map_one,mul_one] using hh
  have him : z.im ≠ 0 := by
    intro h
    apply factor_not_constant k 0 (by norm_num)
    rw [← his,h]
    simp
  have hω : ω₀*ω₀ = algebraMap A B t := by
    change (QuadraticAlgebra.omega : B)*QuadraticAlgebra.omega = _
    rw [omega_mul_omega_eq_algebraMap, map_zero, zero_mul, add_zero]
  have hz : z*z = algebraMap A B t := by
    change f ω₀ * f ω₀ = _
    rw [← map_mul, hω, AlgEquiv.commutes]
  have hre : z.re = 0 := by
    have h := congrArg QuadraticAlgebra.im hz
    change z.re*z.im + z.im*z.re + 0*z.im*z.im = 0 at h
    have hh : (2 : A) * z.re * z.im = 0 := by linear_combination h
    have htwo : (2 : A) ≠ 0 := by
      intro he
      have hc := congrArg PowerSeries.constantCoeff he
      rw [← one_add_one_eq_two, map_add, map_one, map_zero] at hc
      norm_num at hc
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right him)).resolve_left htwo
  have hsq : z.im*z.im = 1 := by
    have h := congrArg QuadraticAlgebra.re hz
    change z.re*z.re + t*z.im*z.im = t at h
    rw [hre,zero_mul,zero_add] at h
    apply mul_left_cancel₀ (show t ≠ 0 from PowerSeries.X_ne_zero)
    simpa [mul_assoc] using h
  have hfac : (z.im-1)*(z.im+1) = 0 := by linear_combination hsq
  rcases mul_eq_zero.mp hfac with hpos | hneg
  · have hpos' := sub_eq_zero.mp hpos
    apply factor_not_constant k 1 (by norm_num)
    rw [← his,hpos']
    simp
  · have hneg' := eq_neg_of_add_eq_zero_left hneg
    apply factor_not_constant k (-1) (by norm_num)
    rw [← his,hneg']
    simp

end

end OMA.S_mo_134324


open scoped TensorProduct

namespace OMA.S_mo_134324.GenericFiber

noncomputable section

abbrev A := PowerSeries ℚ
abbrev t : A := PowerSeries.X
abbrev B := QuadraticAlgebra A t 0
abbrev K := FractionRing A
abbrev d : K := algebraMap A K t
abbrev L := QuadraticAlgebra K d 0
abbrev Generic := K ⊗[A] B

private lemma d_not_square (x : K) : x ^ 2 ≠ d := by
  obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective A x
  intro he
  have hqK : algebraMap A K q ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hq
  have hq₀ : q ≠ 0 := fun h => hqK (by simp [h])
  rw [div_pow] at he
  have heK := (div_eq_iff (pow_ne_zero 2 hqK)).mp he
  have hpq : p ^ 2 = t * q ^ 2 := IsFractionRing.injective A K (by
    simpa only [map_pow, map_mul] using heK)
  have hp₀ : p ≠ 0 := by
    intro hp
    have hright : t * q ^ 2 ≠ 0 := mul_ne_zero PowerSeries.X_ne_zero (pow_ne_zero _ hq₀)
    exact hright (by simpa [hp] using hpq.symm)
  have hpo : PowerSeries.order p ≠ ⊤ := PowerSeries.order_eq_top.not.mpr hp₀
  have hqo : PowerSeries.order q ≠ ⊤ := PowerSeries.order_eq_top.not.mpr hq₀
  have hord := congrArg PowerSeries.order hpq
  simp only [pow_two, PowerSeries.order_mul, PowerSeries.order_X] at hord
  have hn := congrArg ENat.toNat hord
  rw [ENat.toNat_add hpo hpo, ENat.toNat_add (by simp) (by simp [hqo]),
    ENat.toNat_add hqo hqo] at hn
  norm_num only [ENat.toNat_one] at hn
  omega

instance instNoSquare : Fact (∀ x : K, x ^ 2 ≠ d + 0 * x) :=
  ⟨fun x => by simpa using d_not_square x⟩

private noncomputable def forwardAux : B →ₐ[A] L :=
  QuadraticAlgebra.lift ⟨(QuadraticAlgebra.omega : L), by
    rw [QuadraticAlgebra.omega_mul_omega_eq_algebraMap]
    simp [Algebra.smul_def, IsScalarTower.algebraMap_apply A K L]⟩

private noncomputable def forward : Generic →ₐ[K] L :=
  AlgHom.liftEquiv A K B L forwardAux

private noncomputable def backward : L →ₐ[K] Generic :=
  QuadraticAlgebra.lift ⟨(1 : K) ⊗ₜ[A] (QuadraticAlgebra.omega : B), by
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul,
      QuadraticAlgebra.omega_mul_omega_eq_algebraMap]
    simp only [zero_smul, Algebra.smul_def, map_zero, zero_mul, add_zero, mul_one]
    rw [← IsScalarTower.algebraMap_apply A K Generic,
      Algebra.TensorProduct.algebraMap_apply']⟩

private lemma forward_generator :
    forward ((1 : K) ⊗ₜ[A] (QuadraticAlgebra.omega : B)) = QuadraticAlgebra.omega := by
  simp [forward, forwardAux]

private lemma backward_generator :
    backward (QuadraticAlgebra.omega : L) = (1 : K) ⊗ₜ[A] (QuadraticAlgebra.omega : B) := by
  simp [backward]

/-- The scalar-extension equivalence carrying the distinguished root to the distinguished root. -/
noncomputable def equiv : Generic ≃ₐ[K] L := by
  have h₁ : backward.comp forward = AlgHom.id K Generic := by
    apply Algebra.TensorProduct.ext_ring
    apply QuadraticAlgebra.algHom_ext
    simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply,
      Algebra.TensorProduct.includeRight_apply, AlgHom.id_apply]
    rw [forward_generator, backward_generator]
  have h₂ : forward.comp backward = AlgHom.id K L := by
    apply QuadraticAlgebra.algHom_ext
    simp only [AlgHom.comp_apply, AlgHom.id_apply]
    rw [backward_generator, forward_generator]
  exact AlgEquiv.ofAlgHom forward backward h₂ h₁

@[simp] theorem equiv_generator :
    equiv ((1 : K) ⊗ₜ[A] (QuadraticAlgebra.omega : B)) = QuadraticAlgebra.omega :=
  forward_generator

private noncomputable def conjugation : L ≃ₐ[K] L where
  toFun := star
  invFun := star
  left_inv := star_star
  right_inv := star_star
  map_mul' x y := by rw [star_mul, mul_comm]
  map_add' := star_add
  commutes' r := by
    simp [QuadraticAlgebra.algebraMap_eq, QuadraticAlgebra.star_mk]

theorem isGalois : IsGalois K L := by
  apply IsGalois.of_fixedField_eq_bot K L
  apply le_antisymm _ bot_le
  intro z hz
  have hz' : conjugation z = z :=
    (IntermediateField.mem_fixedField_iff _ z).mp hz conjugation (Subgroup.mem_top _)
  have hzstar : star z = z := hz'
  have him : -(z.im) = z.im := by
    simpa only [QuadraticAlgebra.im_star] using congrArg QuadraticAlgebra.im hzstar
  have h2 : (2 : K) ≠ 0 := by
    intro h
    have hA : (2 : A) = 0 := by
      apply IsFractionRing.injective A K
      rw [← one_add_one_eq_two, map_add, map_one, map_zero, one_add_one_eq_two]
      exact h
    have hc := congrArg PowerSeries.constantCoeff hA
    rw [← one_add_one_eq_two, map_add, map_one, map_zero] at hc
    norm_num at hc
  have hmul : (2 : K) * z.im = 0 := by linear_combination -him
  have hi : z.im = 0 := (mul_eq_zero.mp hmul).resolve_left h2
  apply IntermediateField.mem_bot.mpr
  refine ⟨z.re, ?_⟩
  ext <;> simp [hi]

theorem etale : Algebra.Etale K L := by
  letI : IsGalois K L := isGalois
  exact ⟨Algebra.FormallyEtale.of_isSeparable K L,
    (Algebra.FinitePresentation.of_finiteType (R := K) (A := L)).mp inferInstance⟩

end

end OMA.S_mo_134324.GenericFiber


open scoped TensorProduct

namespace OMA.S_mo_134324

theorem generic_fiber : HasGaloisEtaleGenericFiber B :=
  ⟨GenericFiber.L, inferInstance, inferInstance, ⟨GenericFiber.equiv⟩,
    GenericFiber.isGalois, GenericFiber.etale⟩

end OMA.S_mo_134324

open OMA.S_mo_134324

theorem OMA.solution : type_of% @OMA.S_mo_134324.main := by
  refine ⟨B, inferInstance, inferInstance, inferInstance, inferInstance, generic_fiber, ?_⟩
  intro n hn
  cases n with
  | zero => omega
  | succ k => exact ⟨counterAut k, no_lift k⟩
