import OMAStatements.S_mo_339990

/- Crux. For every pair of universe levels w and v, let k = ULift.{w} ℚ
and A = ULift.{v} (Bool → Polynomial ℚ). There is a smooth Hopf k-algebra
structure on A with the following properties. Put K = AlgebraicClosure k
and P = GeometricPoints k A. For each p : P let S(p) = p(1 ⊗ u) and
T(p) = p(1 ⊗ t), where u takes the values 1 and -1 on the two factors
and t is the polynomial variable on both factors. For all p q : P,
S(p * q) = S(p) * S(q) and T(p * q) = T(p) + S(p) * T(q).
For all p q : P, if S(p) = S(q) and T(p) = T(q), then p = q.
For every x : K, there is a point p : P with S(p) = 1 and T(p) = x.
There is a point r : P with S(r) = -1 and T(r) = 0. -/

open scoped TensorProduct commutatorElement
open OMA.S_mo_339990
open Polynomial
open Algebra.TensorProduct

namespace AffineCounterexample

noncomputable section

private abbrev A₀ := Bool → Polynomial ℚ

private def e₀ : A₀ := fun b => if b then 1 else 0
private def u₀ : A₀ := fun b => if b then -1 else 1
private def t₀ : A₀ := fun _ => X

private theorem u_sq₀ : u₀ * u₀ = 1 := by
  funext b
  cases b <;> simp [u₀]

private theorem half_mul_two {B : Type*} [CommRing B] [Algebra ℚ B] :
    algebraMap ℚ B (1 / 2) * 2 = 1 := by
  rw [← map_ofNat (algebraMap ℚ B) 2, ← map_mul]
  norm_num

private theorem e_eq : e₀ = algebraMap ℚ A₀ (1 / 2) * (1 - u₀) := by
  funext b
  cases b <;> simp [e₀, u₀, Pi.algebraMap_apply]
  rw [one_add_one_eq_two]
  simpa [one_div, Polynomial.algebraMap_apply] using (half_mul_two (B := Polynomial ℚ)).symm

private def diag : Polynomial ℚ →ₐ[ℚ] A₀ :=
  AlgHom.pi (fun _ => AlgHom.id ℚ _)

private theorem hom_ext₀ {B : Type*} [CommRing B] [Algebra ℚ B]
    {f g : A₀ →ₐ[ℚ] B} (hu : f u₀ = g u₀) (ht : f t₀ = g t₀) : f = g := by
  have he : f e₀ = g e₀ := by simp [e_eq, hu]
  have hd : f.comp diag = g.comp diag := Polynomial.algHom_ext ht
  ext a
  have h (r : Polynomial ℚ) : f (diag r) = g (diag r) := AlgHom.congr_fun hd r
  have ha : a = (1 - e₀) * diag (a false) + e₀ * diag (a true) := by
    funext b
    cases b <;> simp [e₀, diag]
  conv_lhs => rw [ha]
  conv_rhs => rw [ha]
  simp only [map_add, map_mul, map_sub, map_one, he, h]

private noncomputable def mkHom {B : Type*} [CommRing B] [Algebra ℚ B]
    (x d : B) (hd : d * d = d) : A₀ →ₐ[ℚ] B where
  toFun a := (1 - d) * aeval x (a false) + d * aeval x (a true)
  map_zero' := by simp
  map_one' := by simp
  map_add' a b := by simp only [Pi.add_apply, map_add]; ring
  map_mul' a b := by
    simp only [Pi.mul_apply, map_mul]
    linear_combination (aeval x (a false) - aeval x (a true)) *
      (aeval x (b true) - aeval x (b false)) * hd
  commutes' r := by
    simp only [Pi.algebraMap_apply, AlgHom.commutes]
    ring

private noncomputable def coordHom₀ {B : Type*} [CommRing B] [Algebra ℚ B]
    (x s : B) (hs : s * s = 1) : A₀ →ₐ[ℚ] B :=
  mkHom x (algebraMap ℚ B (1 / 2) * (1 - s)) (by
    have h := half_mul_two (B := B)
    linear_combination (algebraMap ℚ B (1 / 2)) ^ 2 * hs +
      (algebraMap ℚ B (1 / 2)) * (1 - s) * h)

private theorem coordHom_t₀ {B : Type*} [CommRing B] [Algebra ℚ B]
    (x s : B) (hs : s * s = 1) : coordHom₀ x s hs t₀ = x := by
  simp only [coordHom₀, mkHom, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk,
    OneHom.coe_mk, t₀, aeval_X]
  ring

private theorem coordHom_u₀ {B : Type*} [CommRing B] [Algebra ℚ B]
    (x s : B) (hs : s * s = 1) : coordHom₀ x s hs u₀ = s := by
  simp only [coordHom₀, mkHom, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk,
    OneHom.coe_mk, u₀, Bool.false_eq_true, if_false, if_true, map_one, map_neg]
  linear_combination (s - 1) * half_mul_two (B := B)

universe w v

-- Match the independently polymorphic universes of the field and the coordinate ring.
private abbrev k := ULift.{w} ℚ
private abbrev A := ULift.{v} A₀

private instance : Algebra k.{w} A.{v} := ULift.algebra' ℚ A.{v}

private instance : CharZero k.{w} :=
  (ULift.ringEquiv : k.{w} ≃+* ℚ).toRingHom.charZero

private def u : A.{v} := ULift.up u₀
private def t : A.{v} := ULift.up t₀

private theorem u_sq : (u : A.{v}) * u = 1 := ULift.down_injective u_sq₀

private theorem hom_ext {D : Type*} [CommRing D] [Algebra k.{w} D]
    {f g : A.{v} →ₐ[k.{w}] D} (hu : f u = g u) (ht : f t = g t) : f = g := by
  letI : Algebra ℚ D :=
    ((algebraMap k.{w} D).comp (ULift.ringEquiv : k.{w} ≃+* ℚ).symm.toRingHom).toAlgebra
  let restrict (h : A.{v} →ₐ[k.{w}] D) : A₀ →ₐ[ℚ] D :=
    { h.toRingHom.comp (ULift.ringEquiv : A.{v} ≃+* A₀).symm.toRingHom with
      commutes' := fun r => h.commutes (ULift.up r) }
  have h := hom_ext₀ (f := restrict f) (g := restrict g) hu ht
  exact AlgHom.ext fun a => AlgHom.congr_fun h a.down

private def coordHom {D : Type*} [CommRing D] [Algebra k.{w} D]
    (x s : D) (hs : s * s = 1) : A.{v} →ₐ[k.{w}] D :=
  letI : Algebra ℚ D :=
    ((algebraMap k.{w} D).comp (ULift.ringEquiv : k.{w} ≃+* ℚ).symm.toRingHom).toAlgebra
  { (coordHom₀ x s hs).toRingHom.comp (ULift.ringEquiv : A.{v} ≃+* A₀).toRingHom with
    commutes' := fun r => (coordHom₀ x s hs).commutes r.down }

private theorem coordHom_u {D : Type*} [CommRing D] [Algebra k.{w} D]
    (x s : D) (hs : s * s = 1) : (coordHom x s hs : A.{v} →ₐ[k.{w}] D) u = s := by
  letI : Algebra ℚ D :=
    ((algebraMap k.{w} D).comp (ULift.ringEquiv : k.{w} ≃+* ℚ).symm.toRingHom).toAlgebra
  exact coordHom_u₀ x s hs

private theorem coordHom_t {D : Type*} [CommRing D] [Algebra k.{w} D]
    (x s : D) (hs : s * s = 1) : (coordHom x s hs : A.{v} →ₐ[k.{w}] D) t = x := by
  letI : Algebra ℚ D :=
    ((algebraMap k.{w} D).comp (ULift.ringEquiv : k.{w} ≃+* ℚ).symm.toRingHom).toAlgebra
  exact coordHom_t₀ x s hs

private theorem sign_tensor_sq : (u ⊗ₜ[k.{w}] u) * (u ⊗ₜ[k.{w}] u) = 1 := by
  simp only [Algebra.TensorProduct.tmul_mul_tmul, u_sq, Algebra.TensorProduct.one_def]

private noncomputable def delta : A.{v} →ₐ[k.{w}] A.{v} ⊗[k.{w}] A.{v} :=
  coordHom (t ⊗ₜ 1 + u ⊗ₜ t) (u ⊗ₜ u) sign_tensor_sq

private noncomputable def eps : A.{v} →ₐ[k.{w}] k.{w} := coordHom 0 1 (one_mul 1)
private noncomputable def anti : A.{v} →ₐ[k.{w}] A.{v} := coordHom (-u * t) u u_sq

private theorem delta_u : delta u = u ⊗ₜ[k.{w}] u := coordHom_u ..
private theorem delta_t : delta t = t ⊗ₜ[k.{w}] 1 + u ⊗ₜ[k.{w}] t := coordHom_t ..
private theorem eps_u : (eps : A.{v} →ₐ[k.{w}] k.{w}) u = 1 := coordHom_u ..
private theorem eps_t : (eps : A.{v} →ₐ[k.{w}] k.{w}) t = 0 := coordHom_t ..
private theorem anti_u : (anti : A.{v} →ₐ[k.{w}] A.{v}) u = u := coordHom_u ..
private theorem anti_t : (anti : A.{v} →ₐ[k.{w}] A.{v}) t = -u * t := coordHom_t ..

-- Elaborate the tensor product with the algebra module structures.
private abbrev ringTensor (R M N : Type*) [CommSemiring R] [Semiring M] [Semiring N]
    [Algebra R M] [Algebra R N] := M ⊗[R] N

private noncomputable instance : Bialgebra k.{w} A.{v} :=
  Bialgebra.ofAlgHom delta eps
    (by
      apply hom_ext (D := ringTensor k.{w} A.{v} (ringTensor k.{w} A.{v} A.{v})) <;>
        simp [delta_u, delta_t, Algebra.TensorProduct.assoc_tmul, TensorProduct.add_tmul,
          TensorProduct.tmul_add,
          Algebra.TensorProduct.one_def, add_assoc])
    (by
      apply hom_ext <;>
        simp [eps_u, eps_t, delta_u, delta_t, Algebra.TensorProduct.lid_symm_apply])
    (by
      apply hom_ext <;>
        simp [eps_u, eps_t, delta_u, delta_t, Algebra.TensorProduct.rid_symm_apply])

private noncomputable instance : HopfAlgebra k.{w} A.{v} :=
  HopfAlgebra.ofAlgHom anti
    (by
      apply hom_ext
      · change Algebra.TensorProduct.lift anti (AlgHom.id k.{w} A.{v}) (fun _ _ => Commute.all _ _) (delta u) = algebraMap k.{w} A.{v} (eps (u : A.{v}))
        simp [delta_u, eps_u, anti_u, u_sq]
      · change Algebra.TensorProduct.lift anti (AlgHom.id k.{w} A.{v}) (fun _ _ => Commute.all _ _) (delta t) = algebraMap k.{w} A.{v} (eps (t : A.{v}))
        simp [delta_t, eps_t, anti_t, anti_u])
    (by
      apply hom_ext
      · change Algebra.TensorProduct.lift (AlgHom.id k.{w} A.{v}) anti (fun _ _ => Commute.all _ _) (delta u) = algebraMap k.{w} A.{v} (eps (u : A.{v}))
        simp [delta_u, eps_u, anti_u, u_sq]
      · change Algebra.TensorProduct.lift (AlgHom.id k.{w} A.{v}) anti (fun _ _ => Commute.all _ _) (delta t) = algebraMap k.{w} A.{v} (eps (t : A.{v}))
        simp [delta_t, eps_t, anti_t, anti_u, ← mul_assoc, u_sq])

private instance : Algebra.Smooth ℚ A₀ := {}

private instance : Algebra.Smooth k.{w} A.{v} := by
  have hA : Algebra.Smooth ℚ A.{v} := .of_equiv ULift.algEquiv.symm
  have h₁ : RingHom.Smooth (ULift.ringEquiv : k.{w} ≃+* ℚ).toRingHom :=
    RingHom.Smooth.of_bijective ULift.ringEquiv.bijective
  have h₂ : RingHom.Smooth (algebraMap ℚ A.{v}) := (RingHom.smooth_algebraMap).2 hA
  exact (RingHom.smooth_algebraMap).mp (h₁.comp h₂)

open WithConv

private abbrev K := AlgebraicClosure k.{w}
private abbrev B := ringTensor k.{w} K.{w} A.{v}
private abbrev P := GeometricPoints k.{w} A.{v}

private instance : CharZero K.{w} :=
  (RingHom.charZero_iff (algebraMap k.{w} K.{w}).injective).mp inferInstance

local instance : TopologicalSpace P.{w,v} := zariskiTopology k.{w} A.{v}

private def value (p : P.{w,v}) (a : A.{v}) : K.{w} := p.ofConv (1 ⊗ₜ[k.{w}] a)

private theorem point_ext {p q : P.{w,v}}
    (hu : value p u = value q u) (ht : value p t = value q t) : p = q := by
  apply WithConv.ext
  apply Algebra.TensorProduct.ext
  · ext
  · exact hom_ext hu ht

private theorem sign_sq (p : P.{w,v}) : value p u * value p u = 1 := by
  rw [value, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, u_sq,
    ← Algebra.TensorProduct.one_def, map_one]

private theorem counit_u : Coalgebra.counit (R := k.{w}) (u : A.{v}) = 1 := eps_u.{w,v}
private theorem counit_t : Coalgebra.counit (R := k.{w}) (t : A.{v}) = 0 := eps_t.{w,v}
private theorem comul_u : Coalgebra.comul (R := k.{w}) (u : A.{v}) = u ⊗ₜ u := delta_u
private theorem comul_t : Coalgebra.comul (R := k.{w}) (t : A.{v}) = t ⊗ₜ 1 + u ⊗ₜ t := delta_t

private theorem one_u : value (1 : P.{w,v}) u = 1 := by
  change (1 : P.{w,v}) (1 ⊗ₜ[k.{w}] u) = 1
  rw [AlgHom.convOne_apply]
  simp [counit_u, Algebra.smul_def]

private theorem one_t : value (1 : P.{w,v}) t = 0 := by
  change (1 : P.{w,v}) (1 ⊗ₜ[k.{w}] t) = 0
  rw [AlgHom.convOne_apply]
  simp [counit_t, Algebra.smul_def]

private theorem mul_u (p q : P.{w,v}) : value (p * q) u = value p u * value q u := by
  change (p * q) (1 ⊗ₜ[k.{w}] u) = _
  rw [AlgHom.convMul_apply, TensorProduct.comul_tmul, Bialgebra.comul_one, comul_u,
    Algebra.TensorProduct.one_def, TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_tmul,
    Algebra.TensorProduct.lift_tmul]
  rfl

private theorem mul_t (p q : P.{w,v}) : value (p * q) t = value p t + value p u * value q t := by
  change (p * q) (1 ⊗ₜ[k.{w}] t) = _
  rw [AlgHom.convMul_apply, TensorProduct.comul_tmul, Bialgebra.comul_one, comul_t,
    Algebra.TensorProduct.one_def, TensorProduct.tmul_add, map_add, map_add]
  rw [TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_tmul,
    TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_tmul,
    Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.lift_tmul]
  simp only [← Algebra.TensorProduct.one_def, map_one, mul_one, value]

private def line : B.{w,v} →ₐ[K.{w}] Polynomial K.{w} :=
  Algebra.TensorProduct.lift (Algebra.ofId K.{w} _) (coordHom X 1 (one_mul 1)) (fun _ _ => .all ..)

private def translation (x : K.{w}) : P.{w,v} := toConv ((aeval x).comp line)

private def reflection : P.{w,v} :=
  toConv (Algebra.TensorProduct.lift (AlgHom.id K.{w} K.{w})
    (coordHom 0 (-1) (by simp)) (fun _ _ => .all ..))

private theorem translation_u (x : K.{w}) : value (translation x) u = 1 := by
  simp [value, translation, line, AlgHom.comp_apply, Algebra.TensorProduct.lift_tmul, coordHom_u]

private theorem translation_t (x : K.{w}) : value (translation x) t = x := by
  simp [value, translation, line, AlgHom.comp_apply, Algebra.TensorProduct.lift_tmul, coordHom_t]

private theorem reflection_u : value reflection u = -1 := by
  simp [value, reflection, AlgHom.comp_apply, Algebra.TensorProduct.lift_tmul, coordHom_u]

private theorem reflection_t : value reflection t = 0 := by
  simp [value, reflection, AlgHom.comp_apply, Algebra.TensorProduct.lift_tmul, coordHom_t]

private theorem translation_zero : translation 0 = 1 :=
  point_ext ((translation_u 0).trans one_u.symm) ((translation_t 0).trans one_t.symm)

private def spectrumPoint (p : P.{w,v}) : PrimeSpectrum B.{w,v} :=
  PrimeSpectrum.comap p.ofConv.toRingHom (IsLocalRing.closedPoint K.{w})

private theorem mem_zeroLocus {S : Set B.{w,v}} {p : P.{w,v}} :
    spectrumPoint p ∈ PrimeSpectrum.zeroLocus S ↔ ∀ a ∈ S, p.ofConv a = 0 := by
  change (S ⊆ Ideal.comap p.ofConv.toRingHom (IsLocalRing.maximalIdeal K.{w})) ↔ _
  simp only [IsLocalRing.maximalIdeal_eq_bot, Set.subset_def, SetLike.mem_coe, Ideal.mem_comap,
    Ideal.mem_bot, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]

private theorem closed_zero (a : B.{w,v}) : IsClosed {p : P.{w,v} | p.ofConv a = 0} := by
  change @IsClosed P.{w,v} (TopologicalSpace.induced spectrumPoint inferInstance) _
  refine isClosed_induced_iff.mpr ⟨PrimeSpectrum.zeroLocus {a},
    PrimeSpectrum.isClosed_zeroLocus _, ?_⟩
  ext p
  change spectrumPoint p ∈ PrimeSpectrum.zeroLocus {a} ↔ _
  rw [mem_zeroLocus]
  simp

private theorem sign_one_clopen : IsClopen {p : P.{w,v} | value p u = 1} := by
  have hclosed : ∀ c : K.{w}, IsClosed {p : P.{w,v} | value p u = c} := by
    intro c
    convert closed_zero ((1 ⊗ₜ[k.{w}] u) - algebraMap K.{w} B.{w,v} c) using 1
    ext p
    change (value p u = c) ↔ p.ofConv ((1 ⊗ₜ[k.{w}] u) - algebraMap K.{w} B.{w,v} c) = 0
    rw [map_sub, AlgHom.commutes, sub_eq_zero]
    rfl
  refine ⟨hclosed 1, isClosed_compl_iff.mp ?_⟩
  convert hclosed (-1) using 1
  ext p
  change (¬value p u = 1) ↔ value p u = -1
  have h := sign_sq p
  have h' : (value p u - 1) * (value p u + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.mp h' with h₁ | h₂
  · have hne : (1 : K.{w}) ≠ -1 := by norm_num
    simp [sub_eq_zero.mp h₁, hne]
  · have h₃ : value p u = -1 := eq_neg_of_add_eq_zero_left h₂
    have hne : (-1 : K.{w}) ≠ 1 := by norm_num
    simp [h₃, hne]

private theorem closed_translation_zero : IsClosed {p : P.{w,v} | value p t = 0} :=
  closed_zero (1 ⊗ₜ[k.{w}] t)

private theorem continuous_translation :
    Continuous ((translation : K.{w} → P.{w,v}) ∘ (CofiniteTopology.of (X := K.{w})).symm) := by
  change @Continuous (CofiniteTopology K.{w}) P.{w,v} _
    (TopologicalSpace.induced spectrumPoint inferInstance) _
  apply continuous_induced_rng.mpr
  rw [continuous_iff_isClosed]
  intro S hS
  obtain ⟨I, rfl⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus S).mp hS
  apply CofiniteTopology.isClosed_iff.mpr
  change {x : CofiniteTopology K.{w} |
      spectrumPoint (translation ((CofiniteTopology.of (X := K.{w})).symm x)) ∈
        PrimeSpectrum.zeroLocus I} = Set.univ ∨ _
  -- Any nonzero restriction of an equation to the line has finitely many roots.
  by_cases h : ∀ a ∈ I, line a = 0
  · left
    apply Set.eq_univ_of_forall
    intro x
    exact mem_zeroLocus.mpr fun a ha => by
      change aeval _ (line a) = 0
      rw [h a ha, map_zero]
  · right
    push_neg at h
    obtain ⟨a, ha, hne⟩ := h
    apply ((Polynomial.finite_setOfPred_isRoot hne).preimage
      (CofiniteTopology.of (X := K.{w})).symm.injective.injOn).subset
    intro x hx
    have hz := mem_zeroLocus.mp hx a ha
    change aeval _ (line a) = 0 at hz
    change (line a).eval ((CofiniteTopology.of (X := K.{w})).symm x) = 0
    rwa [Polynomial.coe_aeval_eq_eval] at hz

private theorem preconnected_translations : IsPreconnected (Set.range (translation : K.{w} → P.{w,v})) := by
  have h := isPreconnected_range continuous_translation.{w,v}
  rwa [Function.Surjective.range_comp (CofiniteTopology.of (X := K.{w})).symm.surjective] at h

private theorem translation_commutator (x : K.{w}) :
    ⁅translation (x / 2), reflection⁆ = translation x := by
  rw [commutatorElement_def]
  rw [mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul, mul_assoc]
  apply point_ext
  · simp [mul_u, translation_u, reflection_u]
  · simp [mul_t, translation_t, translation_u, reflection_t, reflection_u]
    field_simp
    <;> ring

private theorem translation_derived (x : K.{w}) :
    translation x ∈ algebraicCommutator (Set.univ : Set P.{w,v}) Set.univ := by
  apply subset_closure
  apply Subgroup.subset_closure
  exact ⟨translation (x / 2), Set.mem_univ _, reflection, Set.mem_univ _,
    translation_commutator x⟩

private theorem translation_derived_component (x : K.{w}) :
    translation x ∈ connectedComponentIn (algebraicCommutator (Set.univ : Set P.{w,v}) Set.univ) 1 := by
  apply preconnected_translations.subset_connectedComponentIn _ _ (Set.mem_range_self x)
  · exact ⟨0, translation_zero⟩
  · rintro _ ⟨y, rfl⟩
    exact translation_derived y

private theorem component_sign {p : P.{w,v}} (hp : p ∈ connectedComponent (1 : P.{w,v})) :
    value p u = 1 :=
  sign_one_clopen.connectedComponent_subset one_u hp

private theorem commutator_component_eq_one {p q : P.{w,v}}
    (hp : p ∈ connectedComponent (1 : P.{w,v})) (hq : q ∈ connectedComponent (1 : P.{w,v})) :
    ⁅p,q⁆ = 1 := by
  apply commutatorElement_eq_one_iff_mul_comm.mpr
  apply point_ext
  · simp [mul_u, component_sign hp, component_sign hq]
  · simp [mul_t, component_sign hp, component_sign hq, add_comm]

private theorem derived_component_zero :
    algebraicCommutator (connectedComponent (1 : P.{w,v})) (connectedComponent (1 : P.{w,v})) ⊆
      {p : P.{w,v} | value p t = 0} := by
  apply closure_minimal _ closed_translation_zero
  have h : Subgroup.closure
      {x : P.{w,v} | ∃ s ∈ connectedComponent (1 : P.{w,v}), ∃ t ∈ connectedComponent (1 : P.{w,v}),
        ⁅s, t⁆ = x} = ⊥ := by
    apply Subgroup.closure_eq_bot_iff.mpr
    rintro _ ⟨p, hp, q, hq, rfl⟩
    exact commutator_component_eq_one hp hq
  rw [h]
  intro p hp
  have hp' : p = 1 := Subgroup.mem_bot.mp hp
  exact hp' ▸ one_t

private theorem counterexample :
    algebraicCommutator (connectedComponent (1 : P.{w,v})) (connectedComponent (1 : P.{w,v})) ≠
      connectedComponentIn (algebraicCommutator (Set.univ : Set P.{w,v}) Set.univ) 1 := by
  intro h
  have hx := translation_derived_component (1 : K.{w})
  rw [← h] at hx
  have hz := derived_component_zero hx
  exact one_ne_zero ((translation_t 1).symm.trans hz)

end

end AffineCounterexample

open AffineCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_339990.main) := by
  intro h
  exact counterexample (h (ULift ℚ) (ULift A₀))
