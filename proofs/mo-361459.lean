import OMAStatements.S_mo_361459

open Polynomial
open scoped TensorProduct

noncomputable section

namespace OMA.P_mo_361459

private abbrev k := ZMod 2
private abbrev Poly := Polynomial k

private def cusp : Subalgebra k Poly :=
  Algebra.adjoin k ({X ^ 2, X ^ 3} : Set Poly)

private abbrev A := ↥cusp

private def a : A := ⟨X ^ 2, Algebra.subset_adjoin (by simp)⟩
private def b : A := ⟨X ^ 3, Algebra.subset_adjoin (by simp)⟩

private instance : Algebra.FiniteType k A :=
  Algebra.FiniteType.adjoin_of_finite ((Set.finite_singleton _).insert _)

private theorem a_ne_zero : a ≠ 0 := by
  intro h
  exact pow_ne_zero 2 X_ne_zero (congrArg Subtype.val h)

private theorem coeff_one_zero (p : Poly) (hx : p ∈ cusp) : p.coeff 1 = 0 := by
  change p ∈ Algebra.adjoin k ({X ^ 2, X ^ 3} : Set Poly) at hx
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl <;> simp [coeff_X_pow]
  | algebraMap c => simp
  | add y z _ _ hy hz => simp [hy, hz]
  | mul y z _ _ hy hz => simp [mul_coeff_one, hy, hz]

/-- In characteristic two, all polynomial squares belong to the cusp algebra. -/
private theorem square_mem (p : Poly) : p ^ 2 ∈ cusp := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    change frobenius Poly 2 (p + q) ∈ cusp
    rw [map_add]
    exact cusp.add_mem hp hq
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial, mul_pow, ← pow_mul, mul_comm n 2, pow_mul]
    exact cusp.mul_mem (cusp.pow_mem (cusp.algebraMap_mem c) _) (cusp.pow_mem a.property _)

private theorem cusp_dim : ringKrullDim A = 1 := by
  let f := PrimeSpectrum.comap (algebraMap A Poly)
  have : Algebra.IsIntegral A Poly := ⟨fun p => by
    apply IsIntegral.of_pow (n := 2) (by decide)
    exact isIntegral_algebraMap (x := (⟨p ^ 2, square_mem p⟩ : A))⟩
  have hf : Function.Surjective f := Algebra.IsIntegral.comap_surjective A Poly
  have hle (P Q : PrimeSpectrum Poly) : f P ≤ f Q ↔ P ≤ Q := by
    refine ⟨?_, fun h => Ideal.comap_mono h⟩
    intro h p hp
    let x : A := ⟨p ^ 2, square_mem p⟩
    have hx : x ∈ (f P).asIdeal := P.asIdeal.pow_mem_of_mem hp 2 (by decide)
    exact Q.isPrime.mem_of_pow_mem 2 (h hx)
  let e : PrimeSpectrum Poly ≃o PrimeSpectrum A :=
    { Equiv.ofBijective f ⟨fun P Q h =>
        le_antisymm ((hle P Q).mp h.le) ((hle Q P).mp h.ge), hf⟩ with
      map_rel_iff' := hle _ _ }
  calc
    ringKrullDim A = ringKrullDim Poly := (Order.krullDim_eq_of_orderIso e).symm
    _ = 1 := by rw [Polynomial.ringKrullDim_of_isNoetherianRing,
      ringKrullDim_eq_zero_of_field, zero_add]

private theorem b_not_mem : b ∉ Ideal.span ({a} : Set A) := by
  intro h
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.mp h
  have hp : (q : Poly) * X ^ 2 = X ^ 3 := congrArg Subtype.val hq
  have heq := congrArg (fun p : Poly => p.coeff (1 + 2)) hp
  rw [coeff_mul_X_pow, coeff_one_zero _ q.property] at heq
  norm_num [coeff_X_pow] at heq

private theorem cusp_relation : b ^ 2 = a ^ 3 := by
  apply Subtype.ext
  change (X ^ 3 : Poly) ^ 2 = (X ^ 2) ^ 3
  ring

section SquareZero

variable {R : Type} [CommRing R] (a : R)

private abbrev M := R ⧸ Ideal.span ({a} : Set R)
private abbrev Ext := TrivSqZeroExt R (M a)
private def fstHom : Ext a →+* R := (TrivSqZeroExt.fstHom R R (M a)).toRingHom

private instance : Module.Finite R (Ext a) := by
  let e : (R × M a) ≃ₗ[R] Ext a :=
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun x => (x.fst, x.snd)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact Module.Finite.equiv e

private theorem surj_spectrum : Function.Surjective (PrimeSpectrum.comap (algebraMap R (Ext a))) := by
  intro P
  refine ⟨PrimeSpectrum.comap (fstHom a) P, ?_⟩
  rw [← PrimeSpectrum.comap_comp_apply]
  have h : (fstHom a).comp (algebraMap R (Ext a)) = RingHom.id R := by ext x; rfl
  rw [h, PrimeSpectrum.comap_id]

private theorem a_annihilates (m : M a) : a • m = 0 := by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective m
  have ha : Ideal.Quotient.mk (Ideal.span ({a} : Set R)) a = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self a)
  change Ideal.Quotient.mk (Ideal.span ({a} : Set R)) a * Ideal.Quotient.mk (Ideal.span ({a} : Set R)) r = 0
  rw [ha, zero_mul]

variable [IsDomain R]

private theorem minimal_eq_ker {P : Ideal (Ext a)} [P.IsPrime]
    (hP : P ∈ minimalPrimes (Ext a)) : P = RingHom.ker (fstHom a) := by
  have hker : (RingHom.ker (fstHom a)).IsPrime :=
    Ideal.comap_isPrime (fstHom a) (K := (⊥ : Ideal R))
  have hle : RingHom.ker (fstHom a) ≤ P := by
    intro x hx
    have hfst : x.fst = 0 := hx
    have hsq : x ^ 2 = 0 := by
      ext <;> simp [pow_two, TrivSqZeroExt.snd_mul, hfst]
    exact (inferInstance : P.IsPrime).mem_of_pow_mem 2 (hsq ▸ P.zero_mem)
  exact le_antisymm (hP.2 ⟨hker, bot_le⟩ hle) hle

/-- The square-zero summand vanishes upon localization at the minimal prime. -/
private theorem generically_reduced (ha : a ≠ 0) (P : Ideal (Ext a)) [P.IsPrime]
    (hP : P ∈ minimalPrimes (Ext a)) : IsReduced (Localization.AtPrime P) := by
  let g : Ext a →+* FractionRing R := (algebraMap R (FractionRing R)).comp (fstHom a)
  have hu (s : P.primeCompl) : IsUnit (g s) := by
    apply isUnit_iff_ne_zero.mpr
    intro hz
    have hs : (s : Ext a) ∈ RingHom.ker (fstHom a) :=
      IsFractionRing.injective R (FractionRing R) (hz.trans (map_zero _).symm)
    exact s.property ((minimal_eq_ker a hP).symm ▸ hs)
  let f : Localization.AtPrime P →+* FractionRing R := IsLocalization.lift hu
  constructor
  intro z hz
  have hzero : f z = 0 := (hz.map f).eq_zero
  obtain ⟨⟨x, s⟩, hxs⟩ := IsLocalization.surj P.primeCompl z
  have hx : x.fst = 0 := by
    have heq := congrArg f hxs
    change f (z * algebraMap (Ext a) (Localization.AtPrime P) s) = f (algebraMap (Ext a) (Localization.AtPrime P) x) at heq
    rw [f.map_mul, hzero, zero_mul, show f (algebraMap (Ext a) (Localization.AtPrime P) x) = g x from
      IsLocalization.lift_eq hu x] at heq
    exact IsFractionRing.injective R (FractionRing R) (heq.symm.trans (map_zero _).symm)
  have hnot : (TrivSqZeroExt.inl a : Ext a) ∈ P.primeCompl := by
    change (TrivSqZeroExt.inl a : Ext a) ∉ P
    rw [minimal_eq_ker a hP]
    exact ha
  have hx0 : algebraMap (Ext a) (Localization.AtPrime P) x = 0 := by
    apply (IsLocalization.map_eq_zero_iff P.primeCompl (Localization.AtPrime P) x).mpr
    refine ⟨⟨TrivSqZeroExt.inl a, hnot⟩, ?_⟩
    ext
    · simp [hx]
    · simp [TrivSqZeroExt.snd_mul, a_annihilates a]
  change z * algebraMap (Ext a) (Localization.AtPrime P) s = algebraMap (Ext a) (Localization.AtPrime P) x at hxs
  rw [hx0] at hxs
  exact (IsLocalization.map_units (Localization.AtPrime P) s).mul_left_eq_zero.mp hxs

/-- The class of b survives in the square-zero summand and vanishes after base change. -/
private theorem not_injective (b : R) (ha₀ : a ≠ 0) (hab : b ^ 2 = a ^ 3)
    (hb : b ∉ Ideal.span ({a} : Set R)) : ¬ Function.Injective
    (fun x : Ext a => x ⊗ₜ[R] (1 : integralClosure R (FractionRing R))) := by
  let K := FractionRing R
  let B := integralClosure R K
  let t : K := algebraMap R K b / algebraMap R K a
  have ha : algebraMap R K a ≠ 0 := fun h =>
    ha₀ (IsFractionRing.injective R K (h.trans (map_zero _).symm))
  have ht : t ^ 2 = algebraMap R K a := by
    dsimp [t]
    rw [div_pow, div_eq_iff (pow_ne_zero 2 ha), ← map_pow, hab, map_pow]
    ring
  have hint : IsIntegral R t := by
    apply IsIntegral.of_pow (n := 2) (by decide)
    rw [ht]
    exact isIntegral_algebraMap
  let z : B := ⟨t, hint⟩
  have hz : algebraMap R B b = a • z := by
    apply Subtype.ext
    simp only [Algebra.smul_def, Subalgebra.coe_mul, Subalgebra.coe_algebraMap]
    change algebraMap R K b = algebraMap R K a * t
    dsimp [t]
    rw [mul_comm, div_mul_cancel₀ _ ha]
  let v : Ext a := TrivSqZeroExt.inr (1 : M a)
  have hva : a • v = 0 := by
    ext <;> simp [v, a_annihilates a]
  have hvb : b • v ≠ 0 := by
    intro h
    have hm : b • (1 : M a) = 0 := congrArg TrivSqZeroExt.snd h
    have hmem : Ideal.Quotient.mk (Ideal.span ({a} : Set R)) b = 0 := by
      simpa [Algebra.smul_def] using hm
    exact hb (Ideal.Quotient.eq_zero_iff_mem.mp hmem)
  intro hinj
  apply hvb
  apply hinj
  change (b • v) ⊗ₜ[R] (1 : B) = (0 : Ext a) ⊗ₜ[R] (1 : B)
  calc
    _ = v ⊗ₜ[R] (b • (1 : B)) := TensorProduct.smul_tmul b v 1
    _ = v ⊗ₜ[R] (a • z) := by rw [Algebra.smul_def, mul_one, hz]
    _ = _ := by rw [← TensorProduct.smul_tmul, hva, TensorProduct.zero_tmul,
      TensorProduct.zero_tmul]

end SquareZero

end OMA.P_mo_361459

open OMA.P_mo_361459

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_361459.main) := by
  intro h
  exact not_injective a b a_ne_zero cusp_relation b_not_mem
    (h k A (Ext a) cusp_dim (surj_spectrum a) (generically_reduced a a_ne_zero))
