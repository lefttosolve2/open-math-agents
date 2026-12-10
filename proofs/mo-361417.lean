import OMAStatements.S_mo_361417

open OMA.S_mo_361417
open TrivSqZeroExt

namespace OMA.P_mo_361417

abbrev A := Polynomial ℂ
abbrev M := A ⧸ RingHom.ker (Polynomial.constantCoeff (R := ℂ))
abbrev R := TrivSqZeroExt A M

lemma mem_nil (r : R) : r ∈ nilradical R ↔ r.fst = 0 := by
  rw [mem_nilradical, isNilpotent_iff_isNilpotent_fst, isNilpotent_iff_eq_zero]

lemma nil_eq : nilradical R = kerIdeal A M := by
  ext r
  rw [mem_nil]
  rfl

lemma X_smul (m : M) : (Polynomial.X : A) • m = 0 := by
  have h : (algebraMap A M) Polynomial.X = 0 := by
    change Ideal.Quotient.mk (RingHom.ker (Polynomial.constantCoeff (R := ℂ))) Polynomial.X = 0
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    change Polynomial.constantCoeff (Polynomial.X : A) = 0
    simp [Polynomial.constantCoeff]
  rw [Algebra.smul_def, h, zero_mul]

lemma X_not_nil : (inl Polynomial.X : R) ∉ nilradical R := by
  rw [mem_nil, fst_inl]
  exact Polynomial.X_ne_zero

lemma X_mul_nil (r : R) (hr : r ∈ nilradical R) :
    (inl Polynomial.X : R) * r = 0 := by
  have hr' := (mem_nil r).mp hr
  have he : r = inr r.snd := by
    ext <;> simp [hr']
  rw [he, inl_mul_inr, X_smul, inr_zero]

lemma generic_reduced [hp : (nilradical R).IsPrime] :
    IsReduced (Localization.AtPrime (nilradical R)) := by
  let S := (nilradical R).primeCompl
  let L := Localization.AtPrime (nilradical R)
  change IsReduced L
  constructor
  intro z hz
  obtain ⟨n, hn⟩ := hz
  obtain ⟨⟨r, s⟩, hs⟩ := IsLocalization.surj S z
  have hpow := congrArg (fun a : L => a ^ n) hs
  simp only [mul_pow, hn, zero_mul, ← map_pow] at hpow
  obtain ⟨t, ht⟩ := (IsLocalization.map_eq_zero_iff S L (r ^ n)).mp hpow.symm
  have ht' := congrArg TrivSqZeroExt.fst ht
  simp only [fst_mul, fst_pow, fst_zero] at ht'
  have ht0 : (t : R).fst ≠ 0 := fun h => t.property ((mem_nil _).mpr h)
  have hrpow : r.fst ^ n = 0 := (mul_eq_zero.mp ht').resolve_left ht0
  have hr : r ∈ nilradical R := (mem_nil r).mpr (IsNilpotent.eq_zero ⟨n, hrpow⟩)
  have hz0 : algebraMap R L r = 0 :=
    (IsLocalization.map_eq_zero_iff S L r).mpr
      ⟨⟨inl Polynomial.X, X_not_nil⟩, X_mul_nil r hr⟩
  rw [hz0] at hs
  apply (IsLocalization.map_units L s).mul_left_inj.mp
  simpa only [zero_mul] using hs

lemma embedded : ∃ p ∈ associatedPrimes R R, p ≠ nilradical R := by
  let f := (fstHom ℂ A M)
  let g := Polynomial.constantCoeff.comp f.toRingHom
  let p := RingHom.ker g
  have hp : p.IsPrime := RingHom.ker_isPrime g
  have hcolon : p = (⊥ : Submodule R R).colon {inr (1 : M)} := by
    ext r
    rw [Submodule.mem_colon_singleton, Submodule.mem_bot, smul_eq_mul]
    change Polynomial.constantCoeff r.fst = 0 ↔ r * inr (1 : M) = 0
    have hmul : r * inr (1 : M) = inr ((algebraMap A M) r.fst) := by
      ext
      · simp
      · simp [Algebra.smul_def, MulOpposite.op_zero]
    rw [hmul, ← inr_zero (R := A), (inr_injective (R := A)).eq_iff]
    change Polynomial.constantCoeff r.fst = 0 ↔ Ideal.Quotient.mk (RingHom.ker (Polynomial.constantCoeff (R := ℂ))) r.fst = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    rfl
  refine ⟨p, ⟨hp, inr (1 : M), ?_⟩, ?_⟩
  · rw [← hcolon, hp.radical]
  · intro he
    apply X_not_nil
    rw [← he]
    change Polynomial.constantCoeff (Polynomial.X : A) = 0
    simp [Polynomial.constantCoeff]

end OMA.P_mo_361417

open OMA.P_mo_361417

theorem OMA.solution : type_of% @OMA.S_mo_361417.main := by
  classical
  letI : Module.Finite A R := inferInstanceAs (Module.Finite A (A × M))
  have hft : Algebra.FiniteType ℂ R :=
    Algebra.FiniteType.trans (S := A) inferInstance inferInstance
  letI hp : (nilradical R).IsPrime := by
    rw [nil_eq]
    exact RingHom.ker_isPrime (fstHom A A M)
  let f := fstHom ℂ A M
  have hk : nilradical R = RingHom.ker f := nil_eq
  have hf : Function.Surjective f := fst_surjective
  let e : (R ⧸ nilradical R) ≃ₐ[ℂ] A :=
    (Ideal.quotientEquivAlgOfEq ℂ hk).trans (Ideal.quotientKerAlgEquivOfSurjective hf)
  let s := (inlAlgHom ℂ A M).comp e.toAlgHom
  have hs : ∀ a, Ideal.Quotient.mk (nilradical R) (s a) = a := by
    have he : ∀ r : R, e (Ideal.Quotient.mk (nilradical R) r) = f r := by
      intro r
      simp only [e, AlgEquiv.trans_apply, Ideal.quotientEquivAlgOfEq_mk,
        Ideal.quotientKerAlgEquivOfSurjective_mk]
    intro a
    apply e.injective
    rw [he]
    rfl
  refine ⟨R, inferInstance, inferInstance, hft, hp, generic_reduced, embedded, ⟨e⟩, s, hs, ?_, ?_⟩
  · constructor
    · rw [Submodule.disjoint_def]
      rintro x ⟨a, rfl⟩ hx
      change s a ∈ nilradical R at hx
      have h := Ideal.Quotient.eq_zero_iff_mem.mpr hx
      rw [hs] at h
      change s a = 0
      rw [h, map_zero]
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      rw [Submodule.mem_sup]
      refine ⟨s (Ideal.Quotient.mk (nilradical R) x), ⟨_, rfl⟩,
        x - s (Ideal.Quotient.mk (nilradical R) x), ?_, ?_⟩
      · change _ ∈ nilradical R
        apply Ideal.Quotient.eq_zero_iff_mem.mp
        rw [map_sub, hs, sub_self]
      · abel
  · rw [nil_eq, kerIdeal_sq]
