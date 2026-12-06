import OMAStatements.S_mo_490555
import Mathlib.Data.ZMod.QuotientRing

namespace OMA.S_mo_490555

universe u

noncomputable section

private lemma test_eps : testMap (DualNumber.eps : DualNumber ℤ) = 0 := rfl

private def evalEps (R : Type u) [CommRing R] (a : R) (ha : a * a = 0) :
    DualNumber ℤ →+* R :=
  (DualNumber.lift (R := ℤ) (A := ℤ) (B := R)
    ⟨(Algebra.ofId ℤ R, a), ha, fun _ => mul_comm _ _⟩).toRingHom

private lemma evalEps_apply (R : Type u) [CommRing R] (a : R) (ha : a * a = 0) :
    evalEps R a ha (DualNumber.eps : DualNumber ℤ) = a :=
  DualNumber.lift_apply_eps _

private lemma dual_ext {R : Type*} [CommRing R] {a b : DualNumber ℤ →+* R}
    (h : a (DualNumber.eps : DualNumber ℤ) = b DualNumber.eps) : a = b :=
  DualNumber.ringHom_ext (Subsingleton.elim _ _) h

private def squareOf {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (x : R) (hx : x * x = 0) (hf : f x = 0) : Square testMap f where
  top := evalEps R x hx
  bottom := Int.castRingHom S
  comm := by
    apply dual_ext
    change f (evalEps R x hx DualNumber.eps) = (Int.castRingHom S) (testMap DualNumber.eps)
    rw [evalEps_apply, hf, test_eps, map_zero]

private lemma top_square_zero (s : Square testMap inputMap) :
    s.top DualNumber.eps * s.top DualNumber.eps = 0 := by
  rw [← map_mul, DualNumber.eps_mul_eps, map_zero]

private lemma first_kills_square_zero :
    ∀ a : ZMod 8, a * a = 0 → firstMap a = 0 := by
  decide +kernel

private def quotientLift (D : Type) [CommRing D] (h : (4 : D) = 0) :
    ZMod 4 →+* D :=
  (Ideal.Quotient.lift (Ideal.span {(4 : ℤ)}) (Int.castRingHom D)
      (by
        have hker : Ideal.span {(4 : ℤ)} ≤ RingHom.ker (Int.castRingHom D) := by
          apply Ideal.span_le.mpr
          intro x hx
          have h4 : x = (4 : ℤ) := Set.mem_singleton_iff.mp hx
          subst x
          apply RingHom.mem_ker.mpr
          simpa using h
        intro x hx
        exact RingHom.mem_ker.mp (hker hx))).comp (Int.quotientSpanNatEquivZMod 4).symm.toRingHom

private theorem oneStep : IsOneStep testMap inputMap firstMap secondMap := by
  refine ⟨RingHom.ext_zmod _ _, fun _ => Int.castRingHom _, ?_, ?_⟩
  · intro s
    constructor
    · apply dual_ext
      change firstMap (s.top DualNumber.eps) = (Int.castRingHom (ZMod 4)) (testMap DualNumber.eps)
      rw [test_eps, map_zero]
      exact first_kills_square_zero _ (top_square_zero s)
    · exact Subsingleton.elim _ _
  · intro D _ g v hv
    have x4 : (4 : ZMod 8) * 4 = 0 := by decide +kernel
    have f4 : inputMap 4 = 0 := by decide +kernel
    let s := squareOf inputMap 4 x4 f4
    have hfun := DFunLike.congr_fun (hv s) (DualNumber.eps : DualNumber ℤ)
    change g (evalEps (ZMod 8) 4 x4 DualNumber.eps) = (v s) (testMap DualNumber.eps) at hfun
    rw [evalEps_apply, test_eps, map_zero] at hfun
    have h4 : (4 : D) = 0 := by simpa only [map_ofNat] using hfun
    refine ⟨quotientLift D h4, ⟨RingHom.ext_zmod _ _, fun _ => Subsingleton.elim _ _⟩, ?_⟩
    intro h _
    exact RingHom.ext_zmod _ _

private theorem noLift : ∃ s : Square testMap secondMap, ¬ HasLift s := by
  have x2 : (2 : ZMod 4) * 2 = 0 := by decide +kernel
  have f2 : secondMap 2 = 0 := by decide +kernel
  let s := squareOf secondMap 2 x2 f2
  refine ⟨s, ?_⟩
  rintro ⟨h, hh, _⟩
  have he := DFunLike.congr_fun hh (DualNumber.eps : DualNumber ℤ)
  change h (testMap DualNumber.eps) = evalEps (ZMod 4) 2 x2 DualNumber.eps at he
  rw [test_eps, map_zero, evalEps_apply] at he
  exact (by decide : (0 : ZMod 4) ≠ 2) he

theorem solution : IsOneStep testMap inputMap firstMap secondMap ∧
      ∃ s : Square testMap secondMap, ¬ HasLift s :=
  ⟨oneStep, noLift⟩

end

end OMA.S_mo_490555

theorem OMA.solution : type_of% @OMA.S_mo_490555.main := OMA.S_mo_490555.solution
