import OMAStatements.S_mo_458697
import Mathlib

open CategoryTheory Opposite

namespace OMA.P_mo_458697

lemma int_jacobson : IsJacobsonRing ℤ := by
  rw [isJacobsonRing_iff_prime_eq]
  intro P hP
  by_cases hbot : P = ⊥
  · subst hbot
    refine le_antisymm ?_ Ideal.le_jacobson
    intro n hn
    rw [Ideal.jacobson, Ideal.mem_sInf] at hn
    rw [Ideal.mem_bot]
    obtain ⟨p, hp1, hp2⟩ := Nat.exists_infinite_primes (n.natAbs + 1)
    have hmax : (Ideal.span {(p : ℤ)}).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hp2).irreducible
    have hmem : n ∈ Ideal.span {(p : ℤ)} := hn ⟨bot_le, hmax⟩
    rw [Ideal.mem_span_singleton, Int.natCast_dvd] at hmem
    have := Nat.eq_zero_of_dvd_of_lt hmem (by omega)
    exact Int.natAbs_eq_zero.mp this
  · have := hP.isMaximal hbot
    exact Ideal.jacobson_eq_self_of_isMaximal

lemma subsingleton_of_rat (R : Type) [CommRing R] [Algebra.FiniteType ℤ R] (h : ℚ →+* R) :
    Subsingleton R := by
  by_contra hns
  rw [not_subsingleton_iff_nontrivial] at hns
  obtain ⟨m, hm⟩ := Ideal.exists_maximal R
  let _ : Field (R ⧸ m) := Ideal.Quotient.field m
  have hft : Algebra.FiniteType ℤ (R ⧸ m) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℤ m) (Ideal.Quotient.mkₐ_surjective ℤ m)
  have := int_jacobson
  have hfin : Module.Finite ℤ (R ⧸ m) := finite_of_finite_type_of_isJacobsonRing ℤ (R ⧸ m)
  have hint : Algebra.IsIntegral ℤ (R ⧸ m) := Algebra.IsIntegral.of_finite ℤ (R ⧸ m)
  have hinj : Function.Injective ((Ideal.Quotient.mk m).comp h) := RingHom.injective _
  have hcz : CharZero (R ⧸ m) := charZero_of_injective_ringHom hinj
  have hinj2 : Function.Injective (algebraMap ℤ (R ⧸ m)) := (algebraMap ℤ (R ⧸ m)).injective_int
  exact Int.not_isField (isField_of_isIntegral_of_isField hinj2 (Field.toIsField _))

end OMA.P_mo_458697

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_458697.main) := by
  rintro ⟨_, hfaith⟩
  let A : CommRingCat.{0} := CommRingCat.of ℚ
  let B : CommRingCat.{0} := CommRingCat.of (Polynomial ℚ)
  let f : B ⟶ A := CommRingCat.ofHom (Polynomial.evalRingHom 0)
  let g : B ⟶ A := CommRingCat.ofHom (Polynomial.evalRingHom 1)
  have key : OMA.S_mo_458697.F.map f.op = OMA.S_mo_458697.F.map g.op := by
    ext R h
    have hR : Algebra.FinitePresentation ℤ R.obj := R.property
    have hss : Subsingleton R.obj :=
      OMA.P_mo_458697.subsingleton_of_rat R.obj (CommRingCat.Hom.hom h)
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    exact hss.elim _ _
  have h1 : f.op = g.op := hfaith.map_injective key
  have h2 : f = g := Quiver.Hom.op_inj h1
  have h3 := congrArg (fun φ => φ.hom Polynomial.X) h2
  have h4 : Polynomial.eval (0 : ℚ) (Polynomial.X : Polynomial ℚ) = Polynomial.eval 1 Polynomial.X := h3
  rw [Polynomial.eval_X, Polynomial.eval_X] at h4
  exact zero_ne_one h4
