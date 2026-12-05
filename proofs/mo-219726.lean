import OMAStatements.S_mo_219726
import Mathlib

namespace OMA.S_mo_219726
universe u

private noncomputable def repEquiv {k : Type u} [CommRing k] {n : ℕ}
    (S : Set (MvPolynomial (Fin n) k))
    (R : Type u) [CommRing R] [Algebra k R] :
    ((MvPolynomial (Fin n) k ⧸ Ideal.span S) →ₐ[k] R) ≃ Solutions S R where
  toFun g :=
    ⟨fun i => g (Ideal.Quotient.mk (Ideal.span S) (MvPolynomial.X i)), by
      intro p hp
      have hcomp : MvPolynomial.aeval (fun i => g (Ideal.Quotient.mk (Ideal.span S) (MvPolynomial.X i))) =
          g.comp (Ideal.Quotient.mkₐ k (Ideal.span S)) := by
        apply MvPolynomial.algHom_ext
        intro i
        simp
      rw [hcomp]
      change g (Ideal.Quotient.mk (Ideal.span S) p) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span hp), map_zero]⟩
  invFun x :=
    Ideal.Quotient.liftₐ (Ideal.span S) (MvPolynomial.aeval x.val) (by
      intro p hp
      have hker : Ideal.span S ≤ RingHom.ker (MvPolynomial.aeval x.val).toRingHom := by
        rw [Ideal.span_le]
        intro q hq
        exact x.property q hq
      exact hker hp)
  left_inv g := by
    apply AlgHom.ext
    intro y
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hcomp : MvPolynomial.aeval (fun i => g (Ideal.Quotient.mk (Ideal.span S) (MvPolynomial.X i))) =
        g.comp (Ideal.Quotient.mkₐ k (Ideal.span S)) := by
      apply MvPolynomial.algHom_ext
      intro i
      simp
    change (MvPolynomial.aeval fun i => g (Ideal.Quotient.mk (Ideal.span S) (MvPolynomial.X i))) p =
      g (Ideal.Quotient.mk (Ideal.span S) p)
    rw [hcomp]
    rfl
  right_inv x := by
    apply Subtype.ext
    funext i
    change MvPolynomial.aeval x.val (MvPolynomial.X i) = x.val i
    exact MvPolynomial.aeval_X x.val i

private lemma repEquiv_nat {k : Type u} [CommRing k] {n : ℕ}
    (S : Set (MvPolynomial (Fin n) k))
    (R T : Type u) [CommRing R] [Algebra k R] [CommRing T] [Algebra k T]
    (f : R →ₐ[k] T) (g : (MvPolynomial (Fin n) k ⧸ Ideal.span S) →ₐ[k] R) :
    repEquiv S T (f.comp g) = mapSolutions S f (repEquiv S R g) := by
  apply Subtype.ext
  funext i
  rfl

end OMA.S_mo_219726

theorem OMA.solution : type_of% @OMA.S_mo_219726.main := by
  intro k _ n m E F
  dsimp only
  set es : Set (MvPolynomial (Fin n) k) := ↑E
  set fs : Set (MvPolynomial (Fin m) k) := ↑F
  set A := MvPolynomial (Fin n) k ⧸ Ideal.span es
  set B := MvPolynomial (Fin m) k ⧸ Ideal.span fs
  refine ⟨⟨fun R _ _ => OMA.S_mo_219726.repEquiv es R,
    fun R T _ _ _ _ f g => OMA.S_mo_219726.repEquiv_nat es R T f g⟩, ?_⟩
  rintro ⟨e, he⟩
  let η : ∀ (R : Type _) [CommRing R] [Algebra k R], (A →ₐ[k] R) ≃ (B →ₐ[k] R) :=
    fun R _ _ => (OMA.S_mo_219726.repEquiv es R).trans ((e R).trans (OMA.S_mo_219726.repEquiv fs R).symm)
  have hη_nat : ∀ (R T : Type _) [CommRing R] [Algebra k R] [CommRing T] [Algebra k T]
      (f : R →ₐ[k] T) (g : A →ₐ[k] R), η T (f.comp g) = f.comp (η R g) := by
    intro R T _ _ _ _ f g
    apply (OMA.S_mo_219726.repEquiv fs T).injective
    rw [OMA.S_mo_219726.repEquiv_nat]
    simp only [η, Equiv.trans_apply, Equiv.apply_symm_apply]
    rw [OMA.S_mo_219726.repEquiv_nat, he]
  have hη_symm_nat : ∀ (R T : Type _) [CommRing R] [Algebra k R] [CommRing T] [Algebra k T]
      (f : R →ₐ[k] T) (h : B →ₐ[k] R), (η T).symm (f.comp h) = f.comp ((η R).symm h) := by
    intro R T _ _ _ _ f h
    apply (η T).injective
    rw [Equiv.apply_symm_apply, hη_nat, Equiv.apply_symm_apply]
  let φ : B →ₐ[k] A := η A (AlgHom.id k A)
  let ψ : A →ₐ[k] B := (η B).symm (AlgHom.id k B)
  have hψφ : ψ.comp φ = AlgHom.id k B := by
    change ψ.comp (η A (AlgHom.id k A)) = AlgHom.id k B
    rw [← hη_nat, AlgHom.comp_id]
    exact (η B).apply_symm_apply (AlgHom.id k B)
  have hφψ : φ.comp ψ = AlgHom.id k A := by
    change φ.comp ((η B).symm (AlgHom.id k B)) = AlgHom.id k A
    rw [← hη_symm_nat, AlgHom.comp_id]
    exact (η A).symm_apply_apply (AlgHom.id k A)
  exact ⟨{ toFun := ψ
           invFun := φ
           left_inv := fun a => congrArg (fun f : A →ₐ[k] A => f a) hφψ
           right_inv := fun b => congrArg (fun f : B →ₐ[k] B => f b) hψφ
           map_mul' := ψ.map_mul
           map_add' := ψ.map_add
           commutes' := ψ.commutes }⟩
