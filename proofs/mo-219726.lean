import OMAStatements.S_mo_219726
import Mathlib.Tactic

/-!
# Proof for MathOverflow 219726: Representability and Yoneda rigidity for affine `k`-schemes

Proves `OMA.S_mo_219726.main`:
1. The functor `R ↦ (MvPolynomial (Fin n) k ⧸ Ideal.span es →ₐ[k] R)` is naturally isomorphic
   to `R ↦ Solutions es R` via evaluation at the coordinate generators `mk (X i)` and
   `Ideal.Quotient.liftₐ`.
2. Any natural equivalence `Solutions es R ≃ Solutions fs R` across all commutative `k`-algebras
   `R` induces a natural equivalence `(A →ₐ[k] R) ≃ (B →ₐ[k] R)`, hence an algebra
   isomorphism `A ≃ₐ[k] B` by the Yoneda lemma.
-/

namespace OMA.P_mo_219726

open OMA.S_mo_219726

universe u

section Representability

variable {k : Type u} [Field k] {n : ℕ} (es : Set (MvPolynomial (Fin n) k))

private noncomputable def repEquiv (R : Type u) [CommRing R] [Algebra k R] :
    ((MvPolynomial (Fin n) k ⧸ Ideal.span es) →ₐ[k] R) ≃ Solutions es R where
  toFun g :=
    ⟨fun i => g (Ideal.Quotient.mkₐ k (Ideal.span es) (MvPolynomial.X i)), by
      intro p hp
      have haeval : MvPolynomial.aeval
          (fun i => g (Ideal.Quotient.mkₐ k (Ideal.span es) (MvPolynomial.X i))) =
          g.comp (Ideal.Quotient.mkₐ k (Ideal.span es)) := by
        apply MvPolynomial.algHom_ext
        intro i
        simp
      rw [haeval]
      change g (Ideal.Quotient.mk (Ideal.span es) p) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span hp), map_zero]⟩
  invFun x :=
    Ideal.Quotient.liftₐ (Ideal.span es) (MvPolynomial.aeval x.val) fun p hp => by
      change p ∈ RingHom.ker (MvPolynomial.aeval x.val).toRingHom
      exact Ideal.span_le.mpr (fun q hq => x.property q hq) hp
  left_inv g := by
    apply AlgHom.ext
    intro q
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
    change (Ideal.Quotient.lift (Ideal.span es)
      (MvPolynomial.aeval fun i =>
        g (Ideal.Quotient.mkₐ k (Ideal.span es) (MvPolynomial.X i))).toRingHom _)
      (Ideal.Quotient.mk (Ideal.span es) p) = g (Ideal.Quotient.mk (Ideal.span es) p)
    rw [Ideal.Quotient.lift_mk]
    have haeval : MvPolynomial.aeval
        (fun i => g (Ideal.Quotient.mkₐ k (Ideal.span es) (MvPolynomial.X i))) =
        g.comp (Ideal.Quotient.mkₐ k (Ideal.span es)) := by
      apply MvPolynomial.algHom_ext
      intro i
      simp
    change (MvPolynomial.aeval _) p = _
    rw [haeval]
    rfl
  right_inv x := by
    apply Subtype.ext
    funext i
    change (Ideal.Quotient.lift (Ideal.span es) (MvPolynomial.aeval x.val).toRingHom _)
      (Ideal.Quotient.mk (Ideal.span es) (MvPolynomial.X i)) = x.val i
    rw [Ideal.Quotient.lift_mk]
    exact MvPolynomial.aeval_X x.val i

private lemma repEquiv_natural (R T : Type u) [CommRing R] [Algebra k R]
    [CommRing T] [Algebra k T] (f : R →ₐ[k] T)
    (g : (MvPolynomial (Fin n) k ⧸ Ideal.span es) →ₐ[k] R) :
    repEquiv es T (f.comp g) = mapSolutions es f (repEquiv es R g) := by
  apply Subtype.ext
  funext i
  rfl

end Representability

lemma part1 (k : Type u) [Field k] (n : ℕ) (es : Set (MvPolynomial (Fin n) k)) :
    ∃ e : ∀ (R : Type u) [CommRing R] [Algebra k R],
        ((MvPolynomial (Fin n) k ⧸ Ideal.span es) →ₐ[k] R) ≃ Solutions es R,
      ∀ (R T : Type u) [CommRing R] [Algebra k R] [CommRing T] [Algebra k T]
        (f : R →ₐ[k] T) (g : (MvPolynomial (Fin n) k ⧸ Ideal.span es) →ₐ[k] R),
        e T (f.comp g) = mapSolutions es f (e R g) :=
  ⟨fun R _ _ => repEquiv es R, fun R T _ _ _ _ f g => repEquiv_natural es R T f g⟩

lemma part2 (k : Type u) [Field k] (n m : ℕ)
    (es : Set (MvPolynomial (Fin n) k)) (fs : Set (MvPolynomial (Fin m) k)) :
    (∃ e : ∀ (R : Type u) [CommRing R] [Algebra k R], Solutions es R ≃ Solutions fs R,
      ∀ (R T : Type u) [CommRing R] [Algebra k R] [CommRing T] [Algebra k T]
        (f : R →ₐ[k] T) (x : Solutions es R),
        e T (mapSolutions es f x) = mapSolutions fs f (e R x)) →
      Nonempty ((MvPolynomial (Fin n) k ⧸ Ideal.span es) ≃ₐ[k]
        (MvPolynomial (Fin m) k ⧸ Ideal.span fs)) := by
  rintro ⟨e, he_nat⟩
  let A := MvPolynomial (Fin n) k ⧸ Ideal.span es
  let B := MvPolynomial (Fin m) k ⧸ Ideal.span fs
  let Φ (R : Type u) [CommRing R] [Algebra k R] : (A →ₐ[k] R) ≃ (B →ₐ[k] R) :=
    (repEquiv es R).trans ((e R).trans (repEquiv fs R).symm)
  have hΦ_nat : ∀ (R T : Type u) [CommRing R] [Algebra k R] [CommRing T] [Algebra k T]
      (f : R →ₐ[k] T) (g : A →ₐ[k] R),
      Φ T (f.comp g) = f.comp (Φ R g) := by
    intro R T _ _ _ _ f g
    dsimp [Φ]
    rw [repEquiv_natural es R T f g, he_nat R T f (repEquiv es R g)]
    apply (repEquiv fs T).injective
    rw [Equiv.apply_symm_apply, repEquiv_natural fs R T f ((repEquiv fs R).symm (e R (repEquiv es R g))),
      Equiv.apply_symm_apply]
  let phi : B →ₐ[k] A := Φ A (AlgHom.id k A)
  let psi : A →ₐ[k] B := (Φ B).symm (AlgHom.id k B)
  have h_comp1 : phi.comp psi = AlgHom.id k A := by
    apply (Φ A).injective
    rw [hΦ_nat B A phi psi, Equiv.apply_symm_apply]
    rfl
  have h_comp2 : psi.comp phi = AlgHom.id k B := by
    have h := hΦ_nat A B psi (AlgHom.id k A)
    rw [AlgHom.comp_id] at h
    have hpsi : Φ B psi = AlgHom.id k B := Equiv.apply_symm_apply (Φ B) (AlgHom.id k B)
    rw [hpsi] at h
    exact h.symm
  exact ⟨AlgEquiv.ofAlgHom psi phi h_comp2 h_comp1⟩

end OMA.P_mo_219726

/-- Proves representability and Yoneda rigidity for affine `k`-algebras (`OMA.S_mo_219726.main`). -/
theorem OMA.solution : type_of% @OMA.S_mo_219726.main := by
  intro k _ n m E F
  exact ⟨OMA.P_mo_219726.part1 k n ↑E, OMA.P_mo_219726.part2 k n m ↑E ↑F⟩
