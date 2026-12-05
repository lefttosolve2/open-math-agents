import OMAStatements.S_mo_219726
import Mathlib

open OMA.S_mo_219726
universe u

private noncomputable def represent {k : Type u} [Field k] {n : ℕ}
    (E : Set (MvPolynomial (Fin n) k)) (R : Type u) [CommRing R] [Algebra k R] :
    ((MvPolynomial (Fin n) k ⧸ Ideal.span E) →ₐ[k] R) ≃ Solutions E R := by
  let q := Ideal.Quotient.mkₐ k (Ideal.span E)
  have ev (g : (MvPolynomial (Fin n) k ⧸ Ideal.span E) →ₐ[k] R) :
      MvPolynomial.aeval (fun i => g (q (MvPolynomial.X i))) = g.comp q := by
    ext i
    simp
  refine { toFun := fun g => ⟨fun i => g (q (MvPolynomial.X i)), ?_⟩
           invFun := fun x => Ideal.Quotient.liftₐ (Ideal.span E) (MvPolynomial.aeval x.val) ?_
           left_inv := ?_
           right_inv := ?_ }
  · intro p hp
    rw [ev]
    change g (Ideal.Quotient.mk _ p) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span hp), map_zero]
  · intro p hp
    have h : Ideal.span E ≤ RingHom.ker (MvPolynomial.aeval x.val) := Ideal.span_le.mpr (fun p hp => x.property p hp)
    exact h hp
  · intro g
    apply AlgHom.ext
    intro a
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    change MvPolynomial.aeval (fun i => g (q (MvPolynomial.X i))) p = g (q p)
    rw [ev]
    rfl
  · intro x
    apply Subtype.ext
    funext i
    change MvPolynomial.aeval x.val (MvPolynomial.X i) = x.val i
    simp

private theorem represent_natural {k : Type u} [Field k] {n : ℕ}
    (E : Set (MvPolynomial (Fin n) k)) (R T : Type u)
    [CommRing R] [Algebra k R] [CommRing T] [Algebra k T]
    (f : R →ₐ[k] T) (g : (MvPolynomial (Fin n) k ⧸ Ideal.span E) →ₐ[k] R) :
    represent E T (f.comp g) = mapSolutions E f (represent E R g) := rfl

theorem OMA.solution : type_of% @OMA.S_mo_219726.main := by
  intro k hk n m E F es fs A B
  let a := represent es
  let b := represent fs
  refine ⟨⟨a, represent_natural _⟩, ?_⟩
  rintro ⟨e, he⟩
  let d (R : Type _) [CommRing R] [Algebra k R] : (A →ₐ[k] R) ≃ (B →ₐ[k] R) :=
    ((a R).trans (e R)).trans (b R).symm
  have hd (R T : Type _) [CommRing R] [Algebra k R] [CommRing T] [Algebra k T]
      (f : R →ₐ[k] T) (g : A →ₐ[k] R) : d T (f.comp g) = f.comp (d R g) := by
    apply (b T).injective
    change (b T) ((b T).symm (e T (a T (f.comp g)))) = b T (f.comp (d R g))
    rw [Equiv.apply_symm_apply, represent_natural, he, represent_natural]
    congr 1
    exact ((b R).apply_symm_apply (e R (a R g))).symm
  let h : B →ₐ[k] A := d A (AlgHom.id k A)
  let j : A →ₐ[k] B := (d B).symm (AlgHom.id k B)
  have hj : j.comp h = AlgHom.id k B := by
    simpa [h, j] using (hd A B j (AlgHom.id k A)).symm
  have hh : h.comp j = AlgHom.id k A := by
    apply (d A).injective
    rw [hd B A h j]
    change h.comp (d B ((d B).symm (AlgHom.id k B))) = h
    simp
  exact ⟨AlgEquiv.ofAlgHom j h hj hh⟩
