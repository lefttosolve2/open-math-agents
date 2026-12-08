import OMAStatements.S_mo_219726
import Mathlib

open OMA.S_mo_219726

universe u

theorem OMA.hI {k : Type u} [Field k] {n : ℕ} (es : Set (MvPolynomial (Fin n) k))
    {R : Type u} [CommRing R] [Algebra k R] (x : Solutions es R) :
    ∀ a ∈ Ideal.span es, MvPolynomial.aeval (R := k) x.1 a = 0 := fun a ha =>
  (Ideal.span_le (I := RingHom.ker (MvPolynomial.aeval (R := k) x.1))).2 x.2 ha

theorem OMA.rep (k : Type u) [Field k] (n : ℕ) (es : Set (MvPolynomial (Fin n) k)) :
    ∃ e : ∀ (R : Type u) [CommRing R] [Algebra k R],
        ((MvPolynomial (Fin n) k ⧸ Ideal.span es) →ₐ[k] R) ≃ Solutions es R,
      ∀ (R T : Type u) [CommRing R] [Algebra k R] [CommRing T] [Algebra k T]
        (f : R →ₐ[k] T) (g : (MvPolynomial (Fin n) k ⧸ Ideal.span es) →ₐ[k] R),
        e T (f.comp g) = mapSolutions es f (e R g) := by
  let mk := Ideal.Quotient.mkₐ k (Ideal.span es)
  have hmk : ∀ p ∈ es, mk p = 0 := fun p hp =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span hp)
  refine ⟨fun R _ _ =>
    { toFun := fun g => ⟨fun i => g (mk (MvPolynomial.X i)), fun p hp => by
        have hcomp : MvPolynomial.aeval (fun i => g (mk (MvPolynomial.X i))) = g.comp mk :=
          MvPolynomial.algHom_ext fun i => by simp
        rw [hcomp, AlgHom.comp_apply, hmk p hp, map_zero]⟩
      invFun := fun x => Ideal.Quotient.liftₐ (Ideal.span es) (MvPolynomial.aeval (R := k) x.1)
        (OMA.hI es x)
      left_inv := fun g => by
        apply Ideal.Quotient.algHom_ext
        apply MvPolynomial.algHom_ext
        intro i
        simp only [AlgHom.comp_apply, mk, Ideal.Quotient.mkₐ_eq_mk]
        erw [Ideal.Quotient.lift_mk]
        simp [mk]
      right_inv := fun x => by
        apply Subtype.ext
        funext i
        exact (AlgHom.congr_fun (Ideal.Quotient.liftₐ_comp (Ideal.span es)
          (MvPolynomial.aeval (R := k) x.1) (OMA.hI es x)) (MvPolynomial.X i)).trans
          (MvPolynomial.aeval_X x.1 i) }, ?_⟩
  intro R T _ _ _ _ f g
  rfl

theorem OMA.solution : type_of% @OMA.S_mo_219726.main := by
  intro k _ n m E F es fs A B
  obtain ⟨Φ, hΦ⟩ := OMA.rep k n es
  obtain ⟨Ψ, hΨ⟩ := OMA.rep k m fs
  refine ⟨⟨Φ, hΦ⟩, ?_⟩
  rintro ⟨ε, hε⟩
  obtain ⟨u, hu⟩ := (Ψ A).surjective (ε A (Φ A (AlgHom.id k A)))
  obtain ⟨v, hv⟩ := ((Φ B).trans (ε B)).surjective (Ψ B (AlgHom.id k B))
  have key (R : Type _) [CommRing R] [Algebra k R] (g : A →ₐ[k] R) :
      Ψ R (g.comp u) = ε R (Φ R g) := by
    rw [hΨ, hu, ← hε, ← hΦ, AlgHom.comp_id]
  have hvu : v.comp u = AlgHom.id k B := (Ψ B).injective (by rw [key]; exact hv)
  refine ⟨AlgEquiv.ofAlgHom v u hvu (((Φ A).trans (ε A)).injective ?_)⟩
  change ε A (Φ A (u.comp v)) = ε A (Φ A (AlgHom.id k A))
  rw [← hu, ← key, AlgHom.comp_assoc, hvu, AlgHom.comp_id]
