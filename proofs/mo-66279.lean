import OMAStatements.S_mo_66279
import Mathlib

open CategoryTheory CategoryTheory.Limits

universe u

/-- Any map coequalizing the kernel pair of the quotient map kills the ideal. -/
lemma OMA.mo66279_key (A : Type u) [CommRing A] (I : Ideal A)
    (s : Cofork (pullback.fst (OMA.S_mo_66279.q A I) (OMA.S_mo_66279.q A I))
      (pullback.snd (OMA.S_mo_66279.q A I) (OMA.S_mo_66279.q A I)))
    (a : A) (ha : a ∈ I) : s.π.hom a = 0 := by
  have h : CommRingCat.ofHom (Polynomial.evalRingHom a) ≫ OMA.S_mo_66279.q A I =
      CommRingCat.ofHom (Polynomial.evalRingHom (0 : A)) ≫ OMA.S_mo_66279.q A I := by
    apply CommRingCat.hom_ext
    apply Polynomial.ringHom_ext
    · intro r
      simp
    · simp [Ideal.Quotient.eq_zero_iff_mem.mpr ha]
  have h2 : CommRingCat.ofHom (Polynomial.evalRingHom a) ≫ s.π =
      CommRingCat.ofHom (Polynomial.evalRingHom (0 : A)) ≫ s.π := by
    calc CommRingCat.ofHom (Polynomial.evalRingHom a) ≫ s.π
        = (pullback.lift _ _ h ≫ pullback.fst _ _) ≫ s.π := by rw [pullback.lift_fst]
      _ = pullback.lift _ _ h ≫ (pullback.fst _ _ ≫ s.π) := by rw [Category.assoc]
      _ = pullback.lift _ _ h ≫ (pullback.snd _ _ ≫ s.π) := by rw [s.condition]
      _ = (pullback.lift _ _ h ≫ pullback.snd _ _) ≫ s.π := by rw [Category.assoc]
      _ = CommRingCat.ofHom (Polynomial.evalRingHom (0 : A)) ≫ s.π := by rw [pullback.lift_snd]
  have h3 := congrArg (fun φ => φ.hom Polynomial.X) h2
  simpa using h3

theorem OMA.solution : type_of% @OMA.S_mo_66279.main := by
  intro A _ I
  refine ⟨Cofork.IsColimit.mk _
    (fun s => CommRingCat.ofHom
      (Ideal.Quotient.lift I s.π.hom (fun a ha => OMA.mo66279_key A I s a ha))) ?_ ?_⟩
  · intro s
    apply CommRingCat.hom_ext
    ext x
    simp
  · intro s m hm
    apply CommRingCat.hom_ext
    apply Ideal.Quotient.ringHom_ext
    ext x
    have h := congrArg (fun φ => φ.hom x) hm
    simpa using h
