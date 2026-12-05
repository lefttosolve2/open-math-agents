import OMAStatements.S_mo_66279
import Mathlib

/-!
A cofork `s` of the kernel pair kills `I`: the subring `B` of pairs `(x, y)` with the same image
in `A ⧸ I` maps to the pullback, so `s.π x = s.π y` on `B`, and `(a, 0) ∈ B` for `a ∈ I`.
Hence `s.π` factors through `Ideal.Quotient.lift`, uniquely since `mk` is surjective.
-/

open CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_66279.main := by
  intro A _ I
  have key : ∀ s : Cofork (pullback.fst (OMA.S_mo_66279.q A I) (OMA.S_mo_66279.q A I))
      (pullback.snd (OMA.S_mo_66279.q A I) (OMA.S_mo_66279.q A I)), ∀ a ∈ I, s.π.hom a = 0 := by
    intro s a ha
    let B : Subring (A × A) := ((Ideal.Quotient.mk I).comp (RingHom.fst A A)).eqLocus
      ((Ideal.Quotient.mk I).comp (RingHom.snd A A))
    let g₁ : CommRingCat.of B ⟶ CommRingCat.of A := CommRingCat.ofHom ((RingHom.fst A A).comp B.subtype)
    let g₂ : CommRingCat.of B ⟶ CommRingCat.of A := CommRingCat.ofHom ((RingHom.snd A A).comp B.subtype)
    have hg : g₁ ≫ OMA.S_mo_66279.q A I = g₂ ≫ OMA.S_mo_66279.q A I := by
      ext x
      exact x.2
    have h2 : g₁ ≫ s.π = g₂ ≫ s.π := by
      calc g₁ ≫ s.π = pullback.lift g₁ g₂ hg ≫ pullback.fst _ _ ≫ s.π := by
            rw [pullback.lift_fst_assoc]
        _ = pullback.lift g₁ g₂ hg ≫ pullback.snd _ _ ≫ s.π := by rw [s.condition]
        _ = g₂ ≫ s.π := by rw [pullback.lift_snd_assoc]
    have hmem : ((a, 0) : A × A) ∈ B := by
      show Ideal.Quotient.mk I a = Ideal.Quotient.mk I 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
    have h3 := congrArg (fun m => m.hom ⟨(a, 0), hmem⟩) h2
    have h4 : s.π.hom a = s.π.hom 0 := h3
    rw [h4, map_zero]
  refine ⟨Cofork.IsColimit.mk _
    (fun s => CommRingCat.ofHom (Ideal.Quotient.lift I s.π.hom (key s))) ?_ ?_⟩
  · intro s
    ext a
    rfl
  · intro s m hm
    ext x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective (I := I) x
    exact congrArg (fun f => f.hom a) hm
