import OMAStatements.S_mo_66279

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_66279.main := by
  intro A _ I
  -- elements of the ideal are killed by every cofork
  have key : ∀ s : Cofork (pullback.fst (OMA.S_mo_66279.q A I) (OMA.S_mo_66279.q A I))
      (pullback.snd (OMA.S_mo_66279.q A I) (OMA.S_mo_66279.q A I)),
      ∀ x ∈ I, s.π.hom x = 0 := by
    intro s x hx
    let u : CommRingCat.of (Polynomial A) ⟶ CommRingCat.of A :=
      CommRingCat.ofHom (Polynomial.evalRingHom x)
    let v : CommRingCat.of (Polynomial A) ⟶ CommRingCat.of A :=
      CommRingCat.ofHom (Polynomial.evalRingHom 0)
    have huv : u ≫ OMA.S_mo_66279.q A I = v ≫ OMA.S_mo_66279.q A I := by
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro p
      change Ideal.Quotient.mk I (p.eval x) = Ideal.Quotient.mk I (p.eval 0)
      rw [Ideal.Quotient.eq]
      have hd := Polynomial.sub_dvd_eval_sub x 0 p
      rw [sub_zero] at hd
      exact Ideal.mem_of_dvd _ hd hx
    let l := pullback.lift u v huv
    have h1 : (pullback.fst (OMA.S_mo_66279.q A I) (OMA.S_mo_66279.q A I)).hom
        (l.hom Polynomial.X) = x := by
      have := congrArg (fun φ => φ.hom (Polynomial.X : Polynomial A))
        (pullback.lift_fst u v huv)
      simpa [u] using this
    have h2 : (pullback.snd (OMA.S_mo_66279.q A I) (OMA.S_mo_66279.q A I)).hom
        (l.hom Polynomial.X) = 0 := by
      have := congrArg (fun φ => φ.hom (Polynomial.X : Polynomial A))
        (pullback.lift_snd u v huv)
      simpa [v] using this
    have hc := congrArg (fun φ => φ.hom (l.hom Polynomial.X)) s.condition
    simp only [CommRingCat.comp_apply] at hc
    rw [h1, h2, map_zero] at hc
    exact hc
  refine ⟨Cofork.IsColimit.mk' _ fun s => ?_⟩
  refine ⟨CommRingCat.ofHom (Ideal.Quotient.lift I s.π.hom (key s)), ?_, ?_⟩
  · ext a
    simp [OMA.S_mo_66279.q]
  · intro m hm
    ext a
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    have := congrArg (fun φ => φ.hom a) hm
    simpa [OMA.S_mo_66279.q] using this
