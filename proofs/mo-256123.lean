import OMAStatements.S_mo_256123

open LinearMap

theorem OMA.solution : type_of% @OMA.S_mo_256123.main := by
  intro R _
  constructor
  · intro h I a
    refine ⟨fun ha b hb => hb a ha, ?_⟩
    intro hAnn
    by_contra ha
    let p : Submodule R R := I
    let f : R →ₗ[R] R ⧸ p := p.mkQ.comp (mulRight R a)
    have hf : f ≠ 0 := by
      intro e
      have t := LinearMap.congr_fun e (1 : R)
      exact ha ((Submodule.Quotient.mk_eq_zero _).mp (by simpa [f, p] using t))
    obtain ⟨q, hq⟩ := h I R f 0 hf
    let b := q (p.mkQ 1)
    have once (x : R) : q (p.mkQ x) = x * b := by
      change q (p.mkQ x) = x • q (p.mkQ 1)
      rw [← map_smul, ← map_smul]
      simp
    have hb (x : R) (hx : x ∈ I) : x * b = 0 := by
      rw [← once, show p.mkQ x = 0 from (Submodule.Quotient.mk_eq_zero _).mpr hx, map_zero]
    apply hq
    apply LinearMap.ext
    intro x
    have he : q (p.mkQ a) = 0 := (once a).trans (hAnn b hb)
    change q (p.mkQ (x * a)) = q 0
    rw [← smul_eq_mul, map_smul, map_smul, he, smul_zero, map_zero]
  · intro h I M _ _ f g hfg
    classical
    obtain ⟨y, hy⟩ : ∃ y, f y ≠ g y := by
      by_contra! hn
      exact hfg (LinearMap.ext hn)
    let p : Submodule R R := I
    obtain ⟨a, ha⟩ := p.mkQ_surjective (f y - g y)
    have ha' : a ∉ I := fun hmem => hy (sub_eq_zero.mp
      (ha.symm.trans ((Submodule.Quotient.mk_eq_zero _).mpr hmem)))
    obtain ⟨b, hb, hne⟩ : ∃ b, (∀ x ∈ I, x * b = 0) ∧ a * b ≠ 0 := by
      by_contra! hh
      exact ha' ((h I a).mpr hh)
    let q := p.liftQ (mulRight R b) (fun x hx => hb x hx)
    refine ⟨q, fun he => hne ?_⟩
    have hh := LinearMap.congr_fun he y
    change q (f y) = q (g y) at hh
    change q (p.mkQ a) = 0
    rw [ha, map_sub, hh, sub_self]
