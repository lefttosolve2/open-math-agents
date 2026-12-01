import OMAStatements.S_mo_146824

theorem OMA.solution : type_of% @OMA.S_mo_146824.main := by
  intro E F _ _ _ _ _ _ P hdim N hbar hdesc
  constructor
  · intro hnonneg
    have norm_snd_le (p : P) : ‖(p : E × F).2‖ ≤ ‖(p : E × F).1‖ := by
      have h := hnonneg (N.mkQ p)
      rw [hdesc] at h
      exact le_of_sq_le_sq (sub_nonneg.mp h) (norm_nonneg _)
    let first : P →ₗ[ℂ] E := (LinearMap.fst ℂ E F).comp P.subtype
    have first_injective : Function.Injective first := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro p (hx : (p : E × F).1 = 0)
      have hy : (p : E × F).2 = 0 := by
        apply norm_le_zero_iff.mp
        simpa [hx] using norm_snd_le p
      exact Subtype.ext (Prod.ext hx hy)
    let e : P ≃ₗ[ℂ] E := LinearEquiv.ofBijective first
      ⟨first_injective, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp
        first_injective⟩
    let A : E →ₗ[ℂ] F := (LinearMap.snd ℂ E F).comp (P.subtype.comp e.symm.toLinearMap)
    have first_symm (x : E) : (e.symm x : E × F).1 = x := e.apply_symm_apply x
    refine ⟨A, fun x => ?_, fun x y => ?_⟩
    · change ‖(e.symm x : E × F).2‖ ≤ ‖x‖
      simpa only [first_symm] using norm_snd_le (e.symm x)
    · constructor
      · intro hxy
        let p : P := ⟨(x, y), hxy⟩
        have hp : e.symm x = p := e.symm_apply_apply p
        change y = (e.symm x : E × F).2
        rw [hp]
      · rintro rfl
        have hpair : (e.symm x : E × F) = (x, A x) := Prod.ext (first_symm x) rfl
        rw [← hpair]
        exact (e.symm x).property
  · rintro ⟨A, hnorm, hgraph⟩ z
    obtain ⟨p, rfl⟩ := N.mkQ_surjective z
    rw [hdesc]
    have hy := (hgraph (p : E × F).1 (p : E × F).2).mp p.property
    rw [hy]
    exact sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) (hnorm _) 2)
