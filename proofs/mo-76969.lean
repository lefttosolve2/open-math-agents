import OMAStatements.S_mo_76969

open ContinuousMap Set

theorem OMA.solution : type_of% @OMA.S_mo_76969.main := by
  let s := ({OnePoint.infty} : Set (OnePoint ℕ))ᶜ
  let I := idealOfSet ℂ s
  have hClosed : IsClosed (I : Set C(OnePoint ℕ, ℂ)) := idealOfSet_closed ℂ s
  refine ⟨I, hClosed, ?_, ?_⟩
  · intro hdense
    have hm : (1 : C(OnePoint ℕ, ℂ)) ∈ I := by
      change (1 : C(OnePoint ℕ, ℂ)) ∈ (I : Set C(OnePoint ℕ, ℂ))
      rw [← hClosed.closure_eq, hdense.closure_eq]
      trivial
    have h1 := (mem_idealOfSet.mp hm) (x := OnePoint.infty) (by simp [s])
    exact one_ne_zero h1
  · intro g hg
    have hz (x : OnePoint ℕ) (hx : x ∈ s) : g x = 0 := by
      have hi : setOfIdeal I = s := setOfIdeal_ofSet_of_isOpen ℂ isOpen_compl_singleton
      obtain ⟨f, hf, hfx⟩ := mem_setOfIdeal.mp (hi ▸ hx : x ∈ setOfIdeal I)
      have he := congrArg (fun p : C(OnePoint ℕ, ℂ) => p x) (hg f hf)
      simp only [coe_mul, Pi.mul_apply, star_apply, coe_zero, Pi.zero_apply] at he
      exact (mul_eq_zero.mp he).resolve_left (by simpa using hfx)
    have hd : Dense s := by
      unfold s
      rw [OnePoint.compl_infty]
      exact OnePoint.denseRange_coe
    have hsub : s ⊆ {x : OnePoint ℕ | g x = 0} := hz
    have hc : IsClosed {x : OnePoint ℕ | g x = 0} :=
      isClosed_eq g.continuous continuous_const
    ext x
    simp only [coe_zero, Pi.zero_apply]
    exact (closure_minimal hsub hc) (hd x)
