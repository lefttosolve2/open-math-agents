import OMAStatements.S_mo_514827

-- R and N -> Q are Q-linearly equivalent (both of rank continuum); N -> Q acts faithfully on N x Q by
-- translating the second coordinate, and N x Q is in bijection with N, so the kernel is trivial.
theorem OMA.solution : type_of% @OMA.S_mo_514827.main := by
  obtain ⟨E⟩ := nonempty_linearEquiv_of_rank_eq (M₁ := ℕ → ℚ) (by rw [Real.rank_rat_real, rank_fun_infinite]; simp)
  let D := Denumerable.eqv (ℕ × ℚ)
  refine ⟨MonoidHom.mk' (fun x => D.permCongr (Equiv.prodCongrRight fun n => Equiv.addRight (E x.toAdd n))) fun x y => by
    ext
    simp [Equiv.prodCongrRight]
    ring, (Set.countable_singleton 1).mono fun x hx => ?_⟩
  have := fun n => DFunLike.congr_fun hx (D (n, 0))
  simp at this
  simpa using E.map_eq_zero_iff.1 (funext this)
