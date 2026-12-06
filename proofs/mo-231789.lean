import OMAStatements.S_mo_231789

open OMA.S_mo_231789

private theorem eval_eq_constantCoeff_along {k : Type*} [Field k] {n : ℕ}
    (p v : Fin (n + 1) → k) (f : MvPolynomial (Fin (n + 1)) k) :
    MvPolynomial.eval p f = Polynomial.constantCoeff (along p v f) := by
  have h : Polynomial.constantCoeff.comp (along p v) = MvPolynomial.eval p := by
    ext a <;> simp [along]
  exact (DFunLike.congr_fun h f).symm

theorem OMA.solution : type_of% @OMA.S_mo_231789.main := by
  intro k _ _ n q equations generalPoints hHom hIrred _ _ hDvd hLines f hf
  have hqDegree : q.totalDegree = 2 := hHom.totalDegree hIrred.ne_zero
  suffices h : ∀ g : MvPolynomial (Fin (n + 1)) k,
      (∀ p ∈ generalPoints, ∃ v, along p v q ≠ 0 ∧ along p v g = 0) → g = 0 by
    apply h f
    intro p hp
    obtain ⟨v, hq, hvanish⟩ := hLines p hp
    exact ⟨v, hq, hvanish f hf⟩
  intro g
  induction g using (measure MvPolynomial.totalDegree).wf.induction with
  | h g ih =>
    intro hg
    by_contra hgnz
    obtain ⟨r, rfl⟩ := hDvd g fun p hp => by
      obtain ⟨v, _, hvanish⟩ := hg p hp
      rw [eval_eq_constantCoeff_along p v, hvanish, map_zero]
    have hrnz : r ≠ 0 := right_ne_zero_of_mul hgnz
    have hlt : r.totalDegree < (q * r).totalDegree := by
      rw [MvPolynomial.totalDegree_mul_of_isDomain hIrred.ne_zero hrnz, hqDegree]
      omega
    apply hrnz (ih r hlt ?_)
    intro p hp
    obtain ⟨v, hq, hvanish⟩ := hg p hp
    rw [map_mul] at hvanish
    exact ⟨v, hq, (mul_eq_zero.mp hvanish).resolve_left hq⟩
