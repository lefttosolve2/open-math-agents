import OMAStatements.S_mo_357689

open MvPolynomial OMA.S_mo_357689

theorem OMA.solution : type_of% @OMA.S_mo_357689.main := by
  intro K _ n m d orders points
  let J := jet orders points
  let P := restrictTotalDegree (Fin n) K d
  let s : Set (Fin n →₀ ℕ) := {a | a.sum (fun _ e => e) ≤ d}
  have hspan : Submodule.span K ((fun a => J (monomial a 1)) '' s) = P.map J := by
    change _ = (restrictSupport K s).map J
    rw [restrictSupport_eq_span, Submodule.map_span, Set.image_image]
  have hdim : Module.finrank K (Fin m → K) = m := by simp
  change (∀ values : Fin m → K, ∃ p, p.totalDegree ≤ d ∧ J p = values) ↔
    Module.finrank K (Submodule.span K ((fun a => J (monomial a 1)) '' s)) = m
  rw [hspan]
  constructor
  · intro h
    have htop : P.map J = ⊤ := by
      apply eq_top_iff.mpr
      intro v _
      obtain ⟨p, hdeg, hp⟩ := h v
      exact Submodule.mem_map.mpr ⟨p, (mem_restrictTotalDegree (Fin n) d p).mpr hdeg, hp⟩
    rw [htop, finrank_top, hdim]
  · intro h v
    have htop : P.map J = ⊤ := Submodule.eq_top_of_finrank_eq (h.trans hdim.symm)
    have hv : v ∈ P.map J := htop.symm ▸ Submodule.mem_top
    obtain ⟨p,hp,he⟩ := Submodule.mem_map.mp hv
    exact ⟨p, (mem_restrictTotalDegree (Fin n) d p).mp hp, he⟩
