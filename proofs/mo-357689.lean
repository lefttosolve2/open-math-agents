import OMAStatements.S_mo_357689

open OMA.S_mo_357689 MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_357689.main := by
  intro K _ n m d orders points
  classical
  let source : Submodule K (MvPolynomial (Fin n) K) :=
    { carrier := {p | p.totalDegree ≤ d}
      zero_mem' := by simp
      add_mem' := fun hp hq => le_trans (totalDegree_add _ _) (max_le hp hq)
      smul_mem' := fun c p hp => le_trans (totalDegree_smul_le c p) hp }
  let f := jet orders points
  let columns := (fun a : Fin n →₀ ℕ => f (monomial a 1)) ''
    {a | a.sum (fun _ e => e) ≤ d}
  have hmap : source.map f = Submodule.span K columns := by
    apply le_antisymm
    · rintro v ⟨p, hp, rfl⟩
      have hdeg : p.totalDegree ≤ d := hp
      change f p ∈ Submodule.span K columns
      rw [congrArg f p.as_sum]
      rw [map_sum]
      apply Submodule.sum_mem
      intro a ha
      have hcol : f (monomial a 1) ∈ Submodule.span K columns :=
        Submodule.subset_span ⟨a, (le_totalDegree ha).trans hdeg, rfl⟩
      simpa only [← map_smul, ← (monomial a).map_smul, smul_eq_mul, mul_one]
        using (Submodule.span K columns).smul_mem (coeff a p) hcol
    · apply Submodule.span_le.mpr
      rintro _ ⟨a, ha, rfl⟩
      exact ⟨monomial a 1, (totalDegree_monomial_le a 1).trans ha, rfl⟩
  have htop : (∀ values, ∃ p, p.totalDegree ≤ d ∧ f p = values) ↔
      source.map f = ⊤ := by
    constructor
    · intro h
      apply top_unique
      intro v _
      exact h v
    · intro h v
      have hv : v ∈ source.map f := by simp [h]
      exact hv
  rw [htop, hmap]
  simpa using (Submodule.eq_top_iff_finrank_eq (W := Submodule.span K columns))
