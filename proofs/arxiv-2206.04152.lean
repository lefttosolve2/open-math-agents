import OMAStatements.S_arxiv_2206_04152

open scoped Pointwise

theorem OMA.solution : type_of% @OMA.S_arxiv_2206_04152.main := by
  classical
  intro G _ A S T _ hS _ hf
  let : A.FiniteIndex := hf
  let : Fintype (G ⧸ A) := Fintype.ofFinite (G ⧸ A)
  have hex (q : G ⧸ A) : ∃ l : List G,
      (∀ x ∈ l, x ∈ S ∨ x⁻¹ ∈ S) ∧ (QuotientGroup.mk l.prod : G ⧸ A) = q := by
    have hmem : q.out ∈ Submonoid.closure ((S : Set G) ∪ (S : Set G)⁻¹) := by
      rw [← Subgroup.closure_toSubmonoid, hS]
      trivial
    obtain ⟨l, hl, hp⟩ := Submonoid.exists_list_of_mem_closure hmem
    refine ⟨l, fun x hx ↦ hl x hx, ?_⟩
    rw [hp]
    exact Quotient.out_eq q
  choose word hword hquot using hex
  let N := Finset.univ.sup (fun q ↦ (word q).length)
  refine ⟨N, ?_⟩
  intro v w
  let q : G ⧸ A := QuotientGroup.mk (v⁻¹ * w)
  refine ⟨word q, hword q, Finset.le_sup (f := fun q ↦ (word q).length) (Finset.mem_univ q), ?_⟩
  let a := (v⁻¹ * w)⁻¹ * (word q).prod
  have ha : a ∈ A := QuotientGroup.eq.1 (hquot q).symm
  exact ⟨a, ha, by simp [a, mul_assoc]⟩
