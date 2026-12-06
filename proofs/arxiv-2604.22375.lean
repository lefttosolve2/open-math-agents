import OMAStatements.S_arxiv_2604_22375

-- Problem: Visibly Pushdown Languages in Groups
-- Upstream: formal-conjectures statements/arxiv-2604.22375.lean:0 (declaration OMA.S_arxiv_2604_22375.main)
-- Credit: @AscentSB (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_22375.main := by
  intro G _ S _ _ hsurj
  set φ := FreeMonoid.lift ((↑) : S → G) with hφ
  set L : Language S := {w | φ (FreeMonoid.ofList w) = 1} with hL
  have hev : ∀ w u : List S, φ (FreeMonoid.ofList (w ++ u)) =
      φ (FreeMonoid.ofList w) * φ (FreeMonoid.ofList u) := by
    intro w u; rw [FreeMonoid.ofList_append, map_mul]
  have hq : ∀ w : List S, L.leftQuotient w = {u | φ (FreeMonoid.ofList w) * φ (FreeMonoid.ofList u) = 1} := by
    intro w; ext u; rw [Language.mem_leftQuotient]
    show φ (FreeMonoid.ofList (w ++ u)) = 1 ↔ _
    rw [hev]; rfl
  have word : ∀ g : G, ∃ w : List S, φ (FreeMonoid.ofList w) = g := by
    intro g; obtain ⟨m, hm⟩ := hsurj g
    exact ⟨FreeMonoid.toList m, by simpa using hm⟩
  constructor
  · intro hreg
    have hfin := hreg.finite_range_leftQuotient
    have := hfin.to_subtype
    choose w hw using word
    refine Finite.of_injective (fun g => (⟨L.leftQuotient (w g), w g, rfl⟩ : Set.range L.leftQuotient)) ?_
    intro g h hgh
    have e := congrArg Subtype.val hgh
    simp only at e
    rw [hq, hq] at e
    have hu : w g⁻¹ ∈ {u | φ (FreeMonoid.ofList (w g)) * φ (FreeMonoid.ofList u) = 1} := by
      simp [hw]
    rw [e] at hu
    change φ (FreeMonoid.ofList (w h)) * φ (FreeMonoid.ofList (w g⁻¹)) = 1 at hu
    rw [hw, hw] at hu
    exact (mul_inv_eq_one.mp hu).symm
  · intro hG
    apply Language.IsRegular.of_finite_range_leftQuotient
    apply (Set.finite_range (fun g : G => ({u | g * φ (FreeMonoid.ofList u) = 1} : Language S))).subset
    rintro _ ⟨w, rfl⟩
    exact ⟨φ (FreeMonoid.ofList w), (hq w).symm⟩
