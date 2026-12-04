import OMAStatements.S_arxiv_2410_21057

theorem OMA.solution : type_of% @OMA.S_arxiv_2410_21057.main := by
  intro P N _ _ _ _ _ _ _ _ γPlus γMinus hPlus hMinus
  let F := OMA.S_arxiv_2410_21057.fixedSpace γPlus γMinus
  have mem_fixed (z : P × N) :
      z ∈ F ↔ z.1 = -(γMinus z.2) ∧ z.2 = γPlus z.1 := by
    unfold F OMA.S_arxiv_2410_21057.fixedSpace
    rw [LinearMap.mem_ker]
    change ((-(γMinus z.2), γPlus z.1) : P × N) - z = 0 ↔ _
    rw [sub_eq_zero]
    constructor
    · intro h
      exact ⟨(congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩
    · rintro ⟨h₁, h₂⟩
      exact Prod.ext h₁.symm h₂.symm
  have mem_plus (z : P × N) : z ∈ F ↔ z.2 = γPlus z.1 := by
    rw [mem_fixed]
    refine ⟨And.right, fun h => ⟨?_, h⟩⟩
    rw [h, hPlus, neg_neg]
  have mem_minus (z : P × N) : z ∈ F ↔ z.1 = -(γMinus z.2) := by
    rw [mem_fixed]
    refine ⟨And.left, fun h => ⟨h, ?_⟩⟩
    rw [h, map_neg, hMinus, neg_neg]
  let πPlus : F ≃ₗ[ℝ] P :=
    { toLinearMap := (LinearMap.fst ℝ P N).comp F.subtype
      invFun := fun x => ⟨(x, γPlus x), (mem_plus _).2 rfl⟩
      left_inv := fun z => Subtype.ext (Prod.ext rfl ((mem_plus _).1 z.property).symm)
      right_inv := fun _ => rfl }
  let πMinus : F ≃ₗ[ℝ] N :=
    { toLinearMap := (LinearMap.snd ℝ P N).comp F.subtype
      invFun := fun y => ⟨(-(γMinus y), y), (mem_minus _).2 rfl⟩
      left_inv := fun z => Subtype.ext (Prod.ext ((mem_minus _).1 z.property).symm rfl)
      right_inv := fun _ => rfl }
  exact ⟨Set.ext mem_plus, Set.ext mem_minus, πPlus, πMinus, fun _ => rfl, fun _ => rfl⟩
