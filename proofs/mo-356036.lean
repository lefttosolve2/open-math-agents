import OMAStatements.S_mo_356036

open OMA.S_mo_356036

private def translationLift (r : ℝ) : CircleDiffeoLift where
  map :=
    { toEquiv :=
        { toFun := fun x : ℝ => x + r
          invFun := fun x : ℝ => x - r
          left_inv := by
            intro x
            dsimp
            ring
          right_inv := by
            intro x
            dsimp
            ring }
      map_rel_iff' := by simp }
  smooth := by
    change ContDiff ℝ _ (fun x : ℝ => x + r)
    exact contDiff_id.add contDiff_const
  smoothInverse := by
    change ContDiff ℝ _ (fun x : ℝ => x - r)
    exact contDiff_id.sub contDiff_const
  commuteInt := by
    intro t k
    change t + (k : ℝ) + r = t + r + (k : ℝ)
    ring

theorem OMA.solution : type_of% @OMA.S_mo_356036.main := by
  intro n X _ _ _ _ _ _ c _ h
  rcases h with ⟨m, b, hm, hb⟩
  let T : SingularSimplex X 1 → CircleDiffeoLift :=
    fun e => translationLift ((b e : ℝ) / (m : ℝ))
  have key : ∀ (s : SingularSimplex X 2) (t : ℝ),
      (T (face 2 s)).map ((T (face 0 s)).map t) =
        (T (face 1 s)).map t + (c s : ℝ) := by
    intro s t
    change t + (b (face 0 s) : ℝ) / (m : ℝ) +
        (b (face 2 s) : ℝ) / (m : ℝ) =
      t + (b (face 1 s) : ℝ) / (m : ℝ) + (c s : ℝ)
    have hreal := congrArg (fun z : ℤ => (z : ℝ)) (hb s).symm
    simp only [coboundaryOne] at hreal
    push_cast at hreal
    have hm0 : (m : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt hm)
    field_simp [hm0]
    linear_combination hreal
  let B : FoliatedCircleBundle X :=
    { transport := T
      triangle := fun s => ⟨c s, key s⟩ }
  refine ⟨B, fun _ => 0, ?_⟩
  intro s t
  simpa [B, coboundaryOne] using key s t
