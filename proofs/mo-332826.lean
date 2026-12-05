import OMAStatements.S_mo_332826

/-!
# Proof for MO 332826

Takes a constant function `g` distinct from `f` at `0`; then `∇ g = 0`, so both the
inner product with `∇ f` and the Lie bracket `[∇ f, ∇ g]` vanish identically.
-/

open scoped Gradient

theorem OMA.solution : type_of% @OMA.S_mo_332826.main := by
  intro f
  let c : ℝ := if f 0 = 0 then 1 else 0
  let g : EuclideanSpace ℝ (Fin 3) → ℝ := fun _ => c
  refine ⟨g, ?_, fun x => ?_⟩
  · intro h
    have h0 := congrFun h 0
    dsimp [g, c] at h0
    split_ifs at h0 with hf0
    · exact one_ne_zero (h0.trans hf0)
    · exact hf0 h0.symm
  · have hg : (∇ g) = 0 := gradient_fun_const' c
    rw [hg]
    exact ⟨inner_zero_right _, by simp [VectorField.lieBracket_zero_right]⟩
