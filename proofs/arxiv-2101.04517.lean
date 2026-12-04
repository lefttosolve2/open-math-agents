import OMAStatements.S_arxiv_2101_04517

open OMA.S_arxiv_2101_04517

theorem OMA.solution : type_of% @OMA.S_arxiv_2101_04517.main := by
  intro V E _ _ src dst gain potential S
  let W := Option V → ℚ
  let a : Option V → ℚ := fun v => v.elim 0 potential
  let f (p : ℚ) : W →ₗ[ℚ] W := {
    toFun x := fun v => x v + p * a v * x none
    map_add' x y := by
      funext v
      change x v + y v + p * a v * (x none + y none) = _
      change _ = (x v + p*a v*x none) + (y v + p*a v*y none)
      ring
    map_smul' c x := by
      funext v
      change c * x v + p*a v*(c*x none) = c * (x v + p*a v*x none)
      ring }
  let e : W ≃ₗ[ℚ] W := {
    __ := f 1
    invFun := f (-1)
    left_inv x := by
      funext v
      change (x v + 1*a v*x none) + (-1)*a v*(x none + 1*a none*x none) = x v
      simp [a] <;> ring
    right_inv x := by
      funext v
      change (x v + (-1)*a v*x none) + 1*a v*(x none + (-1)*a none*x none) = x v
      simp [a] <;> ring }
  let E' : (W →ₗ[ℚ] ℚ) ≃ₗ[ℚ] (W →ₗ[ℚ] ℚ) :=
    e.arrowCongr (LinearEquiv.refl ℚ ℚ)
  have hm : E'.toLinearMap ∘ liftNormal src dst gain =
      liftNormal src dst (fun j => -potential (src j) + gain j + potential (dst j)) := by
    funext j
    apply LinearMap.ext
    intro x
    cases j with
    | none => change x none + (-1) * a none * x none = x none; simp [a]
    | some j =>
      change (x (some (src j)) + (-1) * a (some (src j)) * x none) -
        (x (some (dst j)) + (-1) * a (some (dst j)) * x none) +
        gain j * (x none + (-1) * a none * x none) =
        x (some (src j)) - x (some (dst j)) +
          (-potential (src j) + gain j + potential (dst j)) * x none
      simp [a]
      ring
  rw [← hm]
  exact ⟨fun h => h.map_injOn E'.toLinearMap E'.injective.injOn,
    LinearIndepOn.of_comp E'.toLinearMap⟩
