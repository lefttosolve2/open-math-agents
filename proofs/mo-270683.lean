import OMAStatements.S_mo_270683

/-!
# Proof for MathOverflow 270683

For every `a > 1`, `x ↦ a * x - 1` is strictly increasing (`a > 0`), satisfies
`0 ≤ a * x - 1 < a * x ≤ a * x + √x` for all `x ≥ 1`, and satisfies
`(a * x - 1) / x = a - x⁻¹ → a` as `x → ∞`.
-/

namespace OMA.S_mo_270683_Proof

private lemma main_proof : ∀ a : ℝ, 1 < a →
    StrictMono (fun x : ℝ => a * x - 1) ∧
    (∀ x : ℝ, 1 ≤ x → 0 ≤ a * x - 1 ∧ a * x - 1 < a * x ∧ a * x - 1 < a * x + Real.sqrt x) ∧
    Filter.Tendsto (fun x : ℝ => (a * x - 1) / x) Filter.atTop (nhds a) := by
  intro a ha
  refine ⟨?_, ?_, ?_⟩
  · intro x y hxy
    dsimp only
    nlinarith
  · intro x hx
    refine ⟨by nlinarith, by linarith, ?_⟩
    have hsq := Real.sqrt_nonneg x
    linarith
  · have ht : Filter.Tendsto (fun x : ℝ => a - x⁻¹) Filter.atTop (nhds a) := by
      simpa using tendsto_inv_atTop_zero.const_sub a
    refine ht.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
    have hx0 : x ≠ 0 := by linarith
    field_simp

end OMA.S_mo_270683_Proof

theorem OMA.solution : type_of% @OMA.S_mo_270683.main :=
  OMA.S_mo_270683_Proof.main_proof
