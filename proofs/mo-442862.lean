import OMAStatements.S_mo_442862

/-!
Proof of `OMA.S_mo_442862.main`:
Since `V` has derivative `0` everywhere on `ℝ`, `V` is constant; since `V 0 = 0`, `V` vanishes
identically. Hence `Y` also has derivative `0` everywhere on `ℝ` and is therefore constant.
-/

namespace OMA.Proof_mo_442862

theorem main : ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Y V : ℝ → E), (∀ t, HasDerivAt Y (V t) t) →
    (∀ t, HasDerivAt V 0 t) → (∀ t, 0 ≤ t → V t = 0) →
    (∀ t, V t = 0) ∧ (∀ s t, Y s = Y t) := by
  intro E _ _ Y V hY hV hV_nonneg
  have hV_const : ∀ s t : ℝ, V s = V t :=
    fun s t => is_const_of_deriv_eq_zero (fun r => (hV r).differentiableAt)
      (fun r => (hV r).deriv) s t
  have hV_zero : ∀ t : ℝ, V t = 0 := fun t => by
    rw [hV_const t 0]
    exact hV_nonneg 0 le_rfl
  refine ⟨hV_zero, fun s t => ?_⟩
  exact is_const_of_deriv_eq_zero (fun r => (hY r).differentiableAt)
    (fun r => by rw [(hY r).deriv, hV_zero r]) s t

end OMA.Proof_mo_442862

theorem OMA.solution : type_of% @OMA.S_mo_442862.main := OMA.Proof_mo_442862.main
