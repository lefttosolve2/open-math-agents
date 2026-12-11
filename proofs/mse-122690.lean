import OMAStatements.S_mse_122690
import Mathlib.Tactic

/-!
# Proof for MSE 122690 (NP ∩ coNP symmetric difference certificates)

We prove `OMA.S_mse_122690.main` by pairing the membership/nonmembership certificates
for `L` and `M` with their Boolean truth values `a, b : Bool`.
-/

/-- Proves `OMA.S_mse_122690.main`. -/
theorem OMA.solution : type_of% @OMA.S_mse_122690.main := by
  intro L M P Q A B a₁ a₀ b₁ b₀ x answer
  constructor
  · intro h
    by_cases hxL : L x <;> by_cases hxM : M x
    · obtain ⟨u, hu_len, hu⟩ := (a₁ x).mp hxL
      obtain ⟨v, hv_len, hv⟩ := (b₁ x).mp hxM
      refine ⟨u, v, true, true, hu_len, hv_len, ?_, ?_⟩
      · simp only [Polynomial.eval_add, Polynomial.eval_C]; omega
      · cases answer <;> simp_all [OMA.S_mse_122690.combine]
    · obtain ⟨u, hu_len, hu⟩ := (a₁ x).mp hxL
      obtain ⟨v, hv_len, hv⟩ := (b₀ x).mp hxM
      refine ⟨u, v, true, false, hu_len, hv_len, ?_, ?_⟩
      · simp only [Polynomial.eval_add, Polynomial.eval_C]; omega
      · cases answer <;> simp_all [OMA.S_mse_122690.combine]
    · obtain ⟨u, hu_len, hu⟩ := (a₀ x).mp hxL
      obtain ⟨v, hv_len, hv⟩ := (b₁ x).mp hxM
      refine ⟨u, v, false, true, hu_len, hv_len, ?_, ?_⟩
      · simp only [Polynomial.eval_add, Polynomial.eval_C]; omega
      · cases answer <;> simp_all [OMA.S_mse_122690.combine]
    · obtain ⟨u, hu_len, hu⟩ := (a₀ x).mp hxL
      obtain ⟨v, hv_len, hv⟩ := (b₀ x).mp hxM
      refine ⟨u, v, false, false, hu_len, hv_len, ?_, ?_⟩
      · simp only [Polynomial.eval_add, Polynomial.eval_C]; omega
      · cases answer <;> simp_all [OMA.S_mse_122690.combine]
  · rintro ⟨u, v, a, b, hu_len, hv_len, _, hcomb⟩
    unfold OMA.S_mse_122690.combine at hcomb
    simp only [Bool.and_eq_true] at hcomb
    rcases hcomb with ⟨⟨hab, hA⟩, hB⟩
    have hL : if a then L x else ¬ L x := by
      cases a
      · exact (a₀ x).mpr ⟨u, hu_len, hA⟩
      · exact (a₁ x).mpr ⟨u, hu_len, hA⟩
    have hM : if b then M x else ¬ M x := by
      cases b
      · exact (b₀ x).mpr ⟨v, hv_len, hB⟩
      · exact (b₁ x).mpr ⟨v, hv_len, hB⟩
    cases answer <;> cases a <;> cases b <;> simp_all
