import OMAStatements.S_mo_338752

/-!
Proof of `OMA.S_mo_338752.main`:
1. Two affine maps `z ↦ a*z + t` and `z ↦ b*z + u` on `ℂ` commute iff `(a - 1)*u = (b - 1)*t`,
   since `a*(b*z + u) + t - (b*(a*z + t) + u) = (a - 1)*u - (b - 1)*t`.
2. When `a ≠ 1` and `(a - 1)*u = (b - 1)*t`, `z = t / (1 - a)` is a common fixed point.
3. Unit-modulus multipliers `‖a‖ = ‖b‖ = 1` induce Euclidean isometries.
-/

namespace OMA.Proof_mo_338752

theorem main : ∀ a b t u : ℂ, ‖a‖ = 1 → ‖b‖ = 1 →
    ((∀ z : ℂ, a*(b*z+u)+t = b*(a*z+t)+u) ↔ (a-1)*u = (b-1)*t) ∧
    (a ≠ 1 → (a-1)*u = (b-1)*t → ∃ z : ℂ, a*z+t=z ∧ b*z+u=z) ∧
    (∀ z w : ℂ, dist (a*z+t) (a*w+t) = dist z w ∧
      dist (b*z+u) (b*w+u) = dist z w) := by
  intro a b t u ha hb
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro h
      have h0 := h 0
      linear_combination h0
    · intro h z
      linear_combination h
  · intro ha1 hrel
    refine ⟨t / (1 - a), ?_, ?_⟩
    · have hne : (1 - a) ≠ 0 := sub_ne_zero.mpr ha1.symm
      field_simp [hne]
      ring
    · have hne : (1 - a) ≠ 0 := sub_ne_zero.mpr ha1.symm
      field_simp [hne]
      linear_combination -hrel
  · intro z w
    constructor
    · rw [dist_eq_norm, dist_eq_norm]
      have hdiff : a * z + t - (a * w + t) = a * (z - w) := by ring
      rw [hdiff, norm_mul, ha, one_mul]
    · rw [dist_eq_norm, dist_eq_norm]
      have hdiff : b * z + u - (b * w + u) = b * (z - w) := by ring
      rw [hdiff, norm_mul, hb, one_mul]

end OMA.Proof_mo_338752

theorem OMA.solution : type_of% @OMA.S_mo_338752.main := OMA.Proof_mo_338752.main
