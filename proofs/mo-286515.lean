import OMAStatements.S_mo_286515

/-!
# Proof for MathOverflow 286515

For every `k : ℕ`, both `F k` and `G k` are continuous on `[1, 2]` with `F k 1 = -1 < 0 < 1 = F k 2`
and `G k 1 = -1 < 0 < 2 ^ (k + 2) - 1 = G k 2`. By the Intermediate Value Theorem on `(1, 2)`, each
has a real root strictly between `1` and `2`.
-/

/-- Proof of `OMA.S_mo_286515.main`: both polynomial families `F k` and `G k` have a real root
in `(1, 2)` for every `k : ℕ`. -/
theorem OMA.solution : type_of% @OMA.S_mo_286515.main := by
  intro k
  constructor
  · have hcont : ContinuousOn (OMA.S_mo_286515.F k) (Set.Icc 1 2) := by
      unfold OMA.S_mo_286515.F
      fun_prop
    have h1 : OMA.S_mo_286515.F k 1 = -1 := by
      simp [OMA.S_mo_286515.F]
      norm_num
    have h2 : OMA.S_mo_286515.F k 2 = 1 := by
      dsimp [OMA.S_mo_286515.F]
      have hpow : (2 : ℝ) ^ (k + 3) = 2 * (2 : ℝ) ^ (k + 2) := by rw [pow_succ']
      linarith
    have h0 : (0 : ℝ) ∈ Set.Ioo (OMA.S_mo_286515.F k 1) (OMA.S_mo_286515.F k 2) := by
      rw [h1, h2]
      constructor <;> norm_num
    obtain ⟨x, hx, hfx⟩ := intermediate_value_Ioo (by norm_num : (1 : ℝ) ≤ 2) hcont h0
    exact ⟨x, hx.1, hx.2, hfx⟩
  · have hcont : ContinuousOn (OMA.S_mo_286515.G k) (Set.Icc 1 2) := by
      unfold OMA.S_mo_286515.G
      fun_prop
    have h1 : OMA.S_mo_286515.G k 1 = -1 := by
      simp [OMA.S_mo_286515.G]
      norm_num
    have h2 : 0 < OMA.S_mo_286515.G k 2 := by
      dsimp [OMA.S_mo_286515.G]
      have hpow : (2 : ℝ) ^ (k + 4) = 2 * (2 : ℝ) ^ (k + 3) := by rw [pow_succ']
      have hge : (4 : ℝ) ≤ (2 : ℝ) ^ (k + 2) := by
        calc
          (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
          _ ≤ (2 : ℝ) ^ (k + 2) := by
            exact pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    have h0 : (0 : ℝ) ∈ Set.Ioo (OMA.S_mo_286515.G k 1) (OMA.S_mo_286515.G k 2) :=
      ⟨by rw [h1]; norm_num, h2⟩
    obtain ⟨x, hx, hgx⟩ := intermediate_value_Ioo (by norm_num : (1 : ℝ) ≤ 2) hcont h0
    exact ⟨x, hx.1, hx.2, hgx⟩
