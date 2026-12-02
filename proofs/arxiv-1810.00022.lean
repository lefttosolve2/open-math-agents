import OMAStatements.S_arxiv_1810_00022

/-!
Proof of OMA.S_arxiv_1810_00022.main.

If `H ⊋ Γ₀(ℓ)`, pick `g ∈ H` with `ℓ ∤ c` (lower-left entry). Since `c` is invertible mod `ℓ`,
some `T^k ∈ Γ₀(ℓ)` makes the upper-left entry of `h = T^k g` divisible by `ℓ`. Then
`S⁻¹ h ∈ Γ₀(ℓ)`, so `S = h (S⁻¹ h)⁻¹ ∈ H`; with `T ∈ H` and `SL₂(ℤ) = ⟨S, T⟩`, `H = ⊤`.
-/

open ModularGroup CongruenceSubgroup Matrix MatrixGroups

theorem OMA.solution : type_of% @OMA.S_arxiv_1810_00022.main := by
  intro ℓ hℓ H hH
  haveI := Fact.mk hℓ
  by_cases hle : H ≤ Gamma0 ℓ
  · exact Or.inl (le_antisymm hle hH)
  right
  obtain ⟨g, hgH, hg0⟩ := Set.not_subset.1 hle
  have hc : ((g 1 0 : ℤ) : ZMod ℓ) ≠ 0 := by
    intro h0; exact hg0 (Gamma0_mem.2 h0)
  let k : ℤ := ((-((g 0 0 : ℤ) : ZMod ℓ) * ((g 1 0 : ℤ) : ZMod ℓ)⁻¹).val : ℤ)
  have hk : ((k : ℤ) : ZMod ℓ) = -((g 0 0 : ℤ) : ZMod ℓ) * ((g 1 0 : ℤ) : ZMod ℓ)⁻¹ := by
    simp [k]
  have hT : ∀ n : ℤ, T ^ n ∈ H := fun n => hH (by rw [Gamma0_mem]; simp [coe_T_zpow])
  have hh : T ^ k * g ∈ H := H.mul_mem (hT k) hgH
  have h00 : (T ^ k * g) 0 0 = g 0 0 + k * g 1 0 := by
    simp [coe_T_zpow, Matrix.mul_apply, Fin.sum_univ_two]
  have hm : S⁻¹ * (T ^ k * g) ∈ Gamma0 ℓ := by
    rw [Gamma0_mem]
    have : (S⁻¹ * (T ^ k * g)) 1 0 = - (T ^ k * g) 0 0 := by
      rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.SpecialLinearGroup.coe_inv, coe_S, Matrix.adjugate_fin_two]
      simp
    rw [this, h00]
    push_cast
    rw [hk, mul_assoc, inv_mul_cancel₀ hc]
    ring
  have hS : S ∈ H := by
    have := H.mul_mem hh (H.inv_mem (hH hm))
    simpa [_root_.mul_inv_rev, mul_assoc] using this
  rw [eq_top_iff, ← SpecialLinearGroup.SL2Z_generators, Subgroup.closure_le]
  rintro x (rfl | rfl)
  · exact hS
  · simpa using hT 1
