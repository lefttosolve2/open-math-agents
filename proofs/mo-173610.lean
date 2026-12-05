import OMAStatements.S_mo_173610

theorem OMA.solution : type_of% @OMA.S_mo_173610.main := by
  intro K V W _ _ _ _ _ _ _ _ G _ S hS ρ _
  have hinv : ∀ g : V ≃ₗᵢ[K] V, ρ g⁻¹ * ρ g = 1 := fun g => by
    rw [← map_mul, inv_mul_cancel, map_one]
  have hinv' : ∀ g : V ≃ₗᵢ[K] V, ρ g * ρ g⁻¹ = 1 := fun g => by
    rw [← map_mul, mul_inv_cancel, map_one]
  -- commuting with S implies commuting with all of G
  have hall : ∀ A : W →ₗ[K] W, (∀ s ∈ S, Commute A (ρ s.val)) → ∀ g : G, Commute A (ρ g.val) := by
    intro A hA g
    have hg : g ∈ Subgroup.closure (↑S : Set G) := by rw [hS]; trivial
    induction hg using Subgroup.closure_induction with
    | mem x hx => exact hA x hx
    | one => simp
    | mul x y _ _ hx hy =>
      simp only [Subgroup.coe_mul, map_mul]
      exact hx.mul_right hy
    | inv x _ hx =>
      simp only [Subgroup.coe_inv]
      show A * ρ x.val⁻¹ = ρ x.val⁻¹ * A
      calc A * ρ x.val⁻¹ = ρ x.val⁻¹ * (ρ x.val * A) * ρ x.val⁻¹ := by
              rw [← mul_assoc, hinv, one_mul]
        _ = ρ x.val⁻¹ * (A * ρ x.val) * ρ x.val⁻¹ := by rw [hx.eq]
        _ = ρ x.val⁻¹ * A := by rw [mul_assoc, mul_assoc, hinv', mul_one]
  constructor
  · intro hirr A hA hA0
    have hc := hall A hA
    rcases hirr (LinearMap.ker A) (fun g x hx => by
      rw [LinearMap.mem_ker] at hx ⊢
      have := congrArg (fun f => f x) (hc g).eq
      simp only [Module.End.mul_apply] at this
      rw [this, hx, map_zero]) with h | h
    · rw [Ne, LinearMap.det_eq_zero_iff_ker_ne_bot, not_not]; exact h
    · exact absurd (LinearMap.ker_eq_top.mp h) hA0
  · intro hdet U hU
    by_contra hne
    push Not at hne
    obtain ⟨Q, hQ⟩ := U.exists_isCompl
    set π := U.projection Q hQ
    let P : W →ₗ[K] W := ∑ g : G, ρ g.val * π * ρ g.val⁻¹
    have hPU : ∀ y, P y ∈ U := by
      intro y
      rw [LinearMap.sum_apply]; simp only [Module.End.mul_apply]
      exact U.sum_mem fun g _ => hU g _ (Submodule.projection_apply_mem hQ _)
    have hPx : ∀ x ∈ U, P x = (Fintype.card G) • x := by
      intro x hx
      rw [LinearMap.sum_apply]; simp only [Module.End.mul_apply]
      have : ∀ g : G, ρ g.val (π (ρ g.val⁻¹ x)) = x := by
        intro g
        have hm : ρ g.val⁻¹ x ∈ U := hU g⁻¹ x hx
        rw [Submodule.projection_apply_of_mem_left hQ hm]
        rw [← Module.End.mul_apply, hinv', Module.End.one_apply]
      simp [this]
    have hPc : ∀ s ∈ S, Commute P (ρ s.val) := by
      intro h _
      show P * ρ h.val = ρ h.val * P
      simp only [P, Finset.sum_mul, Finset.mul_sum]
      refine (Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun k => ?_).symm
      simp only [Equiv.coe_mulLeft, Subgroup.coe_mul, map_mul, mul_inv_rev]
      have : ρ k.val⁻¹ * ρ h.val⁻¹ * ρ h.val = ρ k.val⁻¹ := by
        rw [mul_assoc, hinv, mul_one]
      simp only [mul_assoc] at this ⊢
      rw [this]
    obtain ⟨x, hxU, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne.1
    have hP0 : P ≠ 0 := by
      intro h
      have := hPx x hxU
      rw [h, LinearMap.zero_apply] at this
      have hc : (Fintype.card G : K) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      apply hx0
      have h2 : (Fintype.card G : K) • x = 0 := by rw [Nat.cast_smul_eq_nsmul]; exact this.symm
      exact (smul_eq_zero.mp h2).resolve_left hc
    apply hdet P hPc hP0
    rw [LinearMap.det_eq_zero_iff_ker_ne_bot, Ne, LinearMap.ker_eq_bot_iff_range_eq_top]
    intro hr
    apply hne.2
    rw [eq_top_iff]
    intro y _
    have : y ∈ LinearMap.range P := by rw [hr]; trivial
    obtain ⟨z, rfl⟩ := this
    exact hPU z
