import OMAStatements.S_mo_118102

namespace OMA.P_mo_118102

open scoped IsMulCommutative

theorem solution_main : ∀ (G : Type) [Group G] (C : Subgroup G), C ≤ Subgroup.center G →
    C.index ≠ 0 →
    ∀ g h : G, g ^ C.index ∈ C ∧ (g * h) ^ C.index = g ^ C.index * h ^ C.index := by
  intro G _ C hC hidx g h
  have : C.FiniteIndex := ⟨hidx⟩
  have key : ∀ x : G, ∀ (k : ℕ) (g₀ : G), g₀⁻¹ * x ^ k * g₀ ∈ C →
      g₀⁻¹ * x ^ k * g₀ = x ^ k := by
    intro x k g₀ hx
    have hz := Subgroup.mem_center_iff.mp (hC hx) g₀
    calc g₀⁻¹ * x ^ k * g₀ = g₀ * (g₀⁻¹ * x ^ k * g₀) * g₀⁻¹ := by rw [hz]; group
      _ = x ^ k := by group
  let ϕ : C →* Subgroup.center G := Subgroup.inclusion hC
  have hT : ∀ x : G, ((ϕ.transfer x : Subgroup.center G) : G) = x ^ C.index := by
    intro x
    rw [MonoidHom.transfer_eq_pow ϕ x (key x)]
    rfl
  refine ⟨MonoidHom.transfer_eq_pow_aux g (key g), ?_⟩
  rw [← hT, ← hT, ← hT, map_mul]
  rfl

end OMA.P_mo_118102

theorem OMA.solution : type_of% @OMA.S_mo_118102.main := OMA.P_mo_118102.solution_main
