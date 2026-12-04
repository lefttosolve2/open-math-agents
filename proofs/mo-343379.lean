import OMAStatements.S_mo_343379

namespace OMA.P_mo_343379
open OMA.S_mo_343379

theorem solution : ∀ (n : ℕ) (f : Fin n → Fin n),
  (∀ y, ((Finset.univ : Finset (Fin n)).filter (fun x => f x = y)).card ≤ 1) ↔
  Function.Bijective f := by
  intro n f
  rw [Finite.injective_iff_bijective.symm]
  constructor
  · intro h x₁ x₂ hfx
    have hcard := h (f x₁)
    have h1 : x₁ ∈ (Finset.univ : Finset (Fin n)).filter (fun x => f x = f x₁) := by simp
    have h2 : x₂ ∈ (Finset.univ : Finset (Fin n)).filter (fun x => f x = f x₁) := by simp [hfx]
    exact Finset.card_le_one.mp hcard x₁ h1 x₂ h2
  · intro hinj y
    rw [Finset.card_le_one]
    intro x₁ hx₁ x₂ hx₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
    exact hinj (hx₁.trans hx₂.symm)

end OMA.P_mo_343379

theorem OMA.solution : type_of% @OMA.S_mo_343379.main := OMA.P_mo_343379.solution
