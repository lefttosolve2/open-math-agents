import OMAStatements.S_mo_425806
import Mathlib

-- Credit: @Oceanswave

open OMA.S_mo_425806

theorem OMA.solution : type_of% @OMA.S_mo_425806.main := by
  let f₀ : Fin 2 → Fin 2 → Fin 2 := fun i j => i + j
  let f₁ : Fin 2 → Fin 2 → Fin 2 := fun i j => i + j + 1
  have hne : f₀ ≠ f₁ := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [f₀, f₁] at h00
  have hf₀ : Latin2 f₀ :=
    ⟨fun i a b h => by simpa [f₀] using h, fun j a b h => by simpa [f₀] using h⟩
  have hf₁ : Latin2 f₁ :=
    ⟨fun i a b h => by simpa [f₁] using h, fun j a b h => by simpa [f₁] using h⟩
  have hstep : ∀ x y : Fin 2, x ≠ y → y = x + 1 := by decide
  have hcases : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
  have hEq : Finset.univ.filter Latin2 = {f₀, f₁} := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro hf
      have hf01 : f 0 1 = f 0 0 + 1 :=
        hstep _ _ ((hf.1 0).ne (by decide : (0 : Fin 2) ≠ 1))
      have hf10 : f 1 0 = f 0 0 + 1 :=
        hstep _ _ ((hf.2 0).ne (by decide : (0 : Fin 2) ≠ 1))
      have hf11 : f 1 1 = f 1 0 + 1 :=
        hstep _ _ ((hf.1 1).ne (by decide : (0 : Fin 2) ≠ 1))
      rcases hcases (f 0 0) with h00 | h00
      · left
        funext i j
        fin_cases i <;> fin_cases j <;>
          simp only [Fin.zero_eta, Fin.mk_one, f₀, hf01, hf10, hf11, h00] <;> decide
      · right
        funext i j
        fin_cases i <;> fin_cases j <;>
          simp only [Fin.zero_eta, Fin.mk_one, f₁, hf01, hf10, hf11, h00] <;> decide
    · rintro (rfl | rfl)
      · exact hf₀
      · exact hf₁
  rw [hEq, Finset.card_pair hne]
