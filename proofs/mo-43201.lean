import OMAStatements.S_mo_43201
import Mathlib

theorem opus41_mo43201_left {G A : Type} [AddCommGroup G] [AddCommGroup A] (f : G → G → A)
    (hf : ∀ g₁ g₂ g₃ : G, f g₁ (g₂ + g₃) + f g₂ g₃ = f (g₁ + g₂) g₃ + f g₁ g₂)
    (g₁ g₂ h : G) :
    f (g₁ + g₂) h - f h (g₁ + g₂) = (f g₁ h - f h g₁) + (f g₂ h - f h g₂) := by
  have h1 := hf g₁ g₂ h
  have h2 := hf h g₁ g₂
  have h3 := hf g₁ h g₂
  rw [add_comm h g₂, add_comm g₁ h] at h3
  have e1 : f (g₁ + g₂) h = f g₁ (g₂ + h) + f g₂ h - f g₁ g₂ := by rw [h1]; abel
  have e2 : f h (g₁ + g₂) = f (h + g₁) g₂ + f h g₁ - f g₁ g₂ := by rw [← h2]; abel
  have e3 : f g₁ (g₂ + h) = f (h + g₁) g₂ + f g₁ h - f h g₂ := by rw [← h3]; abel
  rw [e1, e2, e3]
  abel

theorem OMA.solution : type_of% @OMA.S_mo_43201.main := by
  intro G A _ _ f hf
  refine ⟨fun g => sub_self _, opus41_mo43201_left f hf, ?_⟩
  intro g h₁ h₂
  have := opus41_mo43201_left f hf h₁ h₂ g
  rw [← neg_sub (f (h₁ + h₂) g) (f g (h₁ + h₂)), this]
  abel
