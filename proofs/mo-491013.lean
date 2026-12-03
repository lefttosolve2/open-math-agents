import OMAStatements.S_mo_491013
import Mathlib

namespace Mo491013

open OMA.S_mo_491013

theorem perm2 : ∀ σ τ : Equiv.Perm (Fin 2), σ 0 = τ 0 → σ = τ := by decide

theorem li : LinearIndependent ℚ (P 2 1) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc σ
  have h := congrFun (congrFun hc (σ ∘ (fun _ : Fin 1 => (0 : Fin 2)))) (fun _ : Fin 1 => (0 : Fin 2))
  rw [Matrix.sum_apply] at h
  simp only [Matrix.smul_apply, P, smul_eq_mul, Matrix.zero_apply] at h
  have key : ∀ τ : Equiv.Perm (Fin 2),
      (σ ∘ (fun _ : Fin 1 => (0 : Fin 2)) = τ ∘ (fun _ : Fin 1 => (0 : Fin 2))) ↔ τ = σ := by
    intro τ
    constructor
    · intro h1
      have h2 : σ 0 = τ 0 := congrFun h1 0
      exact (perm2 σ τ h2).symm
    · rintro rfl
      rfl
  simp only [key] at h
  simpa using h

end Mo491013

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_491013.main) := fun h => absurd ((h 2 1 le_rfl).mp Mo491013.li) (by norm_num)
