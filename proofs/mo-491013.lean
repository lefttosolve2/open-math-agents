import OMAStatements.S_mo_491013
open OMA.S_mo_491013
namespace OMAAux_S_mo_491013

theorem main_aux : ¬ (∀ n r : ℕ, 1 ≤ r → (LinearIndependent ℚ (P n r) ↔ n ≤ r)) := by
  intro h
  have hli : LinearIndependent ℚ (P 2 1) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc σ
    have h1 := congrFun (congrFun hc (σ ∘ (fun _ => 0))) (fun _ => 0)
    rw [Matrix.sum_apply, Matrix.zero_apply, Finset.sum_eq_single σ] at h1
    · simpa [P] using h1
    · intro τ _ hτ
      have : (σ ∘ (fun _ : Fin 1 => (0 : Fin 2))) ≠ τ ∘ (fun _ => 0) := by
        intro e
        have e0 : σ 0 = τ 0 := congrFun e 0
        apply hτ
        refine Equiv.ext (fun x => ?_)
        fin_cases x
        · exact e0.symm
        · have a : σ 1 ≠ σ 0 := fun h => absurd (σ.injective h) (by decide)
          have b : τ 1 ≠ τ 0 := fun h => absurd (τ.injective h) (by decide)
          rw [← e0] at b
          change τ 1 = σ 1
          omega
      simp [P, this]
    · simp
  have := (h 2 1 le_rfl).mp hli
  omega
end OMAAux_S_mo_491013

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_491013.main) := by exact @OMAAux_S_mo_491013.main_aux
