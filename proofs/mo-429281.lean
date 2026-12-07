import OMAStatements.S_mo_429281

open scoped Manifold ContDiff

namespace OMA.S_mo_429281_Proof

private lemma isManifold_fin_zero (n : ℕ) :
    IsManifold 𝓘(ℝ, OMA.S_mo_429281.Z) ∞ (Fin (n + 1)) := by
  have hcont : ∀ (f : OMA.S_mo_429281.Z → OMA.S_mo_429281.Z) (s : Set OMA.S_mo_429281.Z),
      ContDiffOn ℝ ∞ f s := by
    intro f s
    have hf : f = fun _ => 0 := funext fun x => Subsingleton.elim _ _
    rw [hf]
    exact contDiffOn_const
  refine { compatible := fun {e e'} _ _ => ?_ }
  exact ⟨hcont _ _, hcont _ _⟩

private theorem main_proof :
    let f : ℝ → ℝ := id
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ f ∧
    (∀ x, f x = 0 → Function.Surjective (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f x)) ∧
    Module.finrank ℝ OMA.S_mo_429281.Z < Module.finrank ℝ ℝ ∧
    (∀ n : ℕ, IsManifold 𝓘(ℝ, OMA.S_mo_429281.Z) ∞ (Fin (n + 1)) ∧ ∃ Φ : Fin (n + 1) → ℝ,
      ContMDiff 𝓘(ℝ, OMA.S_mo_429281.Z) 𝓘(ℝ, ℝ) ∞ Φ ∧
      (∀ x, Function.Injective (mfderiv 𝓘(ℝ, OMA.S_mo_429281.Z) 𝓘(ℝ, ℝ) Φ x)) ∧
      Set.range Φ = f ⁻¹' {0}) ∧
    (∀ m n : ℕ, m ≠ n →
      ¬ Nonempty (Diffeomorph 𝓘(ℝ, OMA.S_mo_429281.Z) 𝓘(ℝ, OMA.S_mo_429281.Z)
        (Fin (m + 1)) (Fin (n + 1)) ∞)) := by
  refine ⟨contMDiff_id, ?_, ?_, ?_, ?_⟩
  · intro x _
    rw [mfderiv_id]
    exact Function.surjective_id
  · simp [OMA.S_mo_429281.Z]
  · intro n
    refine ⟨isManifold_fin_zero n, fun _ => (0 : ℝ), contMDiff_const, ?_, ?_⟩
    · intro x v w _
      exact funext fun i => Fin.elim0 i
    · ext y
      simp only [Set.mem_range, Set.mem_preimage, id_eq, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨0, h.symm⟩⟩
  · intro m n hne ⟨e⟩
    have hcard : Fintype.card (Fin (m + 1)) = Fintype.card (Fin (n + 1)) :=
      Fintype.card_congr e.toEquiv
    simp only [Fintype.card_fin] at hcard
    omega

end OMA.S_mo_429281_Proof

theorem OMA.solution : type_of% @OMA.S_mo_429281.main :=
  OMA.S_mo_429281_Proof.main_proof
