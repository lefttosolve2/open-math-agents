import OMAStatements.S_mo_150906

-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace OMA.S_mo_150906

theorem solution_proof :
    ∃ c : ℝ, 0 < c ∧
      ∀ (N : ℕ) (G : SimpleGraph (Fin N)),
        G.Connected → expectedLocalMaxima G ≤ c * (N : ℝ) := by
  refine ⟨1, by norm_num, fun N G _ => ?_⟩
  rw [one_mul, expectedLocalMaxima]
  have hcard_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin N)) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Equiv.Perm (Fin N))
  rw [div_le_iff₀ hcard_pos]
  calc
    (∑ σ : Equiv.Perm (Fin N), (localMaximaCard G σ : ℝ))
        ≤ ∑ _σ : Equiv.Perm (Fin N), (N : ℝ) := by
          refine Finset.sum_le_sum fun σ _ => ?_
          unfold localMaximaCard localMaximaValues
          have hle : (Finset.univ.image (fun i : Fin N => localMaximum G σ i)).card ≤
              (Finset.univ : Finset (Fin N)).card := Finset.card_image_le
          simpa using (Nat.cast_le (α := ℝ)).mpr hle
    _ = (N : ℝ) * (Fintype.card (Equiv.Perm (Fin N)) : ℝ) := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_comm]

end OMA.S_mo_150906

theorem OMA.solution : type_of% @OMA.S_mo_150906.main :=
  OMA.S_mo_150906.solution_proof
