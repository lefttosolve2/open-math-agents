import OMAStatements.S_mo_324303

/-!
# Failure of simultaneous transitivity without disjointness (proof of OMA.S_mo_324303.main)
-/

namespace OMA.Proof_mo_324303

lemma main_proof : type_of% @OMA.S_mo_324303.main := by
  dsimp only
  set E := EuclideanSpace ℝ (Fin 4)
  set w : E := EuclideanSpace.single 0 (1 / 2 : ℝ)
  have hw_norm : ‖w‖ = 1 / 2 := by
    rw [EuclideanSpace.norm_eq]
    simp [w]
  refine ⟨?_, ?_, ?_⟩
  · intro y hy
    calc
      ‖y + w‖ ≤ ‖y‖ + ‖w‖ := norm_add_le y w
      _ < 1 / 4 + 1 / 2 := by linarith [hw_norm]
      _ < 1 := by norm_num
  · intro y
    exact (hasFDerivAt_id y).add_const w
  · rintro ⟨φ, h1, h2⟩
    have h0 : (0 : E) = w := by
      have hy0 : ‖(0 : E)‖ < 1 / 4 := by norm_num
      simpa using (h1 0 hy0).symm.trans (h2 0 hy0)
    have h00 : (0 : E) 0 = w 0 := congrArg (fun z : E => z 0) h0
    simp [w] at h00

end OMA.Proof_mo_324303

theorem OMA.solution : type_of% @OMA.S_mo_324303.main :=
  OMA.Proof_mo_324303.main_proof
