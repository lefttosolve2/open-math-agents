import OMAStatements.S_mo_356194
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_356194.main := by
  intro R _
  constructor
  · rintro ⟨M⟩
    let _ := M
    have key : ∀ (r : R) (n : ℤ), r • n = n * (r • (1 : ℤ)) := by
      intro r n
      have := map_zsmul (DistribMulAction.toAddMonoidHom ℤ r) n (1 : ℤ)
      simpa [smul_eq_mul] using this
    refine ⟨⟨⟨⟨fun r => r • (1 : ℤ), one_smul R 1⟩, fun r s => ?_⟩, zero_smul R 1,
      fun r s => add_smul r s 1⟩⟩
    show (r * s) • (1 : ℤ) = r • (1 : ℤ) * s • (1 : ℤ)
    rw [mul_smul, key r (s • 1), mul_comm]
  · rintro ⟨f⟩
    exact ⟨Module.compHom ℤ f⟩
