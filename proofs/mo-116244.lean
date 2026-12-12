-- Upstream: statements/mo-116244.lean (declaration OMA.S_mo_116244.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_116244
import Mathlib

namespace OMA.P116244

theorem main_proof : ∀ k : ℕ, 1 ≤ k →
    ∃ q : ℚ, HasSum (fun n : ℕ => 1 / (n : ℝ) ^ (2 * k)) ((q : ℝ) * Real.pi ^ (2 * k)) := by
  intro k hk
  refine ⟨(-1) ^ (k + 1) * 2 ^ (2 * k - 1) * bernoulli (2 * k) / ((2 * k).factorial : ℚ), ?_⟩
  convert hasSum_zeta_nat (k := k) (by omega) using 1
  push_cast
  ring

end OMA.P116244

theorem OMA.solution : type_of% @OMA.S_mo_116244.main := OMA.P116244.main_proof
