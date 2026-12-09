import OMAStatements.S_mo_137095
import Mathlib

-- Problem: mo-137095
-- Upstream: https://mathoverflow.net/questions/137095
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


open OMA.S_mo_137095 in
theorem OMA.solution : type_of% @OMA.S_mo_137095.main := by
  intro N w hN hw hpos hrad hmax h0 hpde hmem
  have key : ∀ f ∈ Submodule.span ℝ (Set.range (fun i : Fin N => coordinateDeriv i w)),
      f 0 = 0 := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨i, rfl⟩ := hf
      show deriv (fun t : ℝ => w (0 + t • Pi.single i (1 : ℝ))) 0 = 0
      apply IsLocalMax.deriv_eq_zero
      apply Filter.Eventually.of_forall
      intro t
      have := hmax (0 + t • Pi.single i (1 : ℝ))
      simpa using this
    | zero => rfl
    | add f g _ _ hf hg => simp [hf, hg]
    | smul a f _ hf => simp [hf]
  have h1 := key _ hmem
  have h2 : dilationMode w 0 = ((N : ℝ) - 2) / 2 := by
    show deriv (fun scale : ℝ => Real.rpow scale (((N : ℝ) - 2) / 2) * w (scale • (0 : Point N))) 1 = _
    have : (fun scale : ℝ => Real.rpow scale (((N : ℝ) - 2) / 2) * w (scale • (0 : Point N)))
        = fun scale : ℝ => scale ^ (((N : ℝ) - 2) / 2) := by
      funext s
      simp [h0]
    rw [this, Real.deriv_rpow_const]
    simp
  rw [h2] at h1
  have : (3 : ℝ) ≤ N := by exact_mod_cast hN
  linarith
