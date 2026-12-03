import OMAStatements.S_arxiv_2312_17577
import Mathlib

/-!
For fixed `k` and `ω`, since `Bbar (M (q, v)) = q` and `M` is linear, the right side of the
forward equation is `C.symm (x k) + B (M (z, 0)) + B (M (0, v)) + w • z`. Applying `C` (or
`C.symm`) turns one equation into the other.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2312_17577.main := by
  intro n m r N Ω A Abar B Bbar M hM C hC x w z v
  have key : ∀ k ω,
      (x (k + 1) ω = A (x k ω) + B (M (z k ω - Abar (x k ω), v k ω))
        + w k ω • (Abar (x k ω) + Bbar (M (z k ω - Abar (x k ω), v k ω)))) ↔
      (x k ω = C (x (k + 1) ω) - C (B (M (z k ω, 0))) - C (B (M (0, v k ω)))
        - w k ω • C (z k ω)) := by
    intro k ω
    have hpair : ((z k ω - Abar (x k ω), v k ω) : (Fin n → ℝ) × (Fin r → ℝ))
        = (z k ω, 0) + (0, v k ω) - (Abar (x k ω), 0) := by simp
    have hsplit : M (z k ω - Abar (x k ω), v k ω)
        = M (z k ω, 0) + M (0, v k ω) - M (Abar (x k ω), 0) := by
      rw [hpair, map_sub, map_add]
    have e : Abar (x k ω) + (z k ω - Abar (x k ω)) = z k ω := by abel
    have hrhs : A (x k ω) + B (M (z k ω - Abar (x k ω), v k ω))
          + w k ω • (Abar (x k ω) + Bbar (M (z k ω - Abar (x k ω), v k ω)))
        = C.symm (x k ω) + B (M (z k ω, 0)) + B (M (0, v k ω)) + w k ω • z k ω := by
      rw [hM, hC, e, hsplit, map_sub, map_add]
      abel
    rw [hrhs]
    constructor
    · intro h
      rw [h]
      simp only [map_add, map_smul, LinearEquiv.apply_symm_apply]
      abel
    · intro h
      have h' := congrArg C.symm h
      simp only [map_sub, map_smul, LinearEquiv.symm_apply_apply] at h'
      rw [h']
      abel
  constructor
  · intro h k hk ω
    exact (key k ω).mp (h k hk ω)
  · intro h k hk ω
    exact (key k ω).mpr (h k hk ω)
