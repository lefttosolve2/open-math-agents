import OMAStatements.S_mo_155953
import Mathlib

/-!
# Proof of MathOverflow 155953

Verification of both conjuncts of `OMA.S_mo_155953.main`:
`Nat.find` applied to `{n | m < n}` evaluates to `m + 1`, and `((m + 1 : ℝ) - m) / √m = 1 / √m`
converges to `0` as `m → ∞`.
-/

namespace OMA.P_mo_155953

private lemma main_proof :
    (∀ m : ℕ, Nat.find (show ∃ n : ℕ, m < n from ⟨m+1, Nat.lt_succ_self m⟩) = m+1) ∧
    Filter.Tendsto (fun m : ℕ => (((m+1 : ℕ) : ℝ) - m) / Real.sqrt m)
      Filter.atTop (nhds 0) := by
  refine ⟨?_, ?_⟩
  · intro m
    rw [Nat.find_eq_iff]
    exact ⟨Nat.lt_succ_self m, fun k hk => by omega⟩
  · have hfun : (fun m : ℕ => (((m + 1 : ℕ) : ℝ) - m) / Real.sqrt m) =
        fun m : ℕ => (1 : ℝ) / Real.sqrt m := by
      ext m
      push_cast
      ring
    rw [hfun]
    exact tendsto_const_nhds.div_atTop
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

end OMA.P_mo_155953

/-- Affirmative proof of `OMA.S_mo_155953.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_155953.main := OMA.P_mo_155953.main_proof
