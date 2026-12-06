import OMAStatements.S_mo_392844
import Mathlib

/-!
# Proof of MathOverflow 392844 (Profinite projective regular module and nonvanishing cohomology)

For any topological ring `R`:
1. `R` is profinite projective over `R`: given any surjective continuous `R`-linear map
   `q : X →L[R] Y` and `f : R →L[R] Y`, choosing `x₀ ∈ X` with `q x₀ = f 1` yields the
   continuous `R`-linear lift `g r = r • x₀` satisfying `q (g r) = f r`.
2. In positive dimension `0 < d`, an isomorphism `H d ≃+ ℤ_[p]` prevents `H d` from being
   a subsingleton because `ℤ_[p]` is nontrivial (`1 ≠ 0`).
-/

namespace OMA.P_mo_392844

open OMA.S_mo_392844

theorem proof_main :
    ∀ (R : Type) [Ring R] [TopologicalSpace R]
      [CompactSpace R] [T2Space R] [TotallyDisconnectedSpace R]
      [IsTopologicalRing R] (p : ℕ) [Fact p.Prime]
      (d : ℕ) (_hd : 0 < d) (H : ℕ → Type) [∀ s, AddCommGroup (H s)]
      (_topPD : H d ≃+ ℤ_[p]),
      ProfiniteProjective R R ∧ ¬ ∀ s : ℕ, s ≠ 0 → Subsingleton (H s) := by
  intro R _ _ _ _ _ _ p _ d hd H _ topPD
  constructor
  · intro X _ _ _ _ _ _ _ _ Y _ _ _ _ _ _ _ _ q hq f
    obtain ⟨x₀, hx₀⟩ := hq (f 1)
    let g : R →L[R] X :=
      { toLinearMap :=
          { toFun := fun r => r • x₀
            map_add' := fun r s => add_smul r s x₀
            map_smul' := fun r s => by simp [mul_smul] }
        cont := continuous_id.smul continuous_const }
    refine ⟨g, fun r => ?_⟩
    show q (r • x₀) = f r
    rw [map_smul, hx₀, ← map_smul, smul_eq_mul, mul_one]
  · intro hsub
    have hHd : Subsingleton (H d) := hsub d hd.ne'
    have hZp : Subsingleton ℤ_[p] := @Equiv.subsingleton _ _ topPD.symm.toEquiv hHd
    exact one_ne_zero (@Subsingleton.elim _ hZp (1 : ℤ_[p]) 0)

end OMA.P_mo_392844

theorem OMA.solution : type_of% @OMA.S_mo_392844.main := @OMA.P_mo_392844.proof_main
