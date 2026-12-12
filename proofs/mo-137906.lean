import OMAStatements.S_mo_137906
import Mathlib

open OMA.S_mo_137906 in
theorem OMA.solution : type_of% @OMA.S_mo_137906.main := by
  intro T w h₀ hs k hk
  have hmem : ∀ x : H, x ∈ tail k ↔ ∀ i : Fin k, x i.val = 0 := by
    intro x
    simp only [tail, Submodule.mem_iInf]
    exact forall_congr' fun i => Iff.rfl
  have hset : ((tail k : Submodule ℂ H) : Set H) = ⋂ i : Fin k, {x : H | x i.val = 0} := by
    ext x
    simp only [SetLike.mem_coe, Set.mem_iInter, Set.mem_ofPred_eq]
    exact hmem x
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hset]
    exact isClosed_iInter fun i =>
      isClosed_eq (lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 i.val).continuous continuous_const
  · intro hbot
    have h1 : lp.single 2 k (1 : ℂ) ∈ tail k := by
      rw [hmem]
      intro i
      exact lp.single_apply_ne (E := fun _ : ℕ => ℂ) 2 k (1 : ℂ) (Nat.ne_of_lt i.isLt)
    rw [hbot, Submodule.mem_bot] at h1
    have := congrArg (fun x : H => x k) h1
    simp only [lp.single_apply_self] at this
    exact one_ne_zero (this.trans (by rfl))
  · intro htop
    have h1 : lp.single 2 0 (1 : ℂ) ∈ tail k := by rw [htop]; exact Submodule.mem_top
    rw [hmem] at h1
    have := h1 ⟨0, hk⟩
    simp only [lp.single_apply_self] at this
    exact one_ne_zero this
  · intro x hx
    rw [hmem] at hx ⊢
    intro i
    rcases i with ⟨i, hi⟩
    cases i with
    | zero => exact h₀ x
    | succ m =>
      simp only
      rw [hs x m, hx ⟨m, by omega⟩, mul_zero]
