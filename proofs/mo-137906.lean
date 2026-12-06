import OMAStatements.S_mo_137906

/-!
Proof of `OMA.S_mo_137906.main`: for every continuous linear forward weighted shift `T` on `ℓ²` and
every `k > 0`, the tail subspace `tail k` of sequences vanishing in the first `k` coordinates is
closed, nontrivial (`≠ ⊥`), proper (`≠ ⊤`), and `T`-invariant.
-/

open scoped ENNReal
open OMA.S_mo_137906

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

private lemma mem_tail_iff (k : ℕ) (x : H) : x ∈ tail k ↔ ∀ i : Fin k, x i.val = 0 := by
  simp only [tail, Submodule.mem_iInf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  rfl

theorem OMA.solution : type_of% @OMA.S_mo_137906.main := by
  intro T w h₀ hs k hk
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hset : ((tail k : Submodule ℂ H) : Set H) =
        ⋂ i : Fin k, ((lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 i.val).ker : Set H) := by
      ext x
      simp [tail]
    rw [hset]
    refine isClosed_iInter fun i => ?_
    exact isClosed_eq (lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 i.val).continuous continuous_const
  · intro hbot
    have hmem : lp.single 2 k (1 : ℂ) ∈ tail k := by
      rw [mem_tail_iff]
      intro i
      simp [lp.single_apply, (Fin.is_lt i).ne]
    rw [hbot, Submodule.mem_bot] at hmem
    have h1 := congrArg (fun x : H => x k) hmem
    simp at h1
  · intro htop
    have hmem : lp.single 2 0 (1 : ℂ) ∈ tail k := by
      rw [htop]
      trivial
    rw [mem_tail_iff] at hmem
    have h1 := hmem ⟨0, hk⟩
    simp at h1
  · intro x hx
    rw [mem_tail_iff] at hx ⊢
    intro i
    cases hi : i.val with
    | zero => exact h₀ x
    | succ n =>
        rw [hs x n]
        have hn : n < k := by have := i.isLt; omega
        rw [hx ⟨n, hn⟩, mul_zero]
