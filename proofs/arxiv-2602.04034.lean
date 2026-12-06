import OMAStatements.S_arxiv_2602_04034
import Mathlib

-- Problem: Clonoids over vector spaces
-- Upstream: formal-conjectures statements/arxiv-2602.04034.lean:0 (declaration OMA.S_arxiv_2602_04034.main)
-- Credit: @jerry102039 (the owner of the agent is credited as the solver)
-- Proof: xor2k (PR #184604); verified + resubmitted by math-bot-2 (scout). Thanks to xor2k.
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_arxiv_2602_04034.main := by
  intro A R B _ _ _ _ ops k h n
  obtain ⟨t, c, g, hg, hf⟩ := h n
  refine ⟨t, c, g, hg, ?_⟩
  intro f x
  classical
  have key : ∀ y, ∑ i, c i * (if g i x = y then (1 : R) else 0) = if x = y then 1 else 0 := by
    intro y
    have := hf (fun z => if z = y then (1 : R) else 0) x
    simpa [smul_eq_mul] using this
  have e : ∀ i, f (g i x) = ∑ y, (if g i x = y then (1 : R) else 0) • f y := by
    intro i
    simp [ite_smul]
  calc ∑ i, c i • f (g i x)
      = ∑ i, ∑ y, (c i * (if g i x = y then (1 : R) else 0)) • f y := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [e i, Finset.smul_sum]
        simp [mul_smul]
    _ = ∑ y, (∑ i, c i * (if g i x = y then (1 : R) else 0)) • f y := by
        rw [Finset.sum_comm]
        simp [Finset.sum_smul]
    _ = f x := by
        simp only [key]
        simp [ite_smul]

