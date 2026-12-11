import OMAStatements.S_mo_282134
import Mathlib

-- Problem: mo-282134
-- Upstream: https://mathoverflow.net/questions/282134
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open CategoryTheory
universe u v w


theorem OMA.solution : type_of% @OMA.S_mo_282134.main := by
  intro C _ ι A B degree hexists
  constructor
  · refine ⟨1, rfl, ?_⟩
    intro i l hl
    obtain ⟨f, hf⟩ := hexists i l hl
    exact ⟨f, by simp [Nat.factorization_eq_zero_of_not_dvd hf]⟩
  · intro B' hmul m hm q hq
    refine ⟨m, rfl, ?_⟩
    intro i l hl
    obtain ⟨f, hf⟩ := hexists i l hl
    have hfne : degree f ≠ 0 := by
      intro heq
      exact hf (heq ▸ dvd_zero l)
    have hmne := Nat.ne_of_gt hm
    have hval : (degree (f ≫ q i)).factorization l = m.factorization l := by
      rw [hmul, hq i, Nat.factorization_mul hfne hmne]
      simp [Nat.factorization_eq_zero_of_not_dvd hf]
    refine ⟨f ≫ q i, hval, ?_⟩
    rw [hval]
    exact (hl.pow_dvd_iff_le_factorization hmne).2 le_rfl
