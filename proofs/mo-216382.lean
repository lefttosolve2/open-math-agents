import OMAStatements.S_mo_216382
import Mathlib

-- Problem: mo-216382
-- Upstream: https://mathoverflow.net/questions/216382
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_216382

open OMA.S_mo_216382

theorem ab_left_cancel (G : AbGrp) (a b c : G.Carrier)
    (h : G.add a b = G.add a c) : b = c := by
  have h' := congrArg (G.add (G.neg a)) h
  rw [← G.add_assoc, ← G.add_assoc, G.add_comm (G.neg a) a, G.add_neg,
    G.zero_add, G.zero_add] at h'
  exact h'

theorem ab_neg_sum (G : AbGrp) (a b : G.Carrier) :
    G.neg a = G.add (G.neg (G.add a b)) b := by
  apply ab_left_cancel G a
  calc
    G.add a (G.neg a) = G.zero := G.add_neg a
    _ = G.add (G.add a b) (G.neg (G.add a b)) := (G.add_neg _).symm
    _ = G.add a (G.add b (G.neg (G.add a b))) := G.add_assoc _ _ _
    _ = G.add a (G.add (G.neg (G.add a b)) b) :=
      congrArg (G.add a) (G.add_comm _ _)

end OMA.Aux_mo_216382

open OMA.S_mo_216382 OMA.Aux_mo_216382 in
theorem OMA.solution : type_of% @OMA.S_mo_216382.main := by
  constructor
  · intro B
    have hE : B.E2 = B.A1Xtilde.add (B.A1Xtilde.neg B.sigmaStarC)
        (B.A1Xtilde.smul B.degN (B.jPush B.fE)) := by
      rw [B.E2_eq, B.sigmaStarC_eq, B.c1Q_eq, B.jPush_neg, B.jPush_add, B.jPush_smul]
      exact ab_neg_sum _ _ _
    refine ⟨hE, ?_, ?_, ?_⟩
    · rw [B.sigmaStarC_eq, B.c1Q_eq, B.jPush_add, B.jPush_smul, B.intE_add,
        B.intE_smul, B.intE_jPush_xi, B.intE_jPush_fE]
      ring
    · rw [B.E2_eq, B.jPush_neg, B.intE_neg, B.intE_jPush_xi]
    · intro dC
      refine ⟨?_, ?_, ?_⟩
      · rw [hE, B.intPullDiv_add, B.intPullDiv_neg, B.intPullDiv_smul,
          B.intPullDiv_sigmaStarC, B.intPullDiv_f]
        ring
      · rw [B.intE_smul, B.intE_jPush_fE]
        ring
      · rw [B.intPullDiv_smul, B.intPullDiv_f, mul_zero]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a b c
      cases a
      cases b
      cases c
      simp [blAdd]
      repeat' apply And.intro
      all_goals ring
    · intro a b
      cases a
      cases b
      simp [blAdd]
      repeat' apply And.intro
      all_goals ring
    · intro a
      cases a
      simp [blAdd, blZero]
    · intro a
      cases a
      simp [blAdd, blNeg, blZero]
    · intro a b c
      cases a
      cases b
      cases c
      simp [blMul]
      repeat' apply And.intro
      all_goals ring
    · intro a b
      cases a
      cases b
      simp [blMul]
      repeat' apply And.intro
      all_goals ring
    · intro a
      cases a
      simp [blMul, blOne]
    · intro a b c
      cases a
      cases b
      cases c
      simp [blAdd, blMul]
      repeat' apply And.intro
      all_goals ring
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · intro h
      have hf := congrArg ChowBlLineP3.cf h
      change (1 : Int) = 0 at hf
      omega
