import OMAStatements.S_mo_216382
import Mathlib.Tactic

open OMA.S_mo_216382

namespace OMA.P_mo_216382

lemma neg_add_right (G : AbGrp) (a b : G.Carrier) :
    G.add (G.neg (G.add a b)) b = G.neg a := by
  have cancel (x y : G.Carrier) (h : G.add a x = G.add a y) : x = y := by
    have h' := congrArg (G.add (G.neg a)) h
    rw [← G.add_assoc, ← G.add_assoc,
      G.add_comm (G.neg a) a, G.add_neg, G.zero_add, G.zero_add] at h'
    exact h'
  apply cancel
  calc
    G.add a (G.add (G.neg (G.add a b)) b) =
        G.add a (G.add b (G.neg (G.add a b))) := by rw [G.add_comm (G.neg (G.add a b)) b]
    _ = G.add (G.add a b) (G.neg (G.add a b)) := by rw [G.add_assoc]
    _ = G.zero := G.add_neg _
    _ = G.add a (G.neg a) := (G.add_neg a).symm

end OMA.P_mo_216382

open OMA.P_mo_216382

theorem OMA.solution : type_of% @OMA.S_mo_216382.main := by
  constructor
  · intro B
    have hc : B.sigmaStarC = B.A1Xtilde.add (B.jPush B.xi)
        (B.A1Xtilde.smul B.degN (B.jPush B.fE)) := by
      rw [B.sigmaStarC_eq, B.c1Q_eq, B.jPush_add, B.jPush_smul]
    have he : B.E2 = B.A1Xtilde.neg (B.jPush B.xi) := by
      rw [B.E2_eq, B.jPush_neg]
    have hf : B.E2 = B.A1Xtilde.add (B.A1Xtilde.neg B.sigmaStarC)
        (B.A1Xtilde.smul B.degN (B.jPush B.fE)) := by
      rw [he, hc, neg_add_right]
    refine ⟨hf, ?_, ?_, ?_⟩
    · rw [hc, B.intE_add, B.intE_smul, B.intE_jPush_xi, B.intE_jPush_fE]
      ring
    · rw [he, B.intE_neg, B.intE_jPush_xi]
    · intro dC
      refine ⟨?_, ?_, ?_⟩
      · rw [hf, B.intPullDiv_add, B.intPullDiv_neg, B.intPullDiv_sigmaStarC,
          B.intPullDiv_smul, B.intPullDiv_f]
        ring
      · rw [B.intE_smul, B.intE_jPush_fE]
        ring
      · rw [B.intPullDiv_smul, B.intPullDiv_f]
        ring
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a b c
      cases a; cases b; cases c
      simp [blAdd] <;> and_intros <;> ring
    · intro a b
      cases a; cases b
      simp [blAdd] <;> and_intros <;> ring
    · intro a
      cases a
      simp [blAdd, blZero]
    · intro a
      cases a
      simp [blAdd, blNeg, blZero]
    · intro a b c
      cases a; cases b; cases c
      simp [blMul] <;> and_intros <;> ring
    · intro a b
      cases a; cases b
      simp [blMul] <;> and_intros <;> ring
    · intro a
      cases a
      simp [blMul, blOne]
    · intro a b c
      cases a; cases b; cases c
      simp [blMul, blAdd] <;> and_intros <;> ring
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · intro h
      have hh := congrArg ChowBlLineP3.cf h
      change (1 : Int) = 0 at hh
      omega
