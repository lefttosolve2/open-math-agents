import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H2_R1_H2_R1
import Mathlib

/-! Transport patches with inherited weights and isolate the new distinct weight. OpenAI supplied the progression mathematics and Lean proof. Thomas Fredrickson with Codex ported the result and specialized the registry formulation. R3 by @mucoucah. -/

open Real Set MvPolynomial
open scoped BigOperators Classical NNReal

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H2_R1_H2_R1.H1 := by
  classical
  intro s hs τ hτ hh n B W Q F R t ht E hE current J hJ p a b D hp ha hab hb abs I _ _ _ hm N hN f hf d g hw hscore
  have hc : (p+2)^E ≤ (p+2)^J := pow_le_pow_right₀ (by linarith) hJ
  obtain ⟨q,e,u,M,v,hq,hi,hl,hd,⟨w,P,φ,L,hmo,hwe,hwc,hP,hφ,hz,hL,hwcost,hval⟩,hsc⟩ :=
    current p a b D hp ha hab hb abs I hm N (fun i => (exp_le_exp.mpr hc).trans (hN i)) f hf d g hw hscore
  refine ⟨q,e,u,M,v,hq,hi,?_,hd,⟨w,P,φ,L,hmo,hwe,hwc,hP,hφ,hz,hL,hwcost.trans hc,hval⟩,?_⟩
  · intro i
    apply le_trans _ (hl i)
    exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (neg_le_neg hc)) (Nat.cast_nonneg _)
  · apply le_trans (exp_le_exp.mpr (neg_le_neg hc))
    apply hsc.trans
    have hdisc : (1-τ)^(t+1+1)*b ≤ (1-τ)^(t+1)*b := by
      have hb0 := ((exp_pos _).le.trans ha).trans hab
      refine mul_le_mul_of_nonneg_right ?_ hb0
      exact pow_le_pow_of_le_one (by linarith) (by linarith) (Nat.le_succ _)
    apply Finset.expect_le_expect
    intro j hj
    apply mul_le_mul_of_nonneg_right (sub_le_sub_left hdisc _)
    rw [hval]
    exact tsum_nonneg (fun z => (hφ _).1)

