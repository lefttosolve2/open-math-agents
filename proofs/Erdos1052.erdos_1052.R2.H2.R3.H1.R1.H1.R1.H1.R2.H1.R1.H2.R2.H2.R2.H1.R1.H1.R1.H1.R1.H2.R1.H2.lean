import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R2_H2_R2_H1_R1_H1_R1_H1_R1_H2_R1

-- Reused by lts-wiki: OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R2_H2_R2_H1_R1_H1_R1_H1_R1_H2_R1.H2 states the same proposition as OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R2_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1.H2,
-- solved in proofs/Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H1.R1.H1.R2.H1.R1.H2.R2.H2.R2.H1.R1.H1.R1.H1.R1.H1.R1.H2.lean (LTS cbca755). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cbca7557de8ea4239ee3de83b0393f888fadec57/proofs/Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H1.R1.H1.R2.H1.R1.H2.R2.H2.R2.H1.R1.H1.R1.H1.R1.H1.R1.H2.lean (via LTS Wiki)

/-!
# The fork has exactly three prime factors, so at most three of them are ≡ 2 (mod 5); this contradicts T ≥ 4. The set is empty, so the bound holds with M = K = 0.
-/

open scoped Classical in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R2_H2_R2_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  classical
  intro c hc hpow
  refine ⟨0, 0, ?_⟩
  intro a S
  dsimp only
  intro ha ht card box hp bal
  apply Nat.le_zero.mpr
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro q hq ⟨qf, s, o, k, oodd, qo, hs, hlt, six, k1, ks, above, np, sf, fork, hall, mrs, kk, x1, x2, g, c4⟩
  have h := g.trans (Finset.card_filter_le _ _)
  rw [x2] at h
  omega
