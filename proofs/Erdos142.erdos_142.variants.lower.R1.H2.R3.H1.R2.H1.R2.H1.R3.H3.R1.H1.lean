import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H1_R3_H3_R1

-- Step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R2.H1.R3.H3.R1.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R2.H1.R3.H3.R1
-- Credit: @buzhiweihe-cell
-- H1 := ∀ (q : ℕ) [Fact q.Prime] (ξ : ZMod q → ZMod q) (B : ℝ),     B * (q : ℝ) ^ 2 ≤       ((((Finset.univ : Finset (ZMod q × ZMod q × ZMod q × ZMod q)).filter         (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧           ξ r.1 + ξ r.2.1 = ξ r.2.2.1 + ξ r.2.2.2)).card : ℕ) : ℝ) →     ∃ s : ZMod q × ZMod q,       B ≤ ((((Finset.univ : Finset (ZMod q × ZMod q)).filter         (fun p => p.1 + p.2 = s.1 ∧ ξ p.1 + ξ p.2 = s.2)).card : ℕ) : ℝ)

-- 本步骤的证明已在已合并的 reduction 文件里给出：同一命名空间下的 theorem prove_H1 : H1
-- （reduction 作者 @drdedge，https://github.com/lefttosolve2/open-math-agents/pull/103073）。
-- 这里只是把它接到该步骤的目标上，不改动其内容。

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H1_R3_H3_R1.H1 :=
  OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H1_R3_H3_R1.prove_H1
