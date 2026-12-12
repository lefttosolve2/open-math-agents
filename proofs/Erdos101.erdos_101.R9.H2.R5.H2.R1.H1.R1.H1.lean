import OMAReductions.R_Erdos101_erdos_101_R9_H2_R5_H2_R1_H1_R1

-- Reused by lts-wiki: OMA.R_Erdos101_erdos_101_R9_H2_R5_H2_R1_H1_R1.H1 states the same proposition as OMA.R_Erdos101_erdos_101_R9_H2_R5_H2_R1_H1_R2.H1,
-- solved in proofs/Erdos101.erdos_101.R9.H2.R5.H2.R1.H1.R2.H1.lean (LTS c09ffbc). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/Erdos101.erdos_101.R9.H2.R5.H2.R1.H1.R2.H1.lean (via LTS Wiki)

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R9_H2_R5_H2_R1_H1_R1.H1 := by
  classical
  intro V hv hp
  obtain ⟨g, hg⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℝ)
    (fun v : V => v.val) (fun v => hv v.val v.property)
  let P := {p : V × V // p.1.val ≠ p.2.val}
  let d (p : P) := p.val.1.val - (g p.val.1.val / g p.val.2.val) • p.val.2.val
  have hd (p : P) : d p ≠ 0 := fun h =>
    hp _ p.val.1.property _ p.val.2.property p.property _ (sub_eq_zero.mp h)
  obtain ⟨f, hf⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℝ) d hd
  refine ⟨f, g, fun v h => hg ⟨v, h⟩, ?_⟩
  intro u hu v hvm heq
  by_contra huv
  let p : P := ⟨(⟨u, hu⟩, ⟨v, hvm⟩), huv⟩
  apply hf p
  change f (u - (g u / g v) • v) = 0
  rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero]
  have hgu := hg ⟨u, hu⟩
  have hgv := hg ⟨v, hvm⟩
  change f u / g u = f v / g v at heq
  have hcross := (div_eq_div_iff hgu hgv).mp heq
  field_simp [hgv]
  linarith only [hcross]
