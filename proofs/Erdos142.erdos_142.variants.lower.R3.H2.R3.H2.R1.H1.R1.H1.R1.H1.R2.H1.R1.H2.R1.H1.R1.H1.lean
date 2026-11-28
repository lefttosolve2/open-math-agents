import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H2_R1_H1_R1
import Mathlib

/-! Rank-zero normalization and transfer from an actual box mean at the manuscript dimension. OpenAI supplied the progression proof. Thomas Fredrickson with Codex ported and specialized the argument at the registry pin. -/
open Real Set MvPolynomial
open scoped BigOperators Classical NNReal

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H2_R1_H1_R1.H1 := by
  classical
  intro s W I B hB f d g p a u hw hu hsc
  obtain ⟨w,P,φ,L,hm,hw,hc,hP,hφ,hz,hL,hcost,heval⟩ := hw
  have hd : d = 0 := by
    by_contra hd
    let j : Fin d := ⟨0, Nat.pos_of_ne_zero hd⟩
    have hpos : 0 < (Finset.univ.image w).card := Finset.card_pos.mpr ⟨w j, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    omega
  refine ⟨hd,?_⟩
  subst d
  let y : Fin 0 → ℝ := fun i => i.elim0
  have vg (x : I → ℝ) : g x = φ y := by
    rw [heval x, tsum_fintype]
    simp only [Finset.univ_unique, Finset.sum_singleton]
    exact congrArg φ (Subsingleton.elim _ _)
  simp_rw [vg] at hsc
  rw [← Finset.expect_mul, Finset.expect_sub_distrib, Finset.expect_const hB] at hsc
  have hneg : 0 ≤ (𝔼 z ∈ B, f z)-a := by
    by_contra! h
    exact hu.not_ge (hsc.trans (mul_nonpos_of_nonpos_of_nonneg h.le (hφ y).1))
  have lower := hsc.trans (mul_le_of_le_one_right hneg (hφ y).2)
  linarith
