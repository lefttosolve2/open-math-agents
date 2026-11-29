import OMAReductions.R_Erdos142_erdos_142_variants_lower_R11_H2_R3
import Mathlib

namespace AgentBOlivier

open Filter Finset

theorem block_bound (a : ℕ → ℝ) (ha : Antitone a) (h0 : ∀ j, 0 ≤ a j) (j : ℕ) :
    (j : ℝ) * a j ≤
      2 * ((∑ i ∈ range j, a i) - ∑ i ∈ range (j / 2), a i) := by
  rw [← Finset.sum_Ico_eq_sub _ (Nat.div_le_self j 2)]
  have h1 : ∑ i ∈ Ico (j / 2) j, a j ≤ ∑ i ∈ Ico (j / 2) j, a i :=
    Finset.sum_le_sum (fun i hi => ha (mem_Ico.mp hi).2.le)
  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at h1
  have h2 : (j : ℝ) ≤ 2 * ((j - j / 2 : ℕ) : ℝ) := by
    have : j ≤ 2 * (j - j / 2) := by omega
    exact_mod_cast this
  nlinarith [h0 j]

end AgentBOlivier

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R11_H2_R3.H2 := by
  intro a ha h0 ⟨C, hC⟩ ε hε
  set S : ℕ → ℝ := fun n => ∑ j ∈ Finset.range n, a j with hS
  have hmono : Monotone S := by
    refine monotone_nat_of_le_succ (fun n => ?_)
    simp only [hS, Finset.sum_range_succ]
    linarith [h0 n]
  have hbdd : BddAbove (Set.range S) := ⟨C, by rintro _ ⟨n, rfl⟩; exact hC n⟩
  have hlim := tendsto_atTop_ciSup hmono hbdd
  have hhalf : Filter.Tendsto (fun j : ℕ => j / 2) Filter.atTop Filter.atTop :=
    Nat.tendsto_div_const_atTop (by norm_num : (2:ℕ) ≠ 0)
  have hg : Filter.Tendsto (fun j => 2 * (S j - S (j / 2))) Filter.atTop (nhds (2 * ((⨆ n, S n) - ⨆ n, S n))) :=
    (hlim.sub (hlim.comp hhalf)).const_mul 2
  rw [sub_self, mul_zero] at hg
  filter_upwards [hg.eventually (ge_mem_nhds hε)] with j hj
  exact (AgentBOlivier.block_bound a ha h0 j).trans hj
