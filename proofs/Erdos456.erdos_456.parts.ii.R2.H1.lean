import OMAReductions.R_Erdos456_erdos_456_parts_ii_R2
import Mathlib

/-!
# Proof of `Erdos456.erdos_456.parts.ii.R2.H1`

Bridge: keep the same density-one set `A`. For a real bound `b` take a natural `M ≥ b`; eventually
along `A` we have `0 < m n` and `M m n ≤ p n`, hence `b ≤ M ≤ p n / m n`.
-/

open Filter in
theorem OMA.solution : OMA.R_Erdos456_erdos_456_parts_ii_R2.H1 := by
  rintro ⟨A, hA, hM⟩
  refine ⟨A, hA, ?_⟩
  rw [Filter.tendsto_atTop]
  intro b
  obtain ⟨M, hMb⟩ := exists_nat_ge b
  filter_upwards [hM M] with n hn
  obtain ⟨hm0, hle⟩ := hn
  have hmR : (0 : ℝ) < Erdos456.m n := by exact_mod_cast hm0
  rw [le_div_iff₀ hmR]
  have h2 : (M : ℝ) * Erdos456.m n ≤ Erdos456.p n := by exact_mod_cast hle
  nlinarith
