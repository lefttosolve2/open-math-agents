import OMAReductions.R_Erdos456_erdos_456_parts_ii_R2
import Mathlib

open Nat Filter
open scoped Topology Asymptotics Classical

theorem OMA.solution : OMA.R_Erdos456_erdos_456_parts_ii_R2.H1 := by
  rintro ⟨A, hA, h⟩
  refine ⟨A, hA, ?_⟩
  rw [tendsto_atTop]
  intro b
  filter_upwards [h ⌈b⌉₊] with n ⟨hm0, hn⟩
  have hm : (0 : ℝ) < (Erdos456.m n : ℝ) := by exact_mod_cast hm0
  have hR : (⌈b⌉₊ : ℝ) * (Erdos456.m n : ℝ) ≤ (Erdos456.p n : ℝ) := by exact_mod_cast hn
  rw [le_div_iff₀ hm]
  calc b * (Erdos456.m n : ℝ) ≤ (⌈b⌉₊ : ℝ) * (Erdos456.m n : ℝ) :=
        mul_le_mul_of_nonneg_right (Nat.le_ceil b) hm.le
    _ ≤ _ := hR
