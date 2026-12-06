import OMAReductions.R_Erdos950_erdos_950_parts_ii_R1_H2_R1
import Mathlib

-- Step Erdos950.erdos_950.parts.ii.R1.H2.R1.H1: hypothesis H1 of reduction Erdos950.erdos_950.parts.ii.R1.H2.R1

/-!
# Erdos950.erdos_950.parts.ii.R1.H2.R1.H1

Bridge: with `P = ∏ d ∈ S, d`, every `d ∈ S` divides `P`, so `P / d` is exact and
`M * P ≤ ∑ P / d` gives `M ≤ ∑ 1 / d` after dividing by `P > 0`.
-/

open Finset in
theorem OMA.solution : OMA.R_Erdos950_erdos_950_parts_ii_R1_H2_R1.H1 := by
  intro h M N
  obtain ⟨n, hn, h1⟩ := h M N
  refine ⟨n, hn, ?_⟩
  dsimp only at h1
  set S := (Finset.Icc 1 n).filter (fun d => Nat.Prime (n - d)) with hS
  have hpos : ∀ d ∈ S, 0 < d := fun d hd => by
    rw [hS, Finset.mem_filter, Finset.mem_Icc] at hd
    omega
  have hdvd : ∀ d ∈ S, d ∣ ∏ e ∈ S, e := fun d hd => Finset.dvd_prod_of_mem _ hd
  have hP := Finset.prod_pos hpos
  generalize ∏ e ∈ S, e = P at hdvd hP h1
  have hq := (Nat.cast_le (α := ℚ)).mpr h1
  rw [Nat.cast_mul, Nat.cast_sum] at hq
  have hdiv : ∀ d ∈ S, (((P / d : ℕ)) : ℚ) = (P : ℚ) * ((1 : ℚ) / (d : ℚ)) := fun d hd => by
    have hd0 : (d : ℚ) ≠ 0 := by have := hpos d hd; positivity
    rw [Nat.cast_div (hdvd d hd) hd0]
    ring
  rw [Finset.sum_congr rfl hdiv, ← Finset.mul_sum] at hq
  have hPq : (0 : ℚ) < (P : ℚ) := by exact_mod_cast hP
  rw [mul_comm] at hq
  exact le_of_mul_le_mul_left hq hPq
