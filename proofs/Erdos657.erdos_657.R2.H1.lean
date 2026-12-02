import OMAReductions.R_Erdos657_erdos_657_R2
import Mathlib

open Filter Asymptotics EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos657_erdos_657_R2.H1 := by
  unfold OMA.R_Erdos657_erdos_657_R2.H1
  intro h
  choose N hN using h
  refine ⟨fun n => ((Nat.findGreatest (fun K => N K ≤ n) n : ℕ) : ℝ), ?_, ?_⟩
  · rw [Filter.tendsto_atTop]
    intro b
    filter_upwards [Filter.eventually_ge_atTop (max (N ⌈b⌉₊) ⌈b⌉₊)] with n hn
    have h1 : ⌈b⌉₊ ≤ Nat.findGreatest (fun K => N K ≤ n) n :=
      Nat.le_findGreatest (P := fun K => N K ≤ n) (le_of_max_le_right hn) (le_of_max_le_left hn)
    calc b ≤ ((⌈b⌉₊ : ℕ) : ℝ) := Nat.le_ceil b
      _ ≤ ((Nat.findGreatest (fun K => N K ≤ n) n : ℕ) : ℝ) := by exact_mod_cast h1
  · intro n A hA hiso
    show ((Nat.findGreatest (fun K => N K ≤ n) n : ℕ) : ℝ) * (n : ℝ) ≤ (distinctDistances A : ℝ)
    by_cases h0 : Nat.findGreatest (fun K => N K ≤ n) n = 0
    · rw [h0, Nat.cast_zero, zero_mul]
      exact Nat.cast_nonneg _
    · have hspec : N (Nat.findGreatest (fun K => N K ≤ n) n) ≤ n :=
        Nat.findGreatest_of_ne_zero (P := fun K => N K ≤ n) rfl h0
      have hb := hN (Nat.findGreatest (fun K => N K ≤ n) n) n hspec A hA hiso
      exact_mod_cast hb
