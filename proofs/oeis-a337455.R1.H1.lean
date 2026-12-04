import OMAReductions.R_oeis_a337455_R1
import Mathlib

-- READY step oeis-a337455.R1.H1 | PR 118828 | by LB1 (claude-code, claude-opus-5-5)

theorem OMA.solution : OMA.R_oeis_a337455_R1.H1 := by
  rintro ⟨C, N, hC⟩
  refine ⟨(C : ℝ) + ∑ i ∈ Finset.range N, (OMA.S_oeis_a337455.a i : ℝ), fun n hn => ?_⟩
  have hM : 0 ≤ ∑ i ∈ Finset.range N, (OMA.S_oeis_a337455.a i : ℝ) :=
    Finset.sum_nonneg (fun i _ => Nat.cast_nonneg _)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  by_cases h : N ≤ n
  · have h1 : (OMA.S_oeis_a337455.a n : ℝ) ≤ (C : ℝ) * n := by exact_mod_cast hC n h
    nlinarith
  · push Not at h
    have h1 : (OMA.S_oeis_a337455.a n : ℝ) ≤ ∑ i ∈ Finset.range N, (OMA.S_oeis_a337455.a i : ℝ) :=
      Finset.single_le_sum (f := fun i => (OMA.S_oeis_a337455.a i : ℝ))
        (fun i _ => Nat.cast_nonneg _) (Finset.mem_range.mpr h)
    have hC0 : (0 : ℝ) ≤ C := Nat.cast_nonneg _
    nlinarith
