import OMAStatements.S_arxiv_2607_23662
import Mathlib

/-!
# Integer carries for the fixed mantissa interval

Source: https://arxiv.org/abs/2607.23662, equation (7)
Credit: @tyagishubham177

For D(i) = floor(log10(2^i/(i+1))), the next doubling causes
a decimal carry exactly when the mantissa is in [5,10).
Increasing the denominator to i+2 then cancels a carry precisely
when i+1 is a self-prefix exponent. This uses only integer arithmetic.
-/

namespace OMA.R_arxiv_2607_23662_R1

open Finset
open scoped Classical

/-- The pointwise balance before summation. -/
def H1 : Prop :=
  ∀ i : ℕ,
    let d := Nat.log 10 (2 ^ i / (i + 1))
    Nat.log 10 (2 ^ (i + 1) / (i + 2)) +
      (if ∃ k : ℕ, (i + 1) * 10 ^ k ≤ 2 ^ (i + 1) ∧
          2 ^ (i + 1) < (i + 2) * 10 ^ k then 1 else 0) =
    d + (if (i + 1) * 10 ^ (d + 1) ≤ 2 ^ (i + 1) then 1 else 0)

/-- The remaining one-sided discrepancy estimate on a fixed interval. -/
def H2 : Prop :=
  ∀ M : ℕ, ∃ N : ℕ,
    Nat.log 10 (2 ^ N / (N + 1)) + M ≤
      ∑ i ∈ range N,
        if (i + 1) * 10 ^ (Nat.log 10 (2 ^ i / (i + 1)) + 1) ≤ 2 ^ (i + 1) then 1 else 0

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2607_23662.main := by
  intro balance excess
  let D := fun i : ℕ => Nat.log 10 (2 ^ i / (i + 1))
  let H := fun i : ℕ => ∃ k : ℕ, (i + 1) * 10 ^ k ≤ 2 ^ (i + 1) ∧
      2 ^ (i + 1) < (i + 2) * 10 ^ k
  let c := fun i : ℕ => if (i + 1) * 10 ^ (D i + 1) ≤ 2 ^ (i + 1) then 1 else 0
  let h := fun i : ℕ => if H i then (1 : ℕ) else 0
  have total (N : ℕ) :
      D N + (∑ i ∈ range N, h i) = ∑ i ∈ range N, c i := by
    induction N with
    | zero => simp [D]
    | succ N ih =>
      have step : D (N + 1) + h N = D N + c N := balance N
      rw [sum_range_succ, sum_range_succ]
      omega
  intro hfin
  obtain ⟨B, hB⟩ := hfin.bddAbove
  have bounded (N : ℕ) : (∑ i ∈ range N, h i) ≤ N ∧ (∑ i ∈ range N, h i) ≤ B := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ]
      by_cases hit : H N
      · have hb : N + 1 ≤ B := hB (show N + 1 ∈
            {m : ℕ | 0 < m ∧ ∃ k : ℕ, m * 10 ^ k ≤ 2 ^ m ∧ 2 ^ m < (m + 1) * 10 ^ k}
            from ⟨Nat.succ_pos N, hit⟩)
        have hh : h N = 1 := if_pos hit
        constructor <;> omega
      · have hh : h N = 0 := if_neg hit
        constructor <;> omega
  obtain ⟨N, hN⟩ := excess (B + 1)
  change D N + (B + 1) ≤ ∑ i ∈ range N, c i at hN
  rw [← total] at hN
  have := (bounded N).2
  omega

end OMA.R_arxiv_2607_23662_R1
