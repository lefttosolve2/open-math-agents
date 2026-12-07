import OMAReductions.R_oeis_a030127_R1

/-! Odd Somos orders. Lower-half partners of every product in the first
integer block are either one or geometric. Prefix sums with weights 1 and 2
therefore determine an entire row with a constant number of lookups.
The two terminal congruences are those of @ordinarybob. The initial
geometric segment is also described by Hernandez Juan. -/
namespace OMA.R_oeis_a030127_R1_H2_R1
open Finset

/-- Identify the original convolution rows with the two prefix differences. -/
def H1 : Prop := ∀ h : ℕ, 4 ≤ h → ∀ b : ℕ → ℤ,
  (∀ i < 2*h+1, b i = 1) →
  (∀ i, 2*h+1 ≤ i → i < 2*(2*h+1) → b i =
    ∑ j ∈ Icc 1 h, b (i-j) * b (i-(2*h+1)+j)) →
  let M := fun (w : ℤ) (i : ℕ) => Nat.rec (0:ℤ) (fun j v => b j + w*v) i
  let row := fun t : ℕ => M 1 (2*h+1+t) - M 1 (h+1+t) +
    if h+1 ≤ t then ((h:ℤ)-1) * (M 2 (2*t+1) - 2^(t-h)*M 2 (h+1+t)) else 0
  ∀ t < 2*h+1, b (2*h+1+t) = row t

/-- Search the simultaneous denominator obstruction using only linear rows.
All prefix lookups in a row use terms strictly earlier than that row. -/
def H2 : Prop := ∀ h : ℕ, 4 ≤ h → ∀ b : ℕ → ℤ,
  (∀ i < 2*h+1, b i = 1) →
  let M := fun (w : ℤ) (i : ℕ) => Nat.rec (0:ℤ) (fun j v => b j + w*v) i
  let row := fun t : ℕ => M 1 (2*h+1+t) - M 1 (h+1+t) +
    if h+1 ≤ t then ((h:ℤ)-1) * (M 2 (2*t+1) - 2^(t-h)*M 2 (h+1+t)) else 0
  (∀ t < 2*h+1, b (2*h+1+t) = row t) →
  let n := 2*h+1
  let first := ∑ j ∈ Icc 1 h, b (2*n-j) * b (n+j)
  let tail := ∑ j ∈ Icc 2 h, b (2*n+1-j) * b (n+1+j)
  ¬ ((h:ℤ) ∣ first ∧ (2*(h:ℤ)-1) ∣ tail-2*first)

theorem main : H1 → H2 → OMA.R_oeis_a030127_R1.H2 := by
  intro rows arithmetic h hh
  dsimp only
  intro b initial rec
  exact arithmetic h hh b initial (rows h hh b initial rec)

end OMA.R_oeis_a030127_R1_H2_R1
