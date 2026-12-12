import OMAReductions.R_Erdos233_erdos_233_R1

namespace OMA.R_Erdos233_erdos_233_R1_H2_R1

open Finset

/-- Layer counting for arbitrary finite samples. Round each value up to the
next multiple of k and telescope the squares of consecutive multiples. -/
def H1 : Prop :=
  ∀ (s : Finset ℕ) (g : ℕ → ℕ) (k M : ℕ), 1 ≤ k →
    (∀ n ∈ s, g n ≤ M * k) →
    ∑ n ∈ s, g n ^ 2 ≤
      s.card * k ^ 2 + 3 * k ^ 2 *
        ∑ j ∈ range M, (j + 1) * (s.filter fun n => (j + 1) * k ≤ g n).card

/-- A uniform tail estimate at multiples of the typical gap scale.
A cubic decay probability suffices, as does any envelope with bounded
first weighted partial sums. -/
def H2 : Prop :=
  ∃ (w : ℕ → ℝ) (B : ℝ), 0 < B ∧
    (∀ M : ℕ, ∑ j ∈ range M, ((j : ℝ) + 1) * w j ≤ B) ∧
    ∀ k : ℕ, 1 ≤ k → ∀ j : ℕ,
      (((Ico (2 ^ k) (2 ^ (k + 1))).filter fun n : ℕ =>
        (j + 1) * k ≤ primeGap n).card : ℝ) ≤ (2 : ℝ) ^ k * w j

theorem main : H1 → H2 → OMA.R_Erdos233_erdos_233_R1.H2 := by
  rintro hl ⟨w, B, hB, hw, ht⟩
  refine ⟨1 + 3 * B, by positivity, ?_⟩
  intro k hk
  let s : Finset ℕ := Ico (2 ^ k) (2 ^ (k + 1))
  let M := ∑ n ∈ s, primeGap n
  have hm : ∀ n ∈ s, primeGap n ≤ M * k := by
    intro n hn
    exact (single_le_sum (f := primeGap) (fun _ _ => Nat.zero_le _) hn).trans
      (Nat.le_mul_of_pos_right M hk)
  have hc : s.card = 2 ^ k := by
    simp [s, Nat.card_Ico, pow_succ, Nat.mul_two]
  have hl' := hl s primeGap k M hk hm
  rw [hc] at hl'
  have he : (∑ j ∈ range M, ((j : ℝ) + 1) *
      ((s.filter fun n => (j + 1) * k ≤ primeGap n).card : ℝ)) ≤
      (2 : ℝ) ^ k * B := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hw M) (by positivity : (0 : ℝ) ≤ 2 ^ k))
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [mul_left_comm (2 ^ k : ℝ)]
    exact mul_le_mul_of_nonneg_left (ht k hk j) (by positivity)
  apply le_trans (Nat.cast_le (α := ℝ) |>.mpr hl')
  push_cast
  calc
    _ ≤ (2 : ℝ) ^ k * (k : ℝ) ^ 2 + 3 * (k : ℝ) ^ 2 * (2 ^ k * B) :=
      add_le_add_right (mul_le_mul_of_nonneg_left he (by positivity)) _
    _ = _ := by ring

end OMA.R_Erdos233_erdos_233_R1_H2_R1
