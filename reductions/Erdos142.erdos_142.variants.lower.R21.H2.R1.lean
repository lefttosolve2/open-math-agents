import OMAReductions.R_Erdos142_erdos_142_variants_lower_R21

namespace OMA.R_Erdos142_erdos_142_variants_lower_R21_H2_R1

open Erdos142 Filter

/-- Control only the gain on enlarging the interval by a factor of three,
using the extremal function at the immediately preceding length. -/
def H1 : Prop :=
  ∀ j : ℕ, 3 ≤ j → ∃ A : ℝ, 0 < A ∧ ∀ N : ℕ, 0 < N →
    (r (j + 1) N : ℝ) - r (j + 1) (N / 3) ≤ A * r j N

/-- Two copies in the outer thirds cannot form a crossing three-term
progression, since the midpoint of a crossing pair lies in the gap. -/
def H2 : Prop :=
  ∀ N : ℕ, 2 * r 3 (N / 3) ≤ r 3 N

/-- The empty interval has no nonempty admissible subset. -/
lemma at_zero (j : ℕ) : r j 0 = 0 := by
  apply Nat.eq_zero_of_le_zero
  unfold r Set.IsAPOfLengthFree.maxCard
  apply csSup_le'
  rintro n ⟨S, hS, _, rfl⟩
  exact (Finset.card_le_card hS).trans (by simp)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R21.H2 := by
  intro gain copies k hk
  have bound (j : ℕ) (hj : 3 ≤ j) :
      ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, (r j N : ℝ) ≤ C * r 3 N := by
    induction j, hj using Nat.le_induction with
    | base => exact ⟨1, one_pos, fun N => by simp⟩
    | succ j hj ih =>
      obtain ⟨C, hC, hbound⟩ := ih
      obtain ⟨A, hA, step⟩ := gain j hj
      refine ⟨2 * (A * C), by positivity, ?_⟩
      intro N
      induction N using Nat.strong_induction_on with
      | h N smaller =>
        by_cases hz : N = 0
        · subst N
          simp only [at_zero, Nat.cast_zero, mul_zero, le_refl]
        have hp : 0 < N := Nat.pos_of_ne_zero hz
        have hd : 2 * (r 3 (N / 3) : ℝ) ≤ r 3 N := by
          exact_mod_cast copies N
        have hs := smaller (N / 3) (Nat.div_lt_self hp (by decide))
        linarith only [hs, step N hp, mul_le_mul_of_nonneg_left hd (mul_pos hA hC).le,
          mul_le_mul_of_nonneg_left (hbound N) hA.le]
  obtain ⟨C, hC, h⟩ := bound k (by omega)
  exact ⟨C, hC, Eventually.of_forall h⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R21_H2_R1
