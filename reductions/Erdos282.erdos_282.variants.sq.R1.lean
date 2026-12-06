import FormalConjectures.ErdosProblems.«282»

-- Reduction Erdos282.erdos_282.variants.sq.R1 of Erdős Problem 282 — sq
-- Credit: @UCHAkerman
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
The decay of the greedy remainders can be compared with the lower bound for positive
rationals supplied by their reduced denominators.
-/

namespace OMA.R_Erdos282_erdos_282_variants_sq_R1

open Erdos282 Filter Real

private theorem remainder_eq_zero_of_nonpos (A : Set ℕ) {x : ℚ}
    (hx : x ≤ 0) (t : ℕ) : greedyUnitFractionRem A x t = 0 := by
  cases t <;> unfold greedyUnitFractionRem <;> rw [if_pos hx]

private theorem remainder_succ_eq_zero {A : Set ℕ} {x : ℚ} {t : ℕ}
    (h : greedyUnitFractionRem A x t ≤ 0) :
    greedyUnitFractionRem A x (t + 1) = 0 := by
  induction t generalizing A x with
  | zero =>
    unfold greedyUnitFractionRem at h ⊢
    split at h <;> rename_i hx
    · rw [if_pos hx]
    · rw [if_neg hx]
      exact remainder_eq_zero_of_nonpos _ h 0
  | succ t ih =>
    unfold greedyUnitFractionRem at h ⊢
    split at h <;> rename_i hx
    · rw [if_pos hx]
    · rw [if_neg hx]
      exact ih h

private theorem one_div_den_le {q : ℚ} (hq : 0 < q) : 1 / (q.den : ℚ) ≤ q := by
  have hn : (1 : ℤ) ≤ q.num := Rat.num_pos.mpr hq
  calc
    1 / (q.den : ℚ) ≤ (q.num : ℚ) / (q.den : ℚ) := by gcongr; exact_mod_cast hn
    _ = q := Rat.num_div_den q

/-- A two-step decay estimate from the gaps between consecutive square denominators. -/
def H1 : Prop :=
  ∀ x : ℚ, (x : ℝ) ∈ Set.Ico 0 (π ^ 2 / 6 - 1) ∪ Set.Ico 1 (π ^ 2 / 6) →
    ∃ N : ℕ, ∀ n ≥ N,
      greedyUnitFractionRem {d | IsSquare d} x (2 * n) < 1 / (2 : ℚ) ^ (2 ^ n : ℕ)

/-- The reduced denominator stays within a double-exponential bound at arbitrarily late even steps. -/
def H2 : Prop :=
  ∀ x : ℚ, (x : ℝ) ∈ Set.Ico 0 (π ^ 2 / 6 - 1) ∪ Set.Ico 1 (π ^ 2 / 6) →
    ∀ N : ℕ, ∃ n ≥ N,
      (greedyUnitFractionRem {d | IsSquare d} x (2 * n)).den ≤ (2 : ℕ) ^ (2 ^ n)

theorem main : H1 → H2 → type_of% @Erdos282.erdos_282.variants.sq := by
  intro h1 h2 x hx
  obtain ⟨N, hsmall⟩ := h1 x hx
  obtain ⟨n, hn, hden⟩ := h2 x hx N
  let r := greedyUnitFractionRem {d | IsSquare d} x
  have hnonpos : r (2 * n) ≤ 0 := by
    by_contra! hpos
    have hden' : ((r (2 * n)).den : ℚ) ≤ (2 : ℚ) ^ (2 ^ n : ℕ) := by
      exact_mod_cast hden
    have hrecip : 1 / (2 : ℚ) ^ (2 ^ n : ℕ) ≤ 1 / ((r (2 * n)).den : ℚ) :=
      one_div_le_one_div_of_le (by exact_mod_cast (r (2 * n)).pos) hden'
    exact (not_lt_of_ge (hrecip.trans (one_div_den_le hpos))) (hsmall n hn)
  apply eventually_atTop.mpr
  refine ⟨2 * n + 1, fun t ht ↦ ?_⟩
  exact Nat.le_induction (remainder_succ_eq_zero hnonpos)
    (fun _ _ hz ↦ remainder_succ_eq_zero (le_of_eq hz)) t ht

end OMA.R_Erdos282_erdos_282_variants_sq_R1
