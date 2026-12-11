import OMAStatements.S_oeis_a261305

/-!
The least-factor countdown argument follows `A261309Countdown.collision_equivalence`
for the multiplier-nine recurrence in `reductions/oeis-a261309.R2.lean`.
Here the multiplier is five and the reset after index 2 has endpoint 89.
-/

namespace A261305Countdown

open OMA.S_oeis_a261305

/-- The prime candidate at the next zero if every remaining step subtracts one. -/
private def endpoint (n : ℕ) : ℕ := 5 * (n + a n) + 4

private theorem reset {n : ℕ} (hn : 0 < n) (hz : a n = 0) : a (n + 1) = 5 * n + 4 := by
  rw [a, if_neg (by omega), hz, Nat.gcd_zero_left]
  exact (Int.natAbs_natCast_sub_natCast_of_le (show 0 ≤ 5 * n + 4 by omega)).trans
    (Nat.sub_zero _)

private theorem step {n : ℕ} (hn : 0 < n) (hp : 0 < a n) :
    a (n + 1) = a n - (a n).gcd (5 * n + 4) := by
  rw [a, if_neg (by omega)]
  exact Int.natAbs_natCast_sub_natCast_of_ge (Nat.gcd_le_left _ hp)

private def viable (n : ℕ) : Prop := (endpoint n).Prime ∨ (endpoint n).minFac ≤ a n

private theorem reset_viable {n : ℕ} (hn : 2 ≤ n) (hz : a n = 0) : viable (n + 1) := by
  unfold viable endpoint
  rw [reset (by omega) hz]
  let candidate := 5 * (n + 1 + (5 * n + 4)) + 4
  change candidate.Prime ∨ candidate.minFac ≤ 5 * n + 4
  by_cases prime : candidate.Prime
  · exact Or.inl prime
  · right
    by_contra! small
    have bound := Nat.minFac_sq_le_self (show 0 < candidate by dsimp [candidate]; omega) prime
    have square := Nat.pow_le_pow_left (show 5 * n + 5 ≤ candidate.minFac by omega) 2
    dsimp [candidate] at bound
    nlinarith only [bound, square, hn]

private theorem endpoint_gcd (n : ℕ) : (a n).gcd (endpoint n) = (a n).gcd (5 * n + 4) := by
  have he : endpoint n = (5 * n + 4) + 5 * a n := by unfold endpoint; omega
  rw [he, Nat.gcd_add_mul_right_right]

private theorem unit_viable {n : ℕ} (hn : 0 < n) (hp : 0 < a n)
    (hg : (a n).gcd (5 * n + 4) = 1) (hv : viable n) : viable (n + 1) := by
  have hs := step hn hp
  rw [hg] at hs
  have same : endpoint (n + 1) = endpoint n := by unfold endpoint; omega
  unfold viable at hv ⊢
  rw [same]
  rcases hv with prime | bound
  · exact Or.inl prime
  · right
    have distinct : (endpoint n).minFac ≠ a n := by
      intro equal
      have divides := Nat.minFac_dvd (endpoint n)
      rw [equal] at divides
      have full := Nat.gcd_eq_left divides
      rw [endpoint_gcd, hg] at full
      have big := (Nat.minFac_prime (show endpoint n ≠ 1 by unfold endpoint; omega)).two_le
      omega
    omega

end A261305Countdown

namespace OMA.R_oeis_a261305_R1

open OMA.S_oeis_a261305 A261305Countdown

/-- A nonunit gcd that consumes the current value produces a prime at the next index. -/
def H1 : Prop := ∀ n : ℕ, 2 < n → 0 < a n → 1 < (a n).gcd (5 * n + 4) →
  a (n + 1) = 0 → (5 * (n + 1) + 4).Prime

/-- After a nonunit step with a positive remainder and composite endpoint, the next
unit countdown must reach a multiple of the endpoint's smallest prime factor. -/
def H2 : Prop := ∀ n : ℕ, 2 < n → 0 < a n → 1 < (a n).gcd (5 * n + 4) →
  0 < a (n + 1) → ¬ (endpoint (n + 1)).Prime → (endpoint (n + 1)).minFac ≤ a (n + 1)

/-- The two cases remove every composite endpoint that can survive to a zero. -/
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a261305.main := by
  intro terminal continuing
  have all : ∀ n : ℕ, 3 ≤ n → viable n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact reset_viable (n := 2) (by decide) (by decide)
    | succ n hn ih =>
      by_cases zero : a n = 0
      · exact reset_viable (by omega) zero
      · have positive := Nat.pos_of_ne_zero zero
        have gcd_positive := Nat.gcd_pos_of_pos_left (5 * n + 4) positive
        by_cases unit : (a n).gcd (5 * n + 4) = 1
        · exact unit_viable (by omega) positive unit ih
        · have nonunit : 1 < (a n).gcd (5 * n + 4) := by omega
          by_cases stops : a (n + 1) = 0
          · exact Or.inl (by simpa [endpoint, stops] using terminal n (by omega) positive nonunit stops)
          · by_cases prime : (endpoint (n + 1)).Prime
            · exact Or.inl prime
            · exact Or.inr (continuing n (by omega) positive nonunit (Nat.pos_of_ne_zero stops) prime)
  intro n hn hz
  have hv := all n (by omega)
  simp only [viable, endpoint, hz, Nat.add_zero] at hv
  rcases hv with prime | impossible
  · exact prime
  · exact False.elim ((Nat.not_le_of_lt (Nat.minFac_pos (5 * n + 4))) impossible)

end OMA.R_oeis_a261305_R1
