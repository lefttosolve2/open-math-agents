import OMAReductions.R_oeis_a302334_R2

/-!
# Explicit prime estimates for the approximation in A302334

H1 is a weakening of Dusart's 1999 lower bound for the n-th prime.
H2 is Rosser and Schoenfeld's upper bound from Theorem 3 (1962),
valid at every index n ≥ 20. Both statements use k = n-1.
H3 concerns the midpoint of these bounds. A linear continuation
through the midpoint values at 20 and 21 supplies the small indices.

Credit: @vubui
-/

namespace OMA.R_oeis_a302334_R2_H1_R1
open Real

def H1 : Prop := ∀ k : ℕ, 19 ≤ k →
  ((k:ℝ)+1)*(log (k+1)+log (log (k+1))-1) ≤ Nat.nth Nat.Prime k

def H2 : Prop := ∀ k : ℕ, 19 ≤ k →
  (Nat.nth Nat.Prime k:ℝ) ≤ ((k:ℝ)+1)*(log (k+1)+log (log (k+1))-1/2)

def H3 : Prop := ∃ g : ℕ → ℝ,
  (∀ k, |g (k+2)-2*g (k+1)+g k| ≤ 1/10) ∧
  (∀ k, k < 19 → |(Nat.nth Nat.Prime k:ℝ)-g k| ≤ 240) ∧
  ∀ k, 19 ≤ k → g k = ((k:ℝ)+1)*(log (k+1)+log (log (k+1))-3/4)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a302334_R2.H1 := by
  intro lower upper witness
  obtain ⟨g,smooth,small,large⟩ := witness
  refine ⟨g,smooth,?_⟩
  intro k
  by_cases hk : 19 ≤ k
  · have h1 := lower k hk
    have h2 := upper k hk
    have zero : 0 ≤ 120*2^19*(1/2:ℝ)^k := by positivity
    rw [large k hk,abs_le]
    constructor <;> linarith
  · have h := small k (by omega)
    have pw : (1/2:ℝ)^18 ≤ (1/2:ℝ)^k :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    norm_num at pw
    linarith [Nat.cast_nonneg (α := ℝ) k]

end OMA.R_oeis_a302334_R2_H1_R1
