import OMAStatements.S_oeis_a385409

/-!
The circle u²+v²=1 gives arbitrarily many representations with one common square
sum, since (2-u)³+(2-v)³+(2+v)³+(2+u)³=44. Clearing rational denominators
by a common scale 11p² gives four positive integers with square sum (242p³)².
What remains is to descend by one in the set of attained representation counts.
-/

namespace OMA.R_oeis_a385409_R2
open OMA.S_oeis_a385409

/-- Unboundedness, witnessed on one explicit cubic family. -/
def H1 : Prop := ∀ n : ℕ, ∃ p : ℕ, 0 < p ∧ n ≤ solCount (242*p^3)

/-- The attained positive counts are closed under taking positive predecessors. -/
def H2 : Prop := ∀ k : ℕ, 0 < k → 1 < solCount k →
  ∃ j : ℕ, 0 < j ∧ solCount j + 1 = solCount k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a385409.main := by
  intro unbounded pred n hn
  have descend (d : ℕ) : ∀ k : ℕ, 0 < k → solCount k = n+d →
      ∃ j : ℕ, 0 < j ∧ solCount j = n := by
    induction d with
    | zero =>
      intro k hk e
      exact ⟨k, hk, by simpa using e⟩
    | succ d ih =>
      intro k hk e
      obtain ⟨j, hj, h⟩ := pred k hk (by omega)
      exact ih j hj (by omega)
  obtain ⟨p,hp,le⟩ := unbounded n
  exact descend (solCount (242*p^3)-n) (242*p^3) (by positivity) (by omega)

end OMA.R_oeis_a385409_R2
