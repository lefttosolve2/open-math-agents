import OMAReductions.R_oeis_a113604_R1

-- Step oeis-a113604.R1.H1: hypothesis H1 of reduction oeis-a113604.R1
-- Credit: @Stewasev
-- H1 := ∀ n : ℕ, n ≤ 200 → 1 ≤ n → vanishes n → 3 ∣ n
-- Finite check: every n in 1..200 not divisible by 3 reaches a prime within a few iterates.

open OMA.S_oeis_a113604

namespace OMA.A113604.R1H1

/-- The first prime among the first K iterates, checked by computation. -/
def reach (n K : ℕ) : Bool := (List.range K).any fun k => Nat.Prime (f^[k] n)

theorem table : ∀ n < 201, n % 3 ≠ 0 → reach n 15 = true := by
  decide +kernel

end OMA.A113604.R1H1

theorem OMA.solution : OMA.R_oeis_a113604_R1.H1 := by
  intro n hn h1 hv
  by_contra h3
  have hm : n % 3 ≠ 0 := fun h => h3 (Nat.dvd_of_mod_eq_zero h)
  have := OMA.A113604.R1H1.table n (by omega) hm
  simp only [OMA.A113604.R1H1.reach, List.any_eq_true, decide_eq_true_eq] at this
  obtain ⟨k, -, hk⟩ := this
  exact hv k hk

