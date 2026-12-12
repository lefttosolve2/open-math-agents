import OMAStatements.S_oeis_a338119

/-!
# Separating the tail from the exact finite classification for A338119

The cutoff is above all the listed exceptions, but small enough that
Cauchy–Schwarz excludes every exponent after 4. The finite claim gives
both the exact count and the final term, so proving representability
above the cutoff suffices for the whole conjecture.
-/

namespace OMA.R_oeis_a338119_R3

open OMA.S_oeis_a338119

/-- The tail beyond the four smallest powers of four. -/
def H1 : Prop := ∀ n : ℕ, 131072 ≤ n → n % 8 ≠ 0 → n % 8 ≠ 2 → Rep n

/-- Number and maximum of the exceptions in the finite prefix. -/
def H2 : Prop :=
  (S ∩ Set.Iio 131072).ncard = 124 ∧ IsGreatest (S ∩ Set.Iio 131072) 10839

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a338119.main := by
  intro h hfin
  have hs : S ∩ Set.Iio 131072 = S := by
    refine Set.inter_eq_self_of_subset_left ?_
    intro n hn
    exact lt_of_not_ge (fun hge => hn.2.2.2 (h n hge hn.2.1 hn.2.2.1))
  unfold H2 at hfin
  rwa [hs] at hfin

end OMA.R_oeis_a338119_R3
