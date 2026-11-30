import OMAReductions.R_oeis_a030173_R1
import Mathlib

/-!
A positive difference `p - q` of two primes is even or an odd prime minus two: if the
difference is odd then `p` and `q` have different parity, and since `q < p` the smaller prime
`q` must be `2`, so the difference is the odd prime `p` minus two.
-/

open OMA.S_oeis_a030173 in
theorem OMA.solution : OMA.R_oeis_a030173_R1.H1 := by
  rintro d ⟨hd, p, q, hp, hq, hpq⟩
  refine ⟨hd, ?_⟩
  rcases Nat.even_or_odd d with he | ho
  · exact Or.inl he
  · right
    have hlt : q < p := by omega
    rcases hq.eq_two_or_odd' with h2 | hqo
    · subst h2
      rcases hp.eq_two_or_odd' with h2' | hpo
      · omega
      · exact ⟨p, hp, hpo, hpq⟩
    · rcases hp.eq_two_or_odd' with h2' | hpo
      · have := hq.two_le
        omega
      · exfalso
        rcases hqo with ⟨a, ha⟩
        rcases hpo with ⟨b, hb⟩
        rcases ho with ⟨c, hc⟩
        omega
