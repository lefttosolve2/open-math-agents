import OMAReductions.R_PolyTime_isPolyTime_primeFactorsList_R1_H1_R1
import Mathlib

/-!
The same query works: for odd n, non-coprimality of n with b factorial is equivalent to the
existence of a prime divisor p of n with 3 ≤ p ≤ b.
-/

theorem OMA.solution : OMA.R_PolyTime_isPolyTime_primeFactorsList_R1_H1_R1.H1 := by
  rintro ⟨query, hq, h⟩
  refine ⟨query, hq, fun n b h3 h2 hb hbb => (h n b h3 h2 hb hbb).trans ?_⟩
  rw [Nat.Prime.not_coprime_iff_dvd]
  constructor
  · rintro ⟨p, hp, h3p, hpb, hpn⟩
    exact ⟨p, hp, hpn, (hp.dvd_factorial).mpr hpb⟩
  · rintro ⟨p, hp, hpn, hpf⟩
    refine ⟨p, hp, ?_, (hp.dvd_factorial).mp hpf, hpn⟩
    have h2p := hp.two_le
    rcases Nat.lt_or_ge 2 p with h | h
    · exact h
    · have : p = 2 := le_antisymm h h2p
      subst this
      exact absurd hpn h2
