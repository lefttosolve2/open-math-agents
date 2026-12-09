import Research.SophieGermainCertificates.Twelve26
import Research.LeastProgressionCutoffs

namespace SophieCoveringTwelve

open Certificate SophieCoveringWindow
open SophieCoveringHigher (States)
attribute [local instance] window

set_option maxRecDepth 32768

private noncomputable def chain12 : List States := [s12_12_t, s12_11_t, s12_10_t, s12_9_t, s12_8_t, s12_7_t, s12_6_t, s12_5_t, s12_4_t, s12_3_t, s12_2_t, .empty]
private theorem checked : audited buckets chain12 := ⟨cs12_12_t, cs12_11_t, cs12_10_t, cs12_9_t, cs12_8_t, cs12_7_t, cs12_6_t, cs12_5_t, cs12_4_t, cs12_3_t, cs12_2_t, rfl,trivial⟩

/-- Every selection of at most twelve primes misses one of the first 153 translated offsets. -/
theorem escapes_twelve (n : ℕ) (P : Finset ℕ) (hp : ∀ q ∈ P, Nat.Prime q) (hr : P.card ≤ 12) :
    ∃ i < 153, ∀ q ∈ P, ¬q ∣ n + A066818.longPrefixOffsets.getD i 0 :=
  escape_from_certificate chain12 checked (by decide +kernel) (by decide +kernel) n P hp hr

end SophieCoveringTwelve

namespace A066818

/-- The least uniform first available index over progressions whose moduli have
at most twelve distinct prime divisors is 153. -/
theorem least_cutoff_twelve : IsLeast {K : ℕ | ProgressionCutoff 12 K} 153 :=
  least_of_prefix_escape partialSum_longPrefix SophieCoveringTwelve.escapes_twelve (by decide)
    first_prime_index_153.1 first_prime_index_153.2

end A066818

#print axioms SophieCoveringTwelve.escapes_twelve
#print axioms A066818.least_cutoff_twelve
