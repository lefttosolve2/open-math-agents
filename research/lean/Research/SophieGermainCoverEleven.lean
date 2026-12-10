import Research.SophieGermainCertificates.Eleven18

import Research.LeastProgressionCutoffs

namespace SophieCoveringHigher

open ElevenCertificate

set_option maxRecDepth 32768

private noncomputable def chain11 : List States := [s11_11_t, s11_10_t, s11_9_t, s11_8_t, s11_7_t, s11_6_t, s11_5_t, s11_4_t, s11_3_t, .empty, .empty]
private theorem audit11 : audited buckets chain11 := ⟨cs11_11_t, cs11_10_t, cs11_9_t, cs11_8_t, cs11_7_t, cs11_6_t, cs11_5_t, cs11_4_t, cs11_3_t, rfl, rfl, trivial⟩

/-- Every selection of at most 11 primes misses one of the first 123 translated offsets. -/
theorem escapes_eleven (n : ℕ) (P : Finset ℕ) (hp : ∀ q ∈ P, Nat.Prime q) (hr : P.card ≤ 11) :
    ∃ i < 123, ∀ q ∈ P, ¬q ∣ n + A066818.longPrefixOffsets.getD i 0 :=
  escape_from_certificate (K := 123) chain11 (by decide) audit11
    (by decide +kernel) (by decide +kernel) n P hp hr

end SophieCoveringHigher

#print axioms SophieCoveringHigher.escapes_eleven

namespace A066818

/-- The least uniform first available index over progressions whose moduli have
at most eleven distinct prime divisors is 123. -/
theorem least_cutoff_eleven : IsLeast {K : ℕ | ProgressionCutoff 11 K} 123 :=
  least_of_prefix_escape (fun i => partialSum_longPrefix ⟨i.val, by have := i.isLt; omega⟩)
    SophieCoveringHigher.escapes_eleven (by decide) first_prime_index_123.1 first_prime_index_123.2

end A066818

#print axioms A066818.least_cutoff_eleven
