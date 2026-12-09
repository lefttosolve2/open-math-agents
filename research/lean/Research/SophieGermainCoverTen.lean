import Research.SophieGermainCertificates.Ten08
import Research.LeastProgressionCutoffs

namespace SophieCoveringHigher

open TenCertificate

set_option maxRecDepth 32768

private noncomputable def chain10 : List States := [s10_10_t, s10_9_t, s10_8_t, s10_7_t, s10_6_t, s10_5_t, s10_4_t, s10_3_t, s10_2_t, .empty]
private theorem audit10 : audited buckets chain10 := ⟨cs10_10_t, cs10_9_t, cs10_8_t, cs10_7_t, cs10_6_t, cs10_5_t, cs10_4_t, cs10_3_t, cs10_2_t, rfl, trivial⟩

/-- Every selection of at most 10 primes misses one of the first 103 translated offsets. -/
theorem escapes_ten (n : ℕ) (P : Finset ℕ) (hp : ∀ q ∈ P, Nat.Prime q) (hr : P.card ≤ 10) :
    ∃ i < 103, ∀ q ∈ P, ¬q ∣ n + A066818.longPrefixOffsets.getD i 0 :=
  escape_from_certificate (K := 103) chain10 (by decide) audit10
    (by decide +kernel) (by decide +kernel) n P hp hr

end SophieCoveringHigher

#print axioms SophieCoveringHigher.escapes_ten


namespace A066818

/-- The least uniform first available index over progressions whose moduli have
at most ten distinct prime divisors is 103. -/
theorem least_cutoff_ten : IsLeast {K : ℕ | ProgressionCutoff 10 K} 103 :=
  least_of_prefix_escape (fun i => partialSum_longPrefix ⟨i.val, by have := i.isLt; omega⟩)
    SophieCoveringHigher.escapes_ten (by decide) first_prime_index_103.1 first_prime_index_103.2

end A066818

#print axioms A066818.least_cutoff_ten
