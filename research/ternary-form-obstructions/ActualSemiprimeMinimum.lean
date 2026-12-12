import SemiprimeInversion
import SemiprimeObstructionSieve
import ResidualPrimePool

open Real
namespace TernaryObstructions

/-- An exceptional n with log n ≥ 288 has at least (log n/log log n)²/800
distinct primes occurring to odd valuation in eligible residuals. -/
theorem actual_prime_count_semiprime {n : ℕ} (hn : n%8=7) (large : 288≤log n)
    (bad : ¬∃ x y z : ℕ, n=x^2+y^2+125*z^2) :
    (log n / log (log n))^2 / 800 ≤ ((oddValuationPrimes n).card:ℝ) := by
  have obstruct := (doubly_obstructs_iff_nonrepresentation hn).2 bad
  have cap := semiprime_gap_count_lower large (fun M _ => semiprime_cutoff obstruct M)
  have ld : 0 < log (log n) := log_pos (by linarith)
  rw [div_le_iff₀ (by norm_num),div_pow,div_le_iff₀ (by positivity)]
  linarith only [cap]

/-- A uniform square-logarithmic lower bound on the actual prime pool. -/
theorem actual_prime_count_semiprime_uniform {n : ℕ} (hn : n%8=7)
    (bad : ¬∃ x y z : ℕ, n=x^2+y^2+125*z^2) :
    (log n / (64*(1+log (1+log n))))^2 ≤ ((oddValuationPrimes n).card:ℝ)+1 := by
  have obstruct := (doubly_obstructs_iff_nonrepresentation hn).2 bad
  exact semiprime_gap_uniform_lower (fun M _ => semiprime_cutoff obstruct M)

end TernaryObstructions
