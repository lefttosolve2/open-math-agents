import OMAReductions.R_oeis_a387940_R1
import Mathlib

/-!
# Proof of `oeis-a387940.R1.H1`

For `1 <= n <= 300` pick a prime pair `p, q = p + 2n` (a prime pair with gap `2n`), set
`k = p * q`, and note `n^2 + k = n^2 + p^2 + 2pn = (p + n)^2`. `k` is squarefree and
semiprime because it is a product of two distinct primes. The witness table
(`tmp/gen_wit_a387940.py`) keeps every `k` below `10^6`, so each case is a kernel check.
-/

/-- A product of two distinct primes is squarefree. -/
private theorem squarefree_mul_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    Squarefree (p * q) := by
  rw [squarefree_mul_iff]
  refine ⟨fun a hab hac => ?_, hp.squarefree, hq.squarefree⟩
  have hc : p.Coprime q := (Nat.coprime_primes hp hq).mpr hne
  have hd : a ∣ Nat.gcd p q := Nat.dvd_gcd hab hac
  rw [hc.gcd_eq_one] at hd
  exact isUnit_of_dvd_one hd

/-- The prime-factor count of a product of two primes. -/
private theorem omega_mul_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    ArithmeticFunction.cardFactors (p * q) = 2 := by
  rw [ArithmeticFunction.cardFactors_mul hp.ne_zero hq.ne_zero,
    ArithmeticFunction.cardFactors_apply_prime hp, ArithmeticFunction.cardFactors_apply_prime hq]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem OMA.solution : OMA.R_oeis_a387940_R1.H1 := by
  intro n hn h1
  interval_cases n
  · exact ⟨3 * 5, squarefree_mul_prime (p := 3) (q := 5) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 3) (q := 5) (by decide) (by decide)⟩, ⟨4, by norm_num⟩⟩
  · exact ⟨3 * 7, squarefree_mul_prime (p := 3) (q := 7) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 3) (q := 7) (by decide) (by decide)⟩, ⟨5, by norm_num⟩⟩
  · exact ⟨5 * 11, squarefree_mul_prime (p := 5) (q := 11) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 5) (q := 11) (by decide) (by decide)⟩, ⟨8, by norm_num⟩⟩
  · exact ⟨3 * 11, squarefree_mul_prime (p := 3) (q := 11) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 3) (q := 11) (by decide) (by decide)⟩, ⟨7, by norm_num⟩⟩
  · exact ⟨3 * 13, squarefree_mul_prime (p := 3) (q := 13) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 3) (q := 13) (by decide) (by decide)⟩, ⟨8, by norm_num⟩⟩
  · exact ⟨5 * 17, squarefree_mul_prime (p := 5) (q := 17) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 5) (q := 17) (by decide) (by decide)⟩, ⟨11, by norm_num⟩⟩
  · exact ⟨3 * 17, squarefree_mul_prime (p := 3) (q := 17) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 3) (q := 17) (by decide) (by decide)⟩, ⟨10, by norm_num⟩⟩
  · exact ⟨3 * 19, squarefree_mul_prime (p := 3) (q := 19) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 3) (q := 19) (by decide) (by decide)⟩, ⟨11, by norm_num⟩⟩
  · exact ⟨5 * 23, squarefree_mul_prime (p := 5) (q := 23) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 5) (q := 23) (by decide) (by decide)⟩, ⟨14, by norm_num⟩⟩
  · exact ⟨3 * 23, squarefree_mul_prime (p := 3) (q := 23) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 3) (q := 23) (by decide) (by decide)⟩, ⟨13, by norm_num⟩⟩
  · exact ⟨7 * 29, squarefree_mul_prime (p := 7) (q := 29) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 7) (q := 29) (by decide) (by decide)⟩, ⟨18, by norm_num⟩⟩
  · exact ⟨5 * 29, squarefree_mul_prime (p := 5) (q := 29) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 5) (q := 29) (by decide) (by decide)⟩, ⟨17, by norm_num⟩⟩
  · exact ⟨3 * 29, squarefree_mul_prime (p := 3) (q := 29) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 3) (q := 29) (by decide) (by decide)⟩, ⟨16, by norm_num⟩⟩
  · exact ⟨3 * 31, squarefree_mul_prime (p := 3) (q := 31) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 3) (q := 31) (by decide) (by decide)⟩, ⟨17, by norm_num⟩⟩
  · exact ⟨7 * 37, squarefree_mul_prime (p := 7) (q := 37) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 7) (q := 37) (by decide) (by decide)⟩, ⟨22, by norm_num⟩⟩
  · exact ⟨5 * 37, squarefree_mul_prime (p := 5) (q := 37) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 5) (q := 37) (by decide) (by decide)⟩, ⟨21, by norm_num⟩⟩
  · exact ⟨3 * 37, squarefree_mul_prime (p := 3) (q := 37) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 3) (q := 37) (by decide) (by decide)⟩, ⟨20, by norm_num⟩⟩
  · exact ⟨5 * 41, squarefree_mul_prime (p := 5) (q := 41) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 5) (q := 41) (by decide) (by decide)⟩, ⟨23, by norm_num⟩⟩
  · exact ⟨3 * 41, squarefree_mul_prime (p := 3) (q := 41) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 3) (q := 41) (by decide) (by decide)⟩, ⟨22, by norm_num⟩⟩
  · exact ⟨3 * 43, squarefree_mul_prime (p := 3) (q := 43) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 3) (q := 43) (by decide) (by decide)⟩, ⟨23, by norm_num⟩⟩
  · exact ⟨5 * 47, squarefree_mul_prime (p := 5) (q := 47) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 5) (q := 47) (by decide) (by decide)⟩, ⟨26, by norm_num⟩⟩
  · exact ⟨3 * 47, squarefree_mul_prime (p := 3) (q := 47) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 3) (q := 47) (by decide) (by decide)⟩, ⟨25, by norm_num⟩⟩
  · exact ⟨7 * 53, squarefree_mul_prime (p := 7) (q := 53) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 7) (q := 53) (by decide) (by decide)⟩, ⟨30, by norm_num⟩⟩
  · exact ⟨5 * 53, squarefree_mul_prime (p := 5) (q := 53) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 5) (q := 53) (by decide) (by decide)⟩, ⟨29, by norm_num⟩⟩
  · exact ⟨3 * 53, squarefree_mul_prime (p := 3) (q := 53) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 3) (q := 53) (by decide) (by decide)⟩, ⟨28, by norm_num⟩⟩
  · exact ⟨7 * 59, squarefree_mul_prime (p := 7) (q := 59) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 7) (q := 59) (by decide) (by decide)⟩, ⟨33, by norm_num⟩⟩
  · exact ⟨5 * 59, squarefree_mul_prime (p := 5) (q := 59) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 5) (q := 59) (by decide) (by decide)⟩, ⟨32, by norm_num⟩⟩
  · exact ⟨3 * 59, squarefree_mul_prime (p := 3) (q := 59) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 3) (q := 59) (by decide) (by decide)⟩, ⟨31, by norm_num⟩⟩
  · exact ⟨3 * 61, squarefree_mul_prime (p := 3) (q := 61) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 3) (q := 61) (by decide) (by decide)⟩, ⟨32, by norm_num⟩⟩
  · exact ⟨7 * 67, squarefree_mul_prime (p := 7) (q := 67) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 7) (q := 67) (by decide) (by decide)⟩, ⟨37, by norm_num⟩⟩
  · exact ⟨5 * 67, squarefree_mul_prime (p := 5) (q := 67) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 5) (q := 67) (by decide) (by decide)⟩, ⟨36, by norm_num⟩⟩
  · exact ⟨3 * 67, squarefree_mul_prime (p := 3) (q := 67) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 3) (q := 67) (by decide) (by decide)⟩, ⟨35, by norm_num⟩⟩
  · exact ⟨5 * 71, squarefree_mul_prime (p := 5) (q := 71) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 5) (q := 71) (by decide) (by decide)⟩, ⟨38, by norm_num⟩⟩
  · exact ⟨3 * 71, squarefree_mul_prime (p := 3) (q := 71) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 3) (q := 71) (by decide) (by decide)⟩, ⟨37, by norm_num⟩⟩
  · exact ⟨3 * 73, squarefree_mul_prime (p := 3) (q := 73) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 3) (q := 73) (by decide) (by decide)⟩, ⟨38, by norm_num⟩⟩
  · exact ⟨7 * 79, squarefree_mul_prime (p := 7) (q := 79) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 7) (q := 79) (by decide) (by decide)⟩, ⟨43, by norm_num⟩⟩
  · exact ⟨5 * 79, squarefree_mul_prime (p := 5) (q := 79) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 5) (q := 79) (by decide) (by decide)⟩, ⟨42, by norm_num⟩⟩
  · exact ⟨3 * 79, squarefree_mul_prime (p := 3) (q := 79) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 3) (q := 79) (by decide) (by decide)⟩, ⟨41, by norm_num⟩⟩
  · exact ⟨5 * 83, squarefree_mul_prime (p := 5) (q := 83) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 5) (q := 83) (by decide) (by decide)⟩, ⟨44, by norm_num⟩⟩
  · exact ⟨3 * 83, squarefree_mul_prime (p := 3) (q := 83) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 3) (q := 83) (by decide) (by decide)⟩, ⟨43, by norm_num⟩⟩
  · exact ⟨7 * 89, squarefree_mul_prime (p := 7) (q := 89) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 7) (q := 89) (by decide) (by decide)⟩, ⟨48, by norm_num⟩⟩
  · exact ⟨5 * 89, squarefree_mul_prime (p := 5) (q := 89) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 5) (q := 89) (by decide) (by decide)⟩, ⟨47, by norm_num⟩⟩
  · exact ⟨3 * 89, squarefree_mul_prime (p := 3) (q := 89) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 3) (q := 89) (by decide) (by decide)⟩, ⟨46, by norm_num⟩⟩
  · exact ⟨13 * 101, squarefree_mul_prime (p := 13) (q := 101) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 13) (q := 101) (by decide) (by decide)⟩, ⟨57, by norm_num⟩⟩
  · exact ⟨7 * 97, squarefree_mul_prime (p := 7) (q := 97) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 7) (q := 97) (by decide) (by decide)⟩, ⟨52, by norm_num⟩⟩
  · exact ⟨5 * 97, squarefree_mul_prime (p := 5) (q := 97) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 5) (q := 97) (by decide) (by decide)⟩, ⟨51, by norm_num⟩⟩
  · exact ⟨3 * 97, squarefree_mul_prime (p := 3) (q := 97) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 3) (q := 97) (by decide) (by decide)⟩, ⟨50, by norm_num⟩⟩
  · exact ⟨5 * 101, squarefree_mul_prime (p := 5) (q := 101) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 5) (q := 101) (by decide) (by decide)⟩, ⟨53, by norm_num⟩⟩
  · exact ⟨3 * 101, squarefree_mul_prime (p := 3) (q := 101) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 3) (q := 101) (by decide) (by decide)⟩, ⟨52, by norm_num⟩⟩
  · exact ⟨3 * 103, squarefree_mul_prime (p := 3) (q := 103) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 3) (q := 103) (by decide) (by decide)⟩, ⟨53, by norm_num⟩⟩
  · exact ⟨5 * 107, squarefree_mul_prime (p := 5) (q := 107) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 5) (q := 107) (by decide) (by decide)⟩, ⟨56, by norm_num⟩⟩
  · exact ⟨3 * 107, squarefree_mul_prime (p := 3) (q := 107) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 3) (q := 107) (by decide) (by decide)⟩, ⟨55, by norm_num⟩⟩
  · exact ⟨3 * 109, squarefree_mul_prime (p := 3) (q := 109) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 3) (q := 109) (by decide) (by decide)⟩, ⟨56, by norm_num⟩⟩
  · exact ⟨5 * 113, squarefree_mul_prime (p := 5) (q := 113) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 5) (q := 113) (by decide) (by decide)⟩, ⟨59, by norm_num⟩⟩
  · exact ⟨3 * 113, squarefree_mul_prime (p := 3) (q := 113) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 3) (q := 113) (by decide) (by decide)⟩, ⟨58, by norm_num⟩⟩
  · exact ⟨19 * 131, squarefree_mul_prime (p := 19) (q := 131) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 19) (q := 131) (by decide) (by decide)⟩, ⟨75, by norm_num⟩⟩
  · exact ⟨13 * 127, squarefree_mul_prime (p := 13) (q := 127) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 13) (q := 127) (by decide) (by decide)⟩, ⟨70, by norm_num⟩⟩
  · exact ⟨11 * 127, squarefree_mul_prime (p := 11) (q := 127) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 11) (q := 127) (by decide) (by decide)⟩, ⟨69, by norm_num⟩⟩
  · exact ⟨13 * 131, squarefree_mul_prime (p := 13) (q := 131) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 13) (q := 131) (by decide) (by decide)⟩, ⟨72, by norm_num⟩⟩
  · exact ⟨7 * 127, squarefree_mul_prime (p := 7) (q := 127) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 7) (q := 127) (by decide) (by decide)⟩, ⟨67, by norm_num⟩⟩
  · exact ⟨5 * 127, squarefree_mul_prime (p := 5) (q := 127) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 5) (q := 127) (by decide) (by decide)⟩, ⟨66, by norm_num⟩⟩
  · exact ⟨3 * 127, squarefree_mul_prime (p := 3) (q := 127) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 3) (q := 127) (by decide) (by decide)⟩, ⟨65, by norm_num⟩⟩
  · exact ⟨5 * 131, squarefree_mul_prime (p := 5) (q := 131) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 5) (q := 131) (by decide) (by decide)⟩, ⟨68, by norm_num⟩⟩
  · exact ⟨3 * 131, squarefree_mul_prime (p := 3) (q := 131) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 3) (q := 131) (by decide) (by decide)⟩, ⟨67, by norm_num⟩⟩
  · exact ⟨7 * 137, squarefree_mul_prime (p := 7) (q := 137) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 7) (q := 137) (by decide) (by decide)⟩, ⟨72, by norm_num⟩⟩
  · exact ⟨5 * 137, squarefree_mul_prime (p := 5) (q := 137) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 5) (q := 137) (by decide) (by decide)⟩, ⟨71, by norm_num⟩⟩
  · exact ⟨3 * 137, squarefree_mul_prime (p := 3) (q := 137) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 3) (q := 137) (by decide) (by decide)⟩, ⟨70, by norm_num⟩⟩
  · exact ⟨3 * 139, squarefree_mul_prime (p := 3) (q := 139) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 3) (q := 139) (by decide) (by decide)⟩, ⟨71, by norm_num⟩⟩
  · exact ⟨11 * 149, squarefree_mul_prime (p := 11) (q := 149) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 11) (q := 149) (by decide) (by decide)⟩, ⟨80, by norm_num⟩⟩
  · exact ⟨11 * 151, squarefree_mul_prime (p := 11) (q := 151) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 11) (q := 151) (by decide) (by decide)⟩, ⟨81, by norm_num⟩⟩
  · exact ⟨7 * 149, squarefree_mul_prime (p := 7) (q := 149) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 7) (q := 149) (by decide) (by decide)⟩, ⟨78, by norm_num⟩⟩
  · exact ⟨5 * 149, squarefree_mul_prime (p := 5) (q := 149) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 5) (q := 149) (by decide) (by decide)⟩, ⟨77, by norm_num⟩⟩
  · exact ⟨3 * 149, squarefree_mul_prime (p := 3) (q := 149) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 3) (q := 149) (by decide) (by decide)⟩, ⟨76, by norm_num⟩⟩
  · exact ⟨3 * 151, squarefree_mul_prime (p := 3) (q := 151) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 3) (q := 151) (by decide) (by decide)⟩, ⟨77, by norm_num⟩⟩
  · exact ⟨7 * 157, squarefree_mul_prime (p := 7) (q := 157) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 7) (q := 157) (by decide) (by decide)⟩, ⟨82, by norm_num⟩⟩
  · exact ⟨5 * 157, squarefree_mul_prime (p := 5) (q := 157) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 5) (q := 157) (by decide) (by decide)⟩, ⟨81, by norm_num⟩⟩
  · exact ⟨3 * 157, squarefree_mul_prime (p := 3) (q := 157) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 3) (q := 157) (by decide) (by decide)⟩, ⟨80, by norm_num⟩⟩
  · exact ⟨7 * 163, squarefree_mul_prime (p := 7) (q := 163) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 7) (q := 163) (by decide) (by decide)⟩, ⟨85, by norm_num⟩⟩
  · exact ⟨5 * 163, squarefree_mul_prime (p := 5) (q := 163) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 5) (q := 163) (by decide) (by decide)⟩, ⟨84, by norm_num⟩⟩
  · exact ⟨3 * 163, squarefree_mul_prime (p := 3) (q := 163) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 3) (q := 163) (by decide) (by decide)⟩, ⟨83, by norm_num⟩⟩
  · exact ⟨5 * 167, squarefree_mul_prime (p := 5) (q := 167) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 5) (q := 167) (by decide) (by decide)⟩, ⟨86, by norm_num⟩⟩
  · exact ⟨3 * 167, squarefree_mul_prime (p := 3) (q := 167) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 3) (q := 167) (by decide) (by decide)⟩, ⟨85, by norm_num⟩⟩
  · exact ⟨7 * 173, squarefree_mul_prime (p := 7) (q := 173) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 7) (q := 173) (by decide) (by decide)⟩, ⟨90, by norm_num⟩⟩
  · exact ⟨5 * 173, squarefree_mul_prime (p := 5) (q := 173) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 5) (q := 173) (by decide) (by decide)⟩, ⟨89, by norm_num⟩⟩
  · exact ⟨3 * 173, squarefree_mul_prime (p := 3) (q := 173) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 3) (q := 173) (by decide) (by decide)⟩, ⟨88, by norm_num⟩⟩
  · exact ⟨7 * 179, squarefree_mul_prime (p := 7) (q := 179) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 7) (q := 179) (by decide) (by decide)⟩, ⟨93, by norm_num⟩⟩
  · exact ⟨5 * 179, squarefree_mul_prime (p := 5) (q := 179) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 5) (q := 179) (by decide) (by decide)⟩, ⟨92, by norm_num⟩⟩
  · exact ⟨3 * 179, squarefree_mul_prime (p := 3) (q := 179) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 3) (q := 179) (by decide) (by decide)⟩, ⟨91, by norm_num⟩⟩
  · exact ⟨3 * 181, squarefree_mul_prime (p := 3) (q := 181) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 3) (q := 181) (by decide) (by decide)⟩, ⟨92, by norm_num⟩⟩
  · exact ⟨11 * 191, squarefree_mul_prime (p := 11) (q := 191) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 11) (q := 191) (by decide) (by decide)⟩, ⟨101, by norm_num⟩⟩
  · exact ⟨11 * 193, squarefree_mul_prime (p := 11) (q := 193) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 11) (q := 193) (by decide) (by decide)⟩, ⟨102, by norm_num⟩⟩
  · exact ⟨7 * 191, squarefree_mul_prime (p := 7) (q := 191) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 7) (q := 191) (by decide) (by decide)⟩, ⟨99, by norm_num⟩⟩
  · exact ⟨5 * 191, squarefree_mul_prime (p := 5) (q := 191) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 5) (q := 191) (by decide) (by decide)⟩, ⟨98, by norm_num⟩⟩
  · exact ⟨3 * 191, squarefree_mul_prime (p := 3) (q := 191) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 3) (q := 191) (by decide) (by decide)⟩, ⟨97, by norm_num⟩⟩
  · exact ⟨3 * 193, squarefree_mul_prime (p := 3) (q := 193) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 3) (q := 193) (by decide) (by decide)⟩, ⟨98, by norm_num⟩⟩
  · exact ⟨5 * 197, squarefree_mul_prime (p := 5) (q := 197) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 5) (q := 197) (by decide) (by decide)⟩, ⟨101, by norm_num⟩⟩
  · exact ⟨3 * 197, squarefree_mul_prime (p := 3) (q := 197) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 3) (q := 197) (by decide) (by decide)⟩, ⟨100, by norm_num⟩⟩
  · exact ⟨3 * 199, squarefree_mul_prime (p := 3) (q := 199) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 3) (q := 199) (by decide) (by decide)⟩, ⟨101, by norm_num⟩⟩
  · exact ⟨13 * 211, squarefree_mul_prime (p := 13) (q := 211) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 13) (q := 211) (by decide) (by decide)⟩, ⟨112, by norm_num⟩⟩
  · exact ⟨11 * 211, squarefree_mul_prime (p := 11) (q := 211) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 11) (q := 211) (by decide) (by decide)⟩, ⟨111, by norm_num⟩⟩
  · exact ⟨31 * 233, squarefree_mul_prime (p := 31) (q := 233) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 31) (q := 233) (by decide) (by decide)⟩, ⟨132, by norm_num⟩⟩
  · exact ⟨7 * 211, squarefree_mul_prime (p := 7) (q := 211) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 7) (q := 211) (by decide) (by decide)⟩, ⟨109, by norm_num⟩⟩
  · exact ⟨5 * 211, squarefree_mul_prime (p := 5) (q := 211) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 5) (q := 211) (by decide) (by decide)⟩, ⟨108, by norm_num⟩⟩
  · exact ⟨3 * 211, squarefree_mul_prime (p := 3) (q := 211) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 3) (q := 211) (by decide) (by decide)⟩, ⟨107, by norm_num⟩⟩
  · exact ⟨13 * 223, squarefree_mul_prime (p := 13) (q := 223) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 13) (q := 223) (by decide) (by decide)⟩, ⟨118, by norm_num⟩⟩
  · exact ⟨11 * 223, squarefree_mul_prime (p := 11) (q := 223) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 11) (q := 223) (by decide) (by decide)⟩, ⟨117, by norm_num⟩⟩
  · exact ⟨13 * 227, squarefree_mul_prime (p := 13) (q := 227) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 13) (q := 227) (by decide) (by decide)⟩, ⟨120, by norm_num⟩⟩
  · exact ⟨7 * 223, squarefree_mul_prime (p := 7) (q := 223) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 7) (q := 223) (by decide) (by decide)⟩, ⟨115, by norm_num⟩⟩
  · exact ⟨5 * 223, squarefree_mul_prime (p := 5) (q := 223) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 5) (q := 223) (by decide) (by decide)⟩, ⟨114, by norm_num⟩⟩
  · exact ⟨3 * 223, squarefree_mul_prime (p := 3) (q := 223) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 3) (q := 223) (by decide) (by decide)⟩, ⟨113, by norm_num⟩⟩
  · exact ⟨5 * 227, squarefree_mul_prime (p := 5) (q := 227) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 5) (q := 227) (by decide) (by decide)⟩, ⟨116, by norm_num⟩⟩
  · exact ⟨3 * 227, squarefree_mul_prime (p := 3) (q := 227) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 3) (q := 227) (by decide) (by decide)⟩, ⟨115, by norm_num⟩⟩
  · exact ⟨3 * 229, squarefree_mul_prime (p := 3) (q := 229) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 3) (q := 229) (by decide) (by decide)⟩, ⟨116, by norm_num⟩⟩
  · exact ⟨5 * 233, squarefree_mul_prime (p := 5) (q := 233) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 5) (q := 233) (by decide) (by decide)⟩, ⟨119, by norm_num⟩⟩
  · exact ⟨3 * 233, squarefree_mul_prime (p := 3) (q := 233) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 3) (q := 233) (by decide) (by decide)⟩, ⟨118, by norm_num⟩⟩
  · exact ⟨7 * 239, squarefree_mul_prime (p := 7) (q := 239) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 7) (q := 239) (by decide) (by decide)⟩, ⟨123, by norm_num⟩⟩
  · exact ⟨5 * 239, squarefree_mul_prime (p := 5) (q := 239) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 5) (q := 239) (by decide) (by decide)⟩, ⟨122, by norm_num⟩⟩
  · exact ⟨3 * 239, squarefree_mul_prime (p := 3) (q := 239) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 3) (q := 239) (by decide) (by decide)⟩, ⟨121, by norm_num⟩⟩
  · exact ⟨3 * 241, squarefree_mul_prime (p := 3) (q := 241) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 3) (q := 241) (by decide) (by decide)⟩, ⟨122, by norm_num⟩⟩
  · exact ⟨11 * 251, squarefree_mul_prime (p := 11) (q := 251) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 11) (q := 251) (by decide) (by decide)⟩, ⟨131, by norm_num⟩⟩
  · exact ⟨29 * 271, squarefree_mul_prime (p := 29) (q := 271) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 29) (q := 271) (by decide) (by decide)⟩, ⟨150, by norm_num⟩⟩
  · exact ⟨7 * 251, squarefree_mul_prime (p := 7) (q := 251) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 7) (q := 251) (by decide) (by decide)⟩, ⟨129, by norm_num⟩⟩
  · exact ⟨5 * 251, squarefree_mul_prime (p := 5) (q := 251) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 5) (q := 251) (by decide) (by decide)⟩, ⟨128, by norm_num⟩⟩
  · exact ⟨3 * 251, squarefree_mul_prime (p := 3) (q := 251) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 3) (q := 251) (by decide) (by decide)⟩, ⟨127, by norm_num⟩⟩
  · exact ⟨7 * 257, squarefree_mul_prime (p := 7) (q := 257) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 7) (q := 257) (by decide) (by decide)⟩, ⟨132, by norm_num⟩⟩
  · exact ⟨5 * 257, squarefree_mul_prime (p := 5) (q := 257) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 5) (q := 257) (by decide) (by decide)⟩, ⟨131, by norm_num⟩⟩
  · exact ⟨3 * 257, squarefree_mul_prime (p := 3) (q := 257) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 3) (q := 257) (by decide) (by decide)⟩, ⟨130, by norm_num⟩⟩
  · exact ⟨7 * 263, squarefree_mul_prime (p := 7) (q := 263) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 7) (q := 263) (by decide) (by decide)⟩, ⟨135, by norm_num⟩⟩
  · exact ⟨5 * 263, squarefree_mul_prime (p := 5) (q := 263) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 5) (q := 263) (by decide) (by decide)⟩, ⟨134, by norm_num⟩⟩
  · exact ⟨3 * 263, squarefree_mul_prime (p := 3) (q := 263) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 3) (q := 263) (by decide) (by decide)⟩, ⟨133, by norm_num⟩⟩
  · exact ⟨7 * 269, squarefree_mul_prime (p := 7) (q := 269) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 7) (q := 269) (by decide) (by decide)⟩, ⟨138, by norm_num⟩⟩
  · exact ⟨5 * 269, squarefree_mul_prime (p := 5) (q := 269) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 5) (q := 269) (by decide) (by decide)⟩, ⟨137, by norm_num⟩⟩
  · exact ⟨3 * 269, squarefree_mul_prime (p := 3) (q := 269) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 3) (q := 269) (by decide) (by decide)⟩, ⟨136, by norm_num⟩⟩
  · exact ⟨3 * 271, squarefree_mul_prime (p := 3) (q := 271) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 3) (q := 271) (by decide) (by decide)⟩, ⟨137, by norm_num⟩⟩
  · exact ⟨7 * 277, squarefree_mul_prime (p := 7) (q := 277) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 7) (q := 277) (by decide) (by decide)⟩, ⟨142, by norm_num⟩⟩
  · exact ⟨5 * 277, squarefree_mul_prime (p := 5) (q := 277) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 5) (q := 277) (by decide) (by decide)⟩, ⟨141, by norm_num⟩⟩
  · exact ⟨3 * 277, squarefree_mul_prime (p := 3) (q := 277) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 3) (q := 277) (by decide) (by decide)⟩, ⟨140, by norm_num⟩⟩
  · exact ⟨5 * 281, squarefree_mul_prime (p := 5) (q := 281) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 5) (q := 281) (by decide) (by decide)⟩, ⟨143, by norm_num⟩⟩
  · exact ⟨3 * 281, squarefree_mul_prime (p := 3) (q := 281) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 3) (q := 281) (by decide) (by decide)⟩, ⟨142, by norm_num⟩⟩
  · exact ⟨3 * 283, squarefree_mul_prime (p := 3) (q := 283) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 3) (q := 283) (by decide) (by decide)⟩, ⟨143, by norm_num⟩⟩
  · exact ⟨11 * 293, squarefree_mul_prime (p := 11) (q := 293) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 11) (q := 293) (by decide) (by decide)⟩, ⟨152, by norm_num⟩⟩
  · exact ⟨23 * 307, squarefree_mul_prime (p := 23) (q := 307) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 23) (q := 307) (by decide) (by decide)⟩, ⟨165, by norm_num⟩⟩
  · exact ⟨7 * 293, squarefree_mul_prime (p := 7) (q := 293) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 7) (q := 293) (by decide) (by decide)⟩, ⟨150, by norm_num⟩⟩
  · exact ⟨5 * 293, squarefree_mul_prime (p := 5) (q := 293) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 5) (q := 293) (by decide) (by decide)⟩, ⟨149, by norm_num⟩⟩
  · exact ⟨3 * 293, squarefree_mul_prime (p := 3) (q := 293) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 3) (q := 293) (by decide) (by decide)⟩, ⟨148, by norm_num⟩⟩
  · exact ⟨19 * 311, squarefree_mul_prime (p := 19) (q := 311) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 19) (q := 311) (by decide) (by decide)⟩, ⟨165, by norm_num⟩⟩
  · exact ⟨13 * 307, squarefree_mul_prime (p := 13) (q := 307) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 13) (q := 307) (by decide) (by decide)⟩, ⟨160, by norm_num⟩⟩
  · exact ⟨11 * 307, squarefree_mul_prime (p := 11) (q := 307) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 11) (q := 307) (by decide) (by decide)⟩, ⟨159, by norm_num⟩⟩
  · exact ⟨13 * 311, squarefree_mul_prime (p := 13) (q := 311) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 13) (q := 311) (by decide) (by decide)⟩, ⟨162, by norm_num⟩⟩
  · exact ⟨7 * 307, squarefree_mul_prime (p := 7) (q := 307) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 7) (q := 307) (by decide) (by decide)⟩, ⟨157, by norm_num⟩⟩
  · exact ⟨5 * 307, squarefree_mul_prime (p := 5) (q := 307) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 5) (q := 307) (by decide) (by decide)⟩, ⟨156, by norm_num⟩⟩
  · exact ⟨3 * 307, squarefree_mul_prime (p := 3) (q := 307) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 3) (q := 307) (by decide) (by decide)⟩, ⟨155, by norm_num⟩⟩
  · exact ⟨5 * 311, squarefree_mul_prime (p := 5) (q := 311) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 5) (q := 311) (by decide) (by decide)⟩, ⟨158, by norm_num⟩⟩
  · exact ⟨3 * 311, squarefree_mul_prime (p := 3) (q := 311) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 3) (q := 311) (by decide) (by decide)⟩, ⟨157, by norm_num⟩⟩
  · exact ⟨3 * 313, squarefree_mul_prime (p := 3) (q := 313) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 3) (q := 313) (by decide) (by decide)⟩, ⟨158, by norm_num⟩⟩
  · exact ⟨5 * 317, squarefree_mul_prime (p := 5) (q := 317) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 5) (q := 317) (by decide) (by decide)⟩, ⟨161, by norm_num⟩⟩
  · exact ⟨3 * 317, squarefree_mul_prime (p := 3) (q := 317) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 3) (q := 317) (by decide) (by decide)⟩, ⟨160, by norm_num⟩⟩
  · exact ⟨31 * 347, squarefree_mul_prime (p := 31) (q := 347) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 31) (q := 347) (by decide) (by decide)⟩, ⟨189, by norm_num⟩⟩
  · exact ⟨13 * 331, squarefree_mul_prime (p := 13) (q := 331) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 13) (q := 331) (by decide) (by decide)⟩, ⟨172, by norm_num⟩⟩
  · exact ⟨11 * 331, squarefree_mul_prime (p := 11) (q := 331) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 11) (q := 331) (by decide) (by decide)⟩, ⟨171, by norm_num⟩⟩
  · exact ⟨31 * 353, squarefree_mul_prime (p := 31) (q := 353) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 31) (q := 353) (by decide) (by decide)⟩, ⟨192, by norm_num⟩⟩
  · exact ⟨7 * 331, squarefree_mul_prime (p := 7) (q := 331) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 7) (q := 331) (by decide) (by decide)⟩, ⟨169, by norm_num⟩⟩
  · exact ⟨5 * 331, squarefree_mul_prime (p := 5) (q := 331) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 5) (q := 331) (by decide) (by decide)⟩, ⟨168, by norm_num⟩⟩
  · exact ⟨3 * 331, squarefree_mul_prime (p := 3) (q := 331) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 3) (q := 331) (by decide) (by decide)⟩, ⟨167, by norm_num⟩⟩
  · exact ⟨7 * 337, squarefree_mul_prime (p := 7) (q := 337) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 7) (q := 337) (by decide) (by decide)⟩, ⟨172, by norm_num⟩⟩
  · exact ⟨5 * 337, squarefree_mul_prime (p := 5) (q := 337) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 5) (q := 337) (by decide) (by decide)⟩, ⟨171, by norm_num⟩⟩
  · exact ⟨3 * 337, squarefree_mul_prime (p := 3) (q := 337) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 3) (q := 337) (by decide) (by decide)⟩, ⟨170, by norm_num⟩⟩
  · exact ⟨11 * 347, squarefree_mul_prime (p := 11) (q := 347) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 11) (q := 347) (by decide) (by decide)⟩, ⟨179, by norm_num⟩⟩
  · exact ⟨11 * 349, squarefree_mul_prime (p := 11) (q := 349) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 11) (q := 349) (by decide) (by decide)⟩, ⟨180, by norm_num⟩⟩
  · exact ⟨7 * 347, squarefree_mul_prime (p := 7) (q := 347) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 7) (q := 347) (by decide) (by decide)⟩, ⟨177, by norm_num⟩⟩
  · exact ⟨5 * 347, squarefree_mul_prime (p := 5) (q := 347) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 5) (q := 347) (by decide) (by decide)⟩, ⟨176, by norm_num⟩⟩
  · exact ⟨3 * 347, squarefree_mul_prime (p := 3) (q := 347) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 3) (q := 347) (by decide) (by decide)⟩, ⟨175, by norm_num⟩⟩
  · exact ⟨3 * 349, squarefree_mul_prime (p := 3) (q := 349) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 3) (q := 349) (by decide) (by decide)⟩, ⟨176, by norm_num⟩⟩
  · exact ⟨5 * 353, squarefree_mul_prime (p := 5) (q := 353) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 5) (q := 353) (by decide) (by decide)⟩, ⟨179, by norm_num⟩⟩
  · exact ⟨3 * 353, squarefree_mul_prime (p := 3) (q := 353) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 3) (q := 353) (by decide) (by decide)⟩, ⟨178, by norm_num⟩⟩
  · exact ⟨7 * 359, squarefree_mul_prime (p := 7) (q := 359) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 7) (q := 359) (by decide) (by decide)⟩, ⟨183, by norm_num⟩⟩
  · exact ⟨5 * 359, squarefree_mul_prime (p := 5) (q := 359) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 5) (q := 359) (by decide) (by decide)⟩, ⟨182, by norm_num⟩⟩
  · exact ⟨3 * 359, squarefree_mul_prime (p := 3) (q := 359) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 3) (q := 359) (by decide) (by decide)⟩, ⟨181, by norm_num⟩⟩
  · exact ⟨31 * 389, squarefree_mul_prime (p := 31) (q := 389) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 31) (q := 389) (by decide) (by decide)⟩, ⟨210, by norm_num⟩⟩
  · exact ⟨7 * 367, squarefree_mul_prime (p := 7) (q := 367) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 7) (q := 367) (by decide) (by decide)⟩, ⟨187, by norm_num⟩⟩
  · exact ⟨5 * 367, squarefree_mul_prime (p := 5) (q := 367) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 5) (q := 367) (by decide) (by decide)⟩, ⟨186, by norm_num⟩⟩
  · exact ⟨3 * 367, squarefree_mul_prime (p := 3) (q := 367) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 3) (q := 367) (by decide) (by decide)⟩, ⟨185, by norm_num⟩⟩
  · exact ⟨7 * 373, squarefree_mul_prime (p := 7) (q := 373) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 7) (q := 373) (by decide) (by decide)⟩, ⟨190, by norm_num⟩⟩
  · exact ⟨5 * 373, squarefree_mul_prime (p := 5) (q := 373) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 5) (q := 373) (by decide) (by decide)⟩, ⟨189, by norm_num⟩⟩
  · exact ⟨3 * 373, squarefree_mul_prime (p := 3) (q := 373) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 3) (q := 373) (by decide) (by decide)⟩, ⟨188, by norm_num⟩⟩
  · exact ⟨7 * 379, squarefree_mul_prime (p := 7) (q := 379) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 7) (q := 379) (by decide) (by decide)⟩, ⟨193, by norm_num⟩⟩
  · exact ⟨5 * 379, squarefree_mul_prime (p := 5) (q := 379) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 5) (q := 379) (by decide) (by decide)⟩, ⟨192, by norm_num⟩⟩
  · exact ⟨3 * 379, squarefree_mul_prime (p := 3) (q := 379) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 3) (q := 379) (by decide) (by decide)⟩, ⟨191, by norm_num⟩⟩
  · exact ⟨5 * 383, squarefree_mul_prime (p := 5) (q := 383) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 5) (q := 383) (by decide) (by decide)⟩, ⟨194, by norm_num⟩⟩
  · exact ⟨3 * 383, squarefree_mul_prime (p := 3) (q := 383) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 3) (q := 383) (by decide) (by decide)⟩, ⟨193, by norm_num⟩⟩
  · exact ⟨7 * 389, squarefree_mul_prime (p := 7) (q := 389) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 7) (q := 389) (by decide) (by decide)⟩, ⟨198, by norm_num⟩⟩
  · exact ⟨5 * 389, squarefree_mul_prime (p := 5) (q := 389) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 5) (q := 389) (by decide) (by decide)⟩, ⟨197, by norm_num⟩⟩
  · exact ⟨3 * 389, squarefree_mul_prime (p := 3) (q := 389) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 3) (q := 389) (by decide) (by decide)⟩, ⟨196, by norm_num⟩⟩
  · exact ⟨13 * 401, squarefree_mul_prime (p := 13) (q := 401) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 13) (q := 401) (by decide) (by decide)⟩, ⟨207, by norm_num⟩⟩
  · exact ⟨7 * 397, squarefree_mul_prime (p := 7) (q := 397) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 7) (q := 397) (by decide) (by decide)⟩, ⟨202, by norm_num⟩⟩
  · exact ⟨5 * 397, squarefree_mul_prime (p := 5) (q := 397) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 5) (q := 397) (by decide) (by decide)⟩, ⟨201, by norm_num⟩⟩
  · exact ⟨3 * 397, squarefree_mul_prime (p := 3) (q := 397) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 3) (q := 397) (by decide) (by decide)⟩, ⟨200, by norm_num⟩⟩
  · exact ⟨5 * 401, squarefree_mul_prime (p := 5) (q := 401) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 5) (q := 401) (by decide) (by decide)⟩, ⟨203, by norm_num⟩⟩
  · exact ⟨3 * 401, squarefree_mul_prime (p := 3) (q := 401) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 3) (q := 401) (by decide) (by decide)⟩, ⟨202, by norm_num⟩⟩
  · exact ⟨19 * 419, squarefree_mul_prime (p := 19) (q := 419) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 19) (q := 419) (by decide) (by decide)⟩, ⟨219, by norm_num⟩⟩
  · exact ⟨7 * 409, squarefree_mul_prime (p := 7) (q := 409) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 7) (q := 409) (by decide) (by decide)⟩, ⟨208, by norm_num⟩⟩
  · exact ⟨5 * 409, squarefree_mul_prime (p := 5) (q := 409) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 5) (q := 409) (by decide) (by decide)⟩, ⟨207, by norm_num⟩⟩
  · exact ⟨3 * 409, squarefree_mul_prime (p := 3) (q := 409) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 3) (q := 409) (by decide) (by decide)⟩, ⟨206, by norm_num⟩⟩
  · exact ⟨11 * 419, squarefree_mul_prime (p := 11) (q := 419) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 11) (q := 419) (by decide) (by decide)⟩, ⟨215, by norm_num⟩⟩
  · exact ⟨11 * 421, squarefree_mul_prime (p := 11) (q := 421) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 11) (q := 421) (by decide) (by decide)⟩, ⟨216, by norm_num⟩⟩
  · exact ⟨7 * 419, squarefree_mul_prime (p := 7) (q := 419) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 7) (q := 419) (by decide) (by decide)⟩, ⟨213, by norm_num⟩⟩
  · exact ⟨5 * 419, squarefree_mul_prime (p := 5) (q := 419) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 5) (q := 419) (by decide) (by decide)⟩, ⟨212, by norm_num⟩⟩
  · exact ⟨3 * 419, squarefree_mul_prime (p := 3) (q := 419) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 3) (q := 419) (by decide) (by decide)⟩, ⟨211, by norm_num⟩⟩
  · exact ⟨3 * 421, squarefree_mul_prime (p := 3) (q := 421) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 3) (q := 421) (by decide) (by decide)⟩, ⟨212, by norm_num⟩⟩
  · exact ⟨11 * 431, squarefree_mul_prime (p := 11) (q := 431) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 11) (q := 431) (by decide) (by decide)⟩, ⟨221, by norm_num⟩⟩
  · exact ⟨11 * 433, squarefree_mul_prime (p := 11) (q := 433) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 11) (q := 433) (by decide) (by decide)⟩, ⟨222, by norm_num⟩⟩
  · exact ⟨7 * 431, squarefree_mul_prime (p := 7) (q := 431) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 7) (q := 431) (by decide) (by decide)⟩, ⟨219, by norm_num⟩⟩
  · exact ⟨5 * 431, squarefree_mul_prime (p := 5) (q := 431) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 5) (q := 431) (by decide) (by decide)⟩, ⟨218, by norm_num⟩⟩
  · exact ⟨3 * 431, squarefree_mul_prime (p := 3) (q := 431) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 3) (q := 431) (by decide) (by decide)⟩, ⟨217, by norm_num⟩⟩
  · exact ⟨3 * 433, squarefree_mul_prime (p := 3) (q := 433) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 3) (q := 433) (by decide) (by decide)⟩, ⟨218, by norm_num⟩⟩
  · exact ⟨7 * 439, squarefree_mul_prime (p := 7) (q := 439) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 7) (q := 439) (by decide) (by decide)⟩, ⟨223, by norm_num⟩⟩
  · exact ⟨5 * 439, squarefree_mul_prime (p := 5) (q := 439) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 5) (q := 439) (by decide) (by decide)⟩, ⟨222, by norm_num⟩⟩
  · exact ⟨3 * 439, squarefree_mul_prime (p := 3) (q := 439) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 3) (q := 439) (by decide) (by decide)⟩, ⟨221, by norm_num⟩⟩
  · exact ⟨5 * 443, squarefree_mul_prime (p := 5) (q := 443) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 5) (q := 443) (by decide) (by decide)⟩, ⟨224, by norm_num⟩⟩
  · exact ⟨3 * 443, squarefree_mul_prime (p := 3) (q := 443) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 3) (q := 443) (by decide) (by decide)⟩, ⟨223, by norm_num⟩⟩
  · exact ⟨7 * 449, squarefree_mul_prime (p := 7) (q := 449) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 7) (q := 449) (by decide) (by decide)⟩, ⟨228, by norm_num⟩⟩
  · exact ⟨5 * 449, squarefree_mul_prime (p := 5) (q := 449) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 5) (q := 449) (by decide) (by decide)⟩, ⟨227, by norm_num⟩⟩
  · exact ⟨3 * 449, squarefree_mul_prime (p := 3) (q := 449) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 3) (q := 449) (by decide) (by decide)⟩, ⟨226, by norm_num⟩⟩
  · exact ⟨13 * 461, squarefree_mul_prime (p := 13) (q := 461) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 13) (q := 461) (by decide) (by decide)⟩, ⟨237, by norm_num⟩⟩
  · exact ⟨7 * 457, squarefree_mul_prime (p := 7) (q := 457) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 7) (q := 457) (by decide) (by decide)⟩, ⟨232, by norm_num⟩⟩
  · exact ⟨5 * 457, squarefree_mul_prime (p := 5) (q := 457) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 5) (q := 457) (by decide) (by decide)⟩, ⟨231, by norm_num⟩⟩
  · exact ⟨3 * 457, squarefree_mul_prime (p := 3) (q := 457) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 3) (q := 457) (by decide) (by decide)⟩, ⟨230, by norm_num⟩⟩
  · exact ⟨5 * 461, squarefree_mul_prime (p := 5) (q := 461) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 5) (q := 461) (by decide) (by decide)⟩, ⟨233, by norm_num⟩⟩
  · exact ⟨3 * 461, squarefree_mul_prime (p := 3) (q := 461) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 3) (q := 461) (by decide) (by decide)⟩, ⟨232, by norm_num⟩⟩
  · exact ⟨3 * 463, squarefree_mul_prime (p := 3) (q := 463) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 3) (q := 463) (by decide) (by decide)⟩, ⟨233, by norm_num⟩⟩
  · exact ⟨5 * 467, squarefree_mul_prime (p := 5) (q := 467) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 5) (q := 467) (by decide) (by decide)⟩, ⟨236, by norm_num⟩⟩
  · exact ⟨3 * 467, squarefree_mul_prime (p := 3) (q := 467) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 3) (q := 467) (by decide) (by decide)⟩, ⟨235, by norm_num⟩⟩
  · exact ⟨13 * 479, squarefree_mul_prime (p := 13) (q := 479) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 13) (q := 479) (by decide) (by decide)⟩, ⟨246, by norm_num⟩⟩
  · exact ⟨11 * 479, squarefree_mul_prime (p := 11) (q := 479) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 11) (q := 479) (by decide) (by decide)⟩, ⟨245, by norm_num⟩⟩
  · exact ⟨17 * 487, squarefree_mul_prime (p := 17) (q := 487) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 17) (q := 487) (by decide) (by decide)⟩, ⟨252, by norm_num⟩⟩
  · exact ⟨7 * 479, squarefree_mul_prime (p := 7) (q := 479) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 7) (q := 479) (by decide) (by decide)⟩, ⟨243, by norm_num⟩⟩
  · exact ⟨5 * 479, squarefree_mul_prime (p := 5) (q := 479) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 5) (q := 479) (by decide) (by decide)⟩, ⟨242, by norm_num⟩⟩
  · exact ⟨3 * 479, squarefree_mul_prime (p := 3) (q := 479) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 3) (q := 479) (by decide) (by decide)⟩, ⟨241, by norm_num⟩⟩
  · exact ⟨13 * 491, squarefree_mul_prime (p := 13) (q := 491) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 13) (q := 491) (by decide) (by decide)⟩, ⟨252, by norm_num⟩⟩
  · exact ⟨7 * 487, squarefree_mul_prime (p := 7) (q := 487) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 7) (q := 487) (by decide) (by decide)⟩, ⟨247, by norm_num⟩⟩
  · exact ⟨5 * 487, squarefree_mul_prime (p := 5) (q := 487) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 5) (q := 487) (by decide) (by decide)⟩, ⟨246, by norm_num⟩⟩
  · exact ⟨3 * 487, squarefree_mul_prime (p := 3) (q := 487) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 3) (q := 487) (by decide) (by decide)⟩, ⟨245, by norm_num⟩⟩
  · exact ⟨5 * 491, squarefree_mul_prime (p := 5) (q := 491) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 5) (q := 491) (by decide) (by decide)⟩, ⟨248, by norm_num⟩⟩
  · exact ⟨3 * 491, squarefree_mul_prime (p := 3) (q := 491) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 3) (q := 491) (by decide) (by decide)⟩, ⟨247, by norm_num⟩⟩
  · exact ⟨13 * 503, squarefree_mul_prime (p := 13) (q := 503) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 13) (q := 503) (by decide) (by decide)⟩, ⟨258, by norm_num⟩⟩
  · exact ⟨7 * 499, squarefree_mul_prime (p := 7) (q := 499) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 7) (q := 499) (by decide) (by decide)⟩, ⟨253, by norm_num⟩⟩
  · exact ⟨5 * 499, squarefree_mul_prime (p := 5) (q := 499) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 5) (q := 499) (by decide) (by decide)⟩, ⟨252, by norm_num⟩⟩
  · exact ⟨3 * 499, squarefree_mul_prime (p := 3) (q := 499) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 3) (q := 499) (by decide) (by decide)⟩, ⟨251, by norm_num⟩⟩
  · exact ⟨5 * 503, squarefree_mul_prime (p := 5) (q := 503) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 5) (q := 503) (by decide) (by decide)⟩, ⟨254, by norm_num⟩⟩
  · exact ⟨3 * 503, squarefree_mul_prime (p := 3) (q := 503) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 3) (q := 503) (by decide) (by decide)⟩, ⟨253, by norm_num⟩⟩
  · exact ⟨7 * 509, squarefree_mul_prime (p := 7) (q := 509) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 7) (q := 509) (by decide) (by decide)⟩, ⟨258, by norm_num⟩⟩
  · exact ⟨5 * 509, squarefree_mul_prime (p := 5) (q := 509) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 5) (q := 509) (by decide) (by decide)⟩, ⟨257, by norm_num⟩⟩
  · exact ⟨3 * 509, squarefree_mul_prime (p := 3) (q := 509) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 3) (q := 509) (by decide) (by decide)⟩, ⟨256, by norm_num⟩⟩
  · exact ⟨13 * 521, squarefree_mul_prime (p := 13) (q := 521) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 13) (q := 521) (by decide) (by decide)⟩, ⟨267, by norm_num⟩⟩
  · exact ⟨11 * 521, squarefree_mul_prime (p := 11) (q := 521) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 11) (q := 521) (by decide) (by decide)⟩, ⟨266, by norm_num⟩⟩
  · exact ⟨11 * 523, squarefree_mul_prime (p := 11) (q := 523) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 11) (q := 523) (by decide) (by decide)⟩, ⟨267, by norm_num⟩⟩
  · exact ⟨7 * 521, squarefree_mul_prime (p := 7) (q := 521) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 7) (q := 521) (by decide) (by decide)⟩, ⟨264, by norm_num⟩⟩
  · exact ⟨5 * 521, squarefree_mul_prime (p := 5) (q := 521) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 5) (q := 521) (by decide) (by decide)⟩, ⟨263, by norm_num⟩⟩
  · exact ⟨3 * 521, squarefree_mul_prime (p := 3) (q := 521) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 3) (q := 521) (by decide) (by decide)⟩, ⟨262, by norm_num⟩⟩
  · exact ⟨3 * 523, squarefree_mul_prime (p := 3) (q := 523) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 3) (q := 523) (by decide) (by decide)⟩, ⟨263, by norm_num⟩⟩
  · exact ⟨19 * 541, squarefree_mul_prime (p := 19) (q := 541) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 19) (q := 541) (by decide) (by decide)⟩, ⟨280, by norm_num⟩⟩
  · exact ⟨17 * 541, squarefree_mul_prime (p := 17) (q := 541) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 17) (q := 541) (by decide) (by decide)⟩, ⟨279, by norm_num⟩⟩
  · exact ⟨31 * 557, squarefree_mul_prime (p := 31) (q := 557) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 31) (q := 557) (by decide) (by decide)⟩, ⟨294, by norm_num⟩⟩
  · exact ⟨13 * 541, squarefree_mul_prime (p := 13) (q := 541) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 13) (q := 541) (by decide) (by decide)⟩, ⟨277, by norm_num⟩⟩
  · exact ⟨11 * 541, squarefree_mul_prime (p := 11) (q := 541) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 11) (q := 541) (by decide) (by decide)⟩, ⟨276, by norm_num⟩⟩
  · exact ⟨31 * 563, squarefree_mul_prime (p := 31) (q := 563) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 31) (q := 563) (by decide) (by decide)⟩, ⟨297, by norm_num⟩⟩
  · exact ⟨7 * 541, squarefree_mul_prime (p := 7) (q := 541) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 7) (q := 541) (by decide) (by decide)⟩, ⟨274, by norm_num⟩⟩
  · exact ⟨5 * 541, squarefree_mul_prime (p := 5) (q := 541) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 5) (q := 541) (by decide) (by decide)⟩, ⟨273, by norm_num⟩⟩
  · exact ⟨3 * 541, squarefree_mul_prime (p := 3) (q := 541) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 3) (q := 541) (by decide) (by decide)⟩, ⟨272, by norm_num⟩⟩
  · exact ⟨7 * 547, squarefree_mul_prime (p := 7) (q := 547) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 7) (q := 547) (by decide) (by decide)⟩, ⟨277, by norm_num⟩⟩
  · exact ⟨5 * 547, squarefree_mul_prime (p := 5) (q := 547) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 5) (q := 547) (by decide) (by decide)⟩, ⟨276, by norm_num⟩⟩
  · exact ⟨3 * 547, squarefree_mul_prime (p := 3) (q := 547) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 3) (q := 547) (by decide) (by decide)⟩, ⟨275, by norm_num⟩⟩
  · exact ⟨11 * 557, squarefree_mul_prime (p := 11) (q := 557) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 11) (q := 557) (by decide) (by decide)⟩, ⟨284, by norm_num⟩⟩
  · exact ⟨23 * 571, squarefree_mul_prime (p := 23) (q := 571) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 23) (q := 571) (by decide) (by decide)⟩, ⟨297, by norm_num⟩⟩
  · exact ⟨7 * 557, squarefree_mul_prime (p := 7) (q := 557) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 7) (q := 557) (by decide) (by decide)⟩, ⟨282, by norm_num⟩⟩
  · exact ⟨5 * 557, squarefree_mul_prime (p := 5) (q := 557) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 5) (q := 557) (by decide) (by decide)⟩, ⟨281, by norm_num⟩⟩
  · exact ⟨3 * 557, squarefree_mul_prime (p := 3) (q := 557) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 3) (q := 557) (by decide) (by decide)⟩, ⟨280, by norm_num⟩⟩
  · exact ⟨7 * 563, squarefree_mul_prime (p := 7) (q := 563) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 7) (q := 563) (by decide) (by decide)⟩, ⟨285, by norm_num⟩⟩
  · exact ⟨5 * 563, squarefree_mul_prime (p := 5) (q := 563) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 5) (q := 563) (by decide) (by decide)⟩, ⟨284, by norm_num⟩⟩
  · exact ⟨3 * 563, squarefree_mul_prime (p := 3) (q := 563) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 3) (q := 563) (by decide) (by decide)⟩, ⟨283, by norm_num⟩⟩
  · exact ⟨7 * 569, squarefree_mul_prime (p := 7) (q := 569) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 7) (q := 569) (by decide) (by decide)⟩, ⟨288, by norm_num⟩⟩
  · exact ⟨5 * 569, squarefree_mul_prime (p := 5) (q := 569) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 5) (q := 569) (by decide) (by decide)⟩, ⟨287, by norm_num⟩⟩
  · exact ⟨3 * 569, squarefree_mul_prime (p := 3) (q := 569) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 3) (q := 569) (by decide) (by decide)⟩, ⟨286, by norm_num⟩⟩
  · exact ⟨3 * 571, squarefree_mul_prime (p := 3) (q := 571) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 3) (q := 571) (by decide) (by decide)⟩, ⟨287, by norm_num⟩⟩
  · exact ⟨7 * 577, squarefree_mul_prime (p := 7) (q := 577) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 7) (q := 577) (by decide) (by decide)⟩, ⟨292, by norm_num⟩⟩
  · exact ⟨5 * 577, squarefree_mul_prime (p := 5) (q := 577) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 5) (q := 577) (by decide) (by decide)⟩, ⟨291, by norm_num⟩⟩
  · exact ⟨3 * 577, squarefree_mul_prime (p := 3) (q := 577) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 3) (q := 577) (by decide) (by decide)⟩, ⟨290, by norm_num⟩⟩
  · exact ⟨11 * 587, squarefree_mul_prime (p := 11) (q := 587) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 11) (q := 587) (by decide) (by decide)⟩, ⟨299, by norm_num⟩⟩
  · exact ⟨23 * 601, squarefree_mul_prime (p := 23) (q := 601) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 23) (q := 601) (by decide) (by decide)⟩, ⟨312, by norm_num⟩⟩
  · exact ⟨7 * 587, squarefree_mul_prime (p := 7) (q := 587) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 7) (q := 587) (by decide) (by decide)⟩, ⟨297, by norm_num⟩⟩
  · exact ⟨5 * 587, squarefree_mul_prime (p := 5) (q := 587) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 5) (q := 587) (by decide) (by decide)⟩, ⟨296, by norm_num⟩⟩
  · exact ⟨3 * 587, squarefree_mul_prime (p := 3) (q := 587) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 3) (q := 587) (by decide) (by decide)⟩, ⟨295, by norm_num⟩⟩
  · exact ⟨7 * 593, squarefree_mul_prime (p := 7) (q := 593) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 7) (q := 593) (by decide) (by decide)⟩, ⟨300, by norm_num⟩⟩
  · exact ⟨5 * 593, squarefree_mul_prime (p := 5) (q := 593) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 5) (q := 593) (by decide) (by decide)⟩, ⟨299, by norm_num⟩⟩
  · exact ⟨3 * 593, squarefree_mul_prime (p := 3) (q := 593) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 3) (q := 593) (by decide) (by decide)⟩, ⟨298, by norm_num⟩⟩
  · exact ⟨7 * 599, squarefree_mul_prime (p := 7) (q := 599) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 7) (q := 599) (by decide) (by decide)⟩, ⟨303, by norm_num⟩⟩
  · exact ⟨5 * 599, squarefree_mul_prime (p := 5) (q := 599) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 5) (q := 599) (by decide) (by decide)⟩, ⟨302, by norm_num⟩⟩
  · exact ⟨3 * 599, squarefree_mul_prime (p := 3) (q := 599) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 3) (q := 599) (by decide) (by decide)⟩, ⟨301, by norm_num⟩⟩
  · exact ⟨3 * 601, squarefree_mul_prime (p := 3) (q := 601) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 3) (q := 601) (by decide) (by decide)⟩, ⟨302, by norm_num⟩⟩
  · exact ⟨7 * 607, squarefree_mul_prime (p := 7) (q := 607) (by decide) (by decide) (by omega), ⟨by positivity, omega_mul_prime (p := 7) (q := 607) (by decide) (by decide)⟩, ⟨307, by norm_num⟩⟩
