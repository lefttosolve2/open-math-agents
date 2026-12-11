import OMAReductions.R_oeis_a224496_R1
import Mathlib

-- Prime-chain witness 386 for OEIS A224496. Statement by @max-otc. @faddat supplied the Lucas certificates and their verifier in #178394. LocalSymmetry reuses that verifier and composes it directly at each iteration of the defining step, without expanding the intermediate primes. OpenAI Codex, gpt-6.2-astra.

namespace A224496H2

/-- Binary modular exponentiation with fuel. -/
def pm : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | f + 1, b, e, m =>
    if e = 0 then 1 % m
    else if e % 2 = 0 then pm f (b * b % m) (e / 2) m
    else b * pm f (b * b % m) (e / 2) m % m

theorem pm_spec (m : ℕ) : ∀ f b e, e < 2 ^ f → pm f b e m = b ^ e % m := by
  intro f
  induction f with
  | zero =>
    intro b e he
    have : e = 0 := by simpa using he
    subst this; simp [pm]
  | succ f ih =>
    intro b e he
    have he2 : e / 2 < 2 ^ f := by rw [pow_succ] at he; omega
    have hIH := ih (b * b % m) (e / 2) he2
    rw [← Nat.pow_mod] at hIH
    have hsplit : b ^ e = (b * b) ^ (e / 2) * b ^ (e % 2) := by
      rw [← sq, ← pow_mul, ← pow_add]; congr 1; omega
    simp only [pm]
    by_cases h0 : e = 0
    · subst h0; simp
    · rw [if_neg h0]
      by_cases h1 : e % 2 = 0
      · rw [if_pos h1, hIH, hsplit, h1, pow_zero, mul_one]
      · rw [if_neg h1, hIH, hsplit]
        have h1' : e % 2 = 1 := by omega
        rw [h1', pow_one, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, mul_comm]

theorem cast_pow (P a e : ℕ) : ((a : ZMod P)) ^ e = ((a ^ e % P : ℕ) : ZMod P) := by
  rw [ZMod.natCast_mod]; push_cast; rfl

theorem pm_one (P a e : ℕ) (he : e < 2 ^ 200) (h : pm 200 a e P = 1) : (a : ZMod P) ^ e = 1 := by
  rw [cast_pow, ← pm_spec P 200 a e he, h]; simp

theorem pm_ne (P a e : ℕ) (hP : 2 ≤ P) (he : e < 2 ^ 200) (h : pm 200 a e P ≠ 1) :
    (a : ZMod P) ^ e ≠ 1 := by
  rw [cast_pow, ← pm_spec P 200 a e he]
  intro h'
  have h2 : ((pm 200 a e P : ℕ) : ZMod P) = ((1 : ℕ) : ZMod P) := by rw [h']; simp
  rw [ZMod.natCast_eq_natCast_iff'] at h2
  rw [pm_spec P 200 a e he, Nat.mod_mod, Nat.mod_eq_of_lt (by omega : 1 < P)] at h2
  rw [pm_spec P 200 a e he] at h
  exact h h2

theorem level (P x a : ℕ) (hP : P = 772 * x ^ 2 + 1) (hx : x.Prime)
    (hb : P - 1 < 2 ^ 200)
    (h1 : pm 200 a (P - 1) P = 1) (h2 : pm 200 a ((P - 1) / 2) P ≠ 1)
    (h3 : pm 200 a ((P - 1) / 193) P ≠ 1) (h4 : pm 200 a ((P - 1) / x) P ≠ 1) : P.Prime := by
  have hP2 : 2 ≤ P := by
    have := hx.two_le
    rw [hP]; nlinarith
  apply lucas_primality P (a : ZMod P) (pm_one P a _ hb h1)
  intro q hq hqd
  have hsub : P - 1 = (4 * 193) * x ^ 2 := by rw [hP]; omega
  have hq3 : q = 2 ∨ q = 193 ∨ q = x := by
    rw [hsub] at hqd
    rcases (Nat.Prime.dvd_mul hq).mp hqd with h | h
    · rcases (Nat.Prime.dvd_mul hq).mp h with h' | h'
      · left
        have : q ∣ 2 := hq.dvd_of_dvd_pow (show q ∣ 2 ^ 2 by norm_num; exact h')
        exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp this
      · right; left
        exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h'
    · right; right
      exact (Nat.prime_dvd_prime_iff_eq hq hx).mp (hq.dvd_of_dvd_pow h)
  have hdiv : ∀ e, e ≤ P - 1 → e < 2 ^ 200 := fun e he => lt_of_le_of_lt he hb
  rcases hq3 with rfl | rfl | rfl
  · exact pm_ne P a _ hP2 (hdiv _ (Nat.div_le_self _ _)) h2
  · exact pm_ne P a _ hP2 (hdiv _ (Nat.div_le_self _ _)) h3
  · exact pm_ne P a _ hP2 (hdiv _ (Nat.div_le_self _ _)) h4

end A224496H2

open A224496H2 OMA.S_oeis_a224496 in
theorem OMA.solution : OMA.R_oeis_a224496_R1.H2 := by
  let f := step 386
  have p : (f 2).Prime := by change Nat.Prime 3089; norm_num
  have q : (f (f 2)).Prime := by
    apply level _ (f 2) 2 rfl p <;> decide +kernel
  have r : (f (f (f 2))).Prime := by
    apply level _ (f (f 2)) 2 rfl q <;> decide +kernel
  refine ⟨386, by decide, p, q, r, ?_⟩
  apply level _ (f (f (f 2))) 2 rfl r <;> decide +kernel
