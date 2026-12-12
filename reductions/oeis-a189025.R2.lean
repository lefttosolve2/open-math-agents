import OMAStatements.S_oeis_a189025
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# A189025 via strict records of consecutive prime gaps

Source: https://oeis.org/A189025
Credit: @MacChan1203

At the first failing integer n, take the surrounding primes p and q.
The right endpoint q - 1 of the prime-free run must also fail. Moreover
any earlier gap at least as long would already have failed at its own
right endpoint. Hence only strict records need to be considered.
-/

namespace OMA.R_oeis_a189025_R2

/-- Finite verification, in integer arithmetic with the strict endpoint. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n ≤ 100000000 →
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n - p)^2 < 4 * n

/-- Test just the last integer before the next prime in each new record gap. -/
def H2 : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → p < q →
    (∀ r : ℕ, p < r → r < q → ¬ r.Prime) →
    100000000 < q - 1 →
    (∀ a b : ℕ, a.Prime → b.Prime → a < b →
      (∀ r : ℕ, a < r → r < b → ¬ r.Prime) → a < p → b - a < q - p) →
    (q - 1 - p)^2 < 4 * (q - 1)

/-- Success at a right endpoint propagates left as far as its witness. -/
lemma shorten {p n m : ℕ} (hp : 2 ≤ p) (hpn : p ≤ n) (hnm : n ≤ m)
    (h : (m - p)^2 < 4 * m) : (n - p)^2 < 4 * n := by
  by_cases hs : n - p ≤ 1
  · have := Nat.pow_le_pow_left hs 2
    omega
  have he : m - p = (n - p) + (m - n) := by omega
  rw [he] at h
  have hnm' : m = n + (m - n) := by omega
  nlinarith [Nat.mul_le_mul_right (m - n) (show 2 ≤ n - p by omega)]

lemma all_indices (small : H1) (records : H2) (k : ℕ) (hk : 2 ≤ k) :
    ∃ p : ℕ, p.Prime ∧ p ≤ k ∧ (k - p)^2 < 4 * k := by
  classical
  by_contra hbad
  have bad : ∃ n : ℕ, 2 ≤ n ∧ ¬ ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n - p)^2 < 4 * n :=
    ⟨k, hk, hbad⟩
  let n := Nat.find bad
  obtain ⟨hn, fail⟩ := Nat.find_spec bad
  change 2 ≤ n at hn
  change ¬ ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n - p)^2 < 4 * n at fail
  have large : 100000000 < n := lt_of_not_ge fun h => fail (small n hn h)
  let p := Nat.findGreatest Nat.Prime n
  have hp : p.Prime := Nat.findGreatest_spec hn Nat.prime_two
  have hpn : p ≤ n := Nat.findGreatest_le n
  have more := Nat.exists_infinite_primes (n + 1)
  let q := Nat.find more
  have hq : n + 1 ≤ q ∧ q.Prime := Nat.find_spec more
  have gap : ∀ r : ℕ, p < r → r < q → ¬ r.Prime := by
    intro r hpr hrq hr
    by_cases hrn : r ≤ n
    · exact (Nat.findGreatest_is_greatest hpr hrn) hr
    · exact Nat.find_min more hrq ⟨by omega, hr⟩
  apply fail
  refine ⟨p, hp, hpn, shorten hp.two_le hpn (show n ≤ q - 1 by omega) ?_⟩
  apply records p q hp hq.2 (by omega) gap (by omega)
  intro a b ha hb hab empty hap
  have hbp : b ≤ p := le_of_not_gt fun h => empty p hap h hp
  have ha2 := ha.two_le
  have good : ∃ r : ℕ, r.Prime ∧ r ≤ b - 1 ∧ (b - 1 - r)^2 < 4 * (b - 1) := by
    by_contra h
    exact Nat.find_min bad (m := b - 1) (show b - 1 < n by omega) ⟨by omega, h⟩
  obtain ⟨r, hr, hrb, hfit⟩ := good
  have hra : r ≤ a := le_of_not_gt fun h => empty r h (by omega) hr
  by_contra hshort
  have hdist : n - p ≤ b - 1 - r := by omega
  exact fail ⟨p, hp, hpn, lt_of_le_of_lt (Nat.pow_le_pow_left hdist 2)
    (lt_of_lt_of_le hfit (by omega))⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a189025.main := by
  intro small records n hn
  constructor
  · intro absent
    by_contra hne
    obtain ⟨p, hp, hpn, hfit⟩ := all_indices small records n (by omega)
    apply absent
    refine ⟨p, hp, ?_, hpn⟩
    have hh : ((n - p : ℕ) : ℝ)^2 < 4 * (n : ℝ) := by exact_mod_cast hfit
    have hs : ((n - p : ℕ) : ℝ) / 2 < Real.sqrt (n : ℝ) := by
      apply (Real.lt_sqrt (by positivity)).2
      linarith
    rw [Nat.cast_sub hpn] at hs
    linarith
  · rintro rfl ⟨p, hp, _, hle⟩
    have := hp.two_le
    omega

end OMA.R_oeis_a189025_R2
