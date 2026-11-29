import OMAStatements.S_oeis_a240239
import Mathlib

-- Problem: A240239: if a prime q = 2 k p +- 1 divides the composite Fibonacci number F(p), p prime,
-- then k is not congruent to 5 modulo 10.
-- Upstream: formal-conjectures statements/oeis-a240239.lean:0 (declaration OMA.S_oeis_a240239.main)
-- Credit: @npnelson (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
Proof. Suppose k = 5 (mod 10). F(2) = 1 has no prime divisor, so p = 2a + 1 is odd.

* q = 2kp + 1: k and p are odd, so q = 3 (mod 4). But q divides F(2a+1) = F(a+1)^2 + F(a)^2 with
  F(a), F(a+1) coprime, so -1 is a square modulo q and q is not 3 modulo 4.
* q = 2kp - 1: then q = 4 (mod 5), so 5 is a square modulo q by quadratic reciprocity, say
  5 = s^2. Binet's formula holds in ZMod q in the form s 2^n F(n) = (1+s)^n - (1-s)^n, and
  Fermat's little theorem gives q | F(q-1). Hence q divides gcd(F(p), F(q-1)) = F(gcd(p, q-1)),
  and gcd(p, q - 1) = gcd(p, 2kp - 2) = 1, so q divides F(1) = 1.
-/

namespace FibDivProof

/-- Binet's formula in `ZMod q` when `5 = s * s`. -/
theorem binet (q : ℕ) (s : ZMod q) (hs : (5 : ZMod q) = s * s) (n : ℕ) :
    s * 2 ^ n * (Nat.fib n : ZMod q) = (1 + s) ^ n - (1 - s) ^ n ∧
      s * 2 ^ (n + 1) * (Nat.fib (n + 1) : ZMod q) = (1 + s) ^ (n + 1) - (1 - s) ^ (n + 1) := by
  induction n with
  | zero =>
    refine ⟨by simp, ?_⟩
    simp only [zero_add, pow_one, Nat.fib_one, Nat.cast_one, mul_one]
    ring
  | succ n ih =>
    obtain ⟨h0, h1⟩ := ih
    refine ⟨h1, ?_⟩
    have hf : Nat.fib (n + 1 + 1) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two
    have hA2 : (1 + s) ^ 2 = 2 * (1 + s) + 4 := by linear_combination (-1 : ZMod q) * hs
    have hB2 : (1 - s) ^ 2 = 2 * (1 - s) + 4 := by linear_combination (-1 : ZMod q) * hs
    have hA : (1 + s) ^ (n + 1 + 1) = 2 * (1 + s) ^ (n + 1) + 4 * (1 + s) ^ n := by
      linear_combination (1 + s) ^ n * hA2
    have hB : (1 - s) ^ (n + 1 + 1) = 2 * (1 - s) ^ (n + 1) + 4 * (1 - s) ^ n := by
      linear_combination (1 - s) ^ n * hB2
    rw [hf, hA, hB]
    push_cast
    linear_combination 4 * h0 + 2 * h1

/-- A prime `q ≡ 4 (mod 5)` divides `F (q - 1)`. -/
theorem dvd_fib_pred (q : ℕ) (hq : q.Prime) (h5 : q % 5 = 4) : q ∣ Nat.fib (q - 1) := by
  have hq2 : q ≠ 2 := by omega
  have hsq : IsSquare ((q : ℕ) : ZMod 5) := by
    have h : ((q : ℕ) : ZMod 5) = ((4 : ℕ) : ZMod 5) :=
      (ZMod.natCast_eq_natCast_iff' q 4 5).2 (by omega)
    rw [h]
    exact ⟨2, by decide⟩
  have : Fact q.Prime := ⟨hq⟩
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  obtain ⟨s, hs⟩ :=
    (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := 5) (q := q) (by norm_num) hq2).1 hsq
  have hs' : (5 : ZMod q) = s * s := by simpa using hs
  have hb := (binet q s hs' (q - 1)).1
  have h2 : (2 : ZMod q) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod q) = 0 := by simpa using h
    have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff _ _).1 h')
    have := hq.two_le
    omega
  have h4 : (4 : ZMod q) ≠ 0 := by
    have e : (4 : ZMod q) = 2 * 2 := by norm_num
    rw [e]
    exact mul_ne_zero h2 h2
  have hAB : (1 + s) * (1 - s) = -4 := by linear_combination hs'
  have hA : (1 + s) ≠ 0 := by
    intro h
    rw [h, zero_mul] at hAB
    exact h4 (by linear_combination hAB)
  have hB : (1 - s) ≠ 0 := by
    intro h
    rw [h, mul_zero] at hAB
    exact h4 (by linear_combination hAB)
  rw [ZMod.pow_card_sub_one_eq_one hA, ZMod.pow_card_sub_one_eq_one hB, sub_self] at hb
  have hs0 : s ≠ 0 := by
    intro h
    rw [h, mul_zero] at hs'
    have h' : ((5 : ℕ) : ZMod q) = 0 := by simpa using hs'
    have hd := (ZMod.natCast_eq_zero_iff _ _).1 h'
    have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5)).1 hd
    omega
  have hfib : ((Nat.fib (q - 1) : ℕ) : ZMod q) = 0 := by
    rcases mul_eq_zero.1 hb with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact absurd h hs0
      · exact absurd h (pow_ne_zero _ h2)
    · exact h
  exact (ZMod.natCast_eq_zero_iff _ _).1 hfib

end FibDivProof

theorem OMA.solution : type_of% @OMA.S_oeis_a240239.main := by
  rintro q p k ⟨hp, -, hq, hdvd⟩ hform hk
  have hp2 : p ≠ 2 := by
    rintro rfl
    have h1 : Nat.fib 2 = 1 := rfl
    rw [h1] at hdvd
    have := Nat.le_of_dvd one_pos hdvd
    have := hq.two_le
    omega
  have hpodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · exact h
  obtain ⟨a, ha⟩ : ∃ a, p = 2 * a + 1 := ⟨p / 2, by omega⟩
  have : Fact q.Prime := ⟨hq⟩
  have hk5 : 5 ≤ k := by omega
  have h2kp : 20 ≤ 2 * k * p := by
    have := hp.two_le
    nlinarith [Nat.mul_le_mul hk5 this]
  rcases hform with hplus | hminus
  · have hq4 : q % 4 = 3 := by
      obtain ⟨j, hj⟩ : ∃ j, k = 2 * j + 1 := ⟨k / 2, by omega⟩
      have e : 2 * (2 * j + 1) * (2 * a + 1) + 1 = 4 * (2 * j * a + j + a) + 3 := by ring
      rw [hplus, hj, ha, e]
      omega
    have hsum : (Nat.fib (a + 1) : ZMod q) ^ 2 = -(Nat.fib a : ZMod q) ^ 2 := by
      have h0 : ((Nat.fib p : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hdvd
      rw [ha, Nat.fib_two_mul_add_one] at h0
      push_cast at h0
      linear_combination h0
    have hy : (Nat.fib a : ZMod q) ≠ 0 := by
      intro h
      rw [h] at hsum
      have h1 : (Nat.fib (a + 1) : ZMod q) = 0 := by simpa using hsum
      have d1 := (ZMod.natCast_eq_zero_iff _ _).1 h
      have d2 := (ZMod.natCast_eq_zero_iff _ _).1 h1
      have hg := Nat.dvd_gcd d1 d2
      have hc : Nat.gcd (Nat.fib a) (Nat.fib (a + 1)) = 1 := Nat.fib_coprime_fib_succ a
      rw [hc] at hg
      have := Nat.le_of_dvd one_pos hg
      have := hq.two_le
      omega
    exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq' hy hsum hq4
  · have hq5 : q % 5 = 4 := by
      obtain ⟨j, hj⟩ : ∃ j, k = 10 * j + 5 := ⟨k / 10, by omega⟩
      have h1 : 2 * (10 * j + 5) * p = 5 * (4 * j * p + 2 * p) := by ring
      have h2 : 1 ≤ 4 * j * p + 2 * p := by
        have := hp.two_le
        omega
      rw [hminus, hj, h1]
      omega
    have hd2 := FibDivProof.dvd_fib_pred q hq hq5
    have hg : Nat.gcd p (q - 1) = 1 := by
      refine (Nat.Prime.coprime_iff_not_dvd hp).2 ?_
      intro hd
      have h3 : q - 1 + 2 = 2 * k * p := by omega
      have h4 : p ∣ q - 1 + 2 := by
        rw [h3]
        exact dvd_mul_left p _
      have h5 : p ∣ 2 := (Nat.dvd_add_right hd).1 h4
      have := Nat.le_of_dvd (by norm_num) h5
      have := hp.two_le
      omega
    have hfg : q ∣ Nat.fib (Nat.gcd p (q - 1)) := by
      rw [Nat.fib_gcd]
      exact Nat.dvd_gcd hdvd hd2
    rw [hg] at hfg
    have h1 : Nat.fib 1 = 1 := rfl
    rw [h1] at hfg
    have := Nat.le_of_dvd one_pos hfg
    have := hq.two_le
    omega
