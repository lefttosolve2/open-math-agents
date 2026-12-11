import OMAStatements.S_mo_273933

-- Reduction mo-273933.R1: squarefree primitive parts of Fibonacci numbers.
-- Credit: @GoodBadBitcoin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# The question is the Wall–Sun–Sun problem

Write `F` for the Fibonacci numbers and `L n` for the least common multiple of the `F d` over the
proper divisors `d` of `n`. The statement says `F n / L n` is squarefree for `n ≠ 6`.

* `H1` is the open core: if `p ^ 2 ∣ F n` for a prime `p`, then `p` already divides `F d` for a
  proper divisor `d` of `n`. With `z` the least positive index with `p ∣ F z`, this says
  `p ^ 2 ∤ F z`, that is, `p` is not a Wall–Sun–Sun prime. No Wall–Sun–Sun prime is known
  (none below `2 ^ 64`), and none is expected to be provably absent. `H1` is also necessary:
  if it fails for `p, n`, then `p ∤ L n`, so `p ^ 2 ∣ F n / L n`.
* `H2` is a known theorem (lifting the exponent for Fibonacci numbers): if `p ∣ F m` and `q` is
  prime, then the exponent of `p` in `F (m * q)` exceeds that in `F m` by at most one, except for
  `p = q = 2` with `F m ≡ 2 (mod 4)` (as in `F 3 = 2`, `F 6 = 8`).

Proof of `main`. Suppose `p ^ 2 ∣ F n / L n`. Then `p ^ 2 ∣ F n`, so by `H1` some proper divisor
`d` of `n` has `p ∣ F d`. Take a prime `q` dividing `n / d` and `m = n / q`; then `d ∣ m`, so
`p ∣ F m`. If `H2` applies to `(p, q, m)`, it gives `v_p (F n) ≤ v_p (F m) + 1`, and `F m ∣ L n`,
so `p ^ 2 ∤ F n / L n`. Otherwise `p = q = 2` and `F m ≡ 2 (mod 4)`, so `m ≡ 3 (mod 6)` and
`n = 6 t` with `t` odd, `t ≠ 1`. Then take a prime `q'` dividing `t` and `m' = n / q'`; now
`6 ∣ m'`, so `8 ∣ F m'` and `H2` applies to `(2, q', m')`.
-/

namespace OMA.R_mo_273933_R1

open OMA.S_mo_273933

/-- Open core: no Wall–Sun–Sun primes (a square of a prime enters the Fibonacci numbers only at
an index where the prime itself is no longer new). -/
def H1 : Prop := ∀ p n : ℕ, p.Prime → 0 < n → p ^ 2 ∣ Nat.fib n →
  ∃ d ∈ n.properDivisors, p ∣ Nat.fib d

/-- Known: lifting the exponent for Fibonacci numbers, in the form used here. -/
def H2 : Prop := ∀ p q m k : ℕ, p.Prime → q.Prime → 0 < m → p ∣ Nat.fib m →
  (p = 2 → q = 2 → 4 ∣ Nat.fib m) → p ^ (k + 2) ∣ Nat.fib (m * q) → p ^ (k + 1) ∣ Nat.fib m

lemma fib_per (r t : ℕ) : Nat.fib (r + 6 * t) % 4 = Nat.fib r % 4 := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h := Nat.fib_add (r + 6 * t) 5
    have e5 : Nat.fib 5 = 5 := rfl
    have e6 : Nat.fib (5 + 1) = 8 := rfl
    rw [e5, e6] at h
    have e : r + 6 * (t + 1) = r + 6 * t + 5 + 1 := by ring
    rw [e, h]
    omega

lemma mod6_of_fib (m : ℕ) (h2 : 2 ∣ Nat.fib m) (h4 : ¬ 4 ∣ Nat.fib m) : m % 6 = 3 := by
  have h := fib_per (m % 6) (m / 6)
  rw [Nat.mod_add_div] at h
  have hr : m % 6 < 6 := Nat.mod_lt _ (by norm_num)
  have f0 : Nat.fib 0 = 0 := rfl
  have f1 : Nat.fib 1 = 1 := rfl
  have f2 : Nat.fib 2 = 1 := rfl
  have f3 : Nat.fib 3 = 2 := rfl
  have f4 : Nat.fib 4 = 3 := rfl
  have f5 : Nat.fib 5 = 5 := rfl
  generalize m % 6 = r at h hr ⊢
  interval_cases r
  · rw [f0] at h; omega
  · rw [f1] at h; omega
  · rw [f2] at h; omega
  · rfl
  · rw [f4] at h; omega
  · rw [f5] at h; omega

theorem main : H1 → H2 → type_of% @OMA.S_mo_273933.main := by
  intro h1 h2 n hn hn6
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hpp
  have hL : n.properDivisors.lcm Nat.fib ∣ Nat.fib n :=
    Finset.lcm_dvd (fun d hd => Nat.fib_dvd d n (Nat.mem_properDivisors.mp hd).1)
  have hF : leftover n * n.properDivisors.lcm Nat.fib = Nat.fib n := Nat.div_mul_cancel hL
  have hsq : p ^ 2 ∣ Nat.fib n := by
    rw [sq, ← hF]
    exact Dvd.dvd.mul_right hpp _
  obtain ⟨d, hd, hpd⟩ := h1 p n hp hn hsq
  obtain ⟨hdn, hdlt⟩ := Nat.mem_properDivisors.mp hd
  have claim : ∃ m q : ℕ, 0 < m ∧ q.Prime ∧ n = m * q ∧ p ∣ Nat.fib m ∧
      (p = 2 → q = 2 → 4 ∣ Nat.fib m) := by
    obtain ⟨e, rfl⟩ := hdn
    have hd0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
    have he1 : e ≠ 1 := by rintro rfl; simp at hdlt
    have he0 : 0 < e := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
    obtain ⟨u, hu⟩ := Nat.minFac_dvd e
    have hq := Nat.minFac_prime he1
    have hu0 : 0 < u := Nat.pos_of_ne_zero (by rintro rfl; rw [mul_zero] at hu; omega)
    have hpm : p ∣ Nat.fib (d * u) := hpd.trans (Nat.fib_dvd d (d * u) (dvd_mul_right d u))
    have hn' : d * e = d * u * e.minFac := by
      conv_lhs => rw [hu]
      ring
    by_cases hex : p = 2 → e.minFac = 2 → 4 ∣ Nat.fib (d * u)
    · exact ⟨d * u, e.minFac, Nat.mul_pos hd0 hu0, hq, hn', hpm, hex⟩
    · push Not at hex
      obtain ⟨hp2, hq2, h4⟩ := hex
      subst hp2
      have h3 := mod6_of_fib (d * u) hpm h4
      obtain ⟨s, hs⟩ : ∃ s, d * u = 3 + 6 * s := ⟨d * u / 6, by omega⟩
      have hn2 : d * e = 6 * (2 * s + 1) := by rw [hn', hq2, hs]; ring
      have ht1 : 2 * s + 1 ≠ 1 := by
        intro h
        apply hn6
        rw [hn2, h]
      obtain ⟨w, hw⟩ := Nat.minFac_dvd (2 * s + 1)
      have hq' := Nat.minFac_prime ht1
      have hw0 : 0 < w := Nat.pos_of_ne_zero (by rintro rfl; rw [mul_zero] at hw; omega)
      have h8 : 8 ∣ Nat.fib (6 * w) := by
        have := Nat.fib_dvd 6 (6 * w) (dvd_mul_right 6 w)
        have e6 : Nat.fib 6 = 8 := rfl
        rwa [e6] at this
      refine ⟨6 * w, (2 * s + 1).minFac, by omega, hq', ?_, ?_, ?_⟩
      · rw [hn2]
        conv_lhs => rw [hw]
        ring
      · exact (by norm_num : (2 : ℕ) ∣ 8).trans h8
      · intro _ _
        exact (by norm_num : (4 : ℕ) ∣ 8).trans h8
  obtain ⟨m, q, hm0, hq, rfl, hpm, hex⟩ := claim
  have hmprop : m ∈ (m * q).properDivisors := by
    rw [Nat.mem_properDivisors]
    refine ⟨dvd_mul_right m q, ?_⟩
    have := hq.two_le
    nlinarith
  have hmL : Nat.fib m ∣ (m * q).properDivisors.lcm Nat.fib := Finset.dvd_lcm hmprop
  have hfm : Nat.fib m ≠ 0 := (Nat.fib_pos.mpr hm0).ne'
  have := Fact.mk hp
  have hv : p ^ padicValNat p (Nat.fib m) ∣ Nat.fib m := pow_padicValNat_dvd
  have hbig : p ^ (padicValNat p (Nat.fib m) + 2) ∣ Nat.fib (m * q) := by
    rw [← hF, pow_add, mul_comm (p ^ _) (p ^ 2), sq]
    exact Nat.mul_dvd_mul hpp (hv.trans hmL)
  exact pow_succ_padicValNat_not_dvd hfm
    (h2 p q m (padicValNat p (Nat.fib m)) hp hq hm0 hpm hex hbig)

end OMA.R_mo_273933_R1
