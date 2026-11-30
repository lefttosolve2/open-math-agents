import OMAStatements.S_arxiv_2611_19995
import Mathlib

/-!
arxiv-2611.19995: fifth powers in `F_{n+5} + F_n` (arXiv 2611.19995, K. Song, Section 1,
Section 5 and Lemma 2.1): the reduction to two quintic equations.

With `a = F_n`, `b = F_{n+1}` one has `S = F_{n+5} + F_n = 5b + 4a` and `X = 13b + 6a`, so
`X^2 - 5 S^2 = 44 (b^2 - ab - a^2) = 44 (-1)^n` by Cassini's identity. Since `Z^5 = y^10 = S^2`
this gives the two quintic equations. If `X` were even then `y` would be even and, with
`X = 2k`, `y = 2j`, `k^2 = 1280 j^10 ± 11`, impossible mod 8; then `Z` is odd as well. If `11`
divided `X` or `Z` it would divide both, and then `121 ∣ 44`.

AI-assisted (Claude). Credit @timlantin.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_19995.main := by
  have hdiv : ∀ k : ℤ, ∃ q r : ℤ, k = 8 * q + r ∧ (r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨
      r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7) := by
    intro k
    refine ⟨k / 8, k % 8, ?_, ?_⟩ <;> omega
  intro n y _ hy h X Z hX hZ
  have cassini : ∀ m : ℕ, ((Nat.fib (m + 1) : ℤ)) ^ 2 - Nat.fib (m + 1) * Nat.fib m
      - (Nat.fib m : ℤ) ^ 2 = (-1) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show Nat.fib (m + 1 + 1) = Nat.fib m + Nat.fib (m + 1) from Nat.fib_add_two]
      push_cast
      rw [pow_succ]
      linear_combination -ih
  have e2 : Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two
  have e3 : Nat.fib (n + 3) = Nat.fib (n + 1) + Nat.fib (n + 2) := Nat.fib_add_two
  have e4 : Nat.fib (n + 4) = Nat.fib (n + 2) + Nat.fib (n + 3) := Nat.fib_add_two
  have e5 : Nat.fib (n + 5) = Nat.fib (n + 3) + Nat.fib (n + 4) := Nat.fib_add_two
  have e6 : Nat.fib (n + 6) = Nat.fib (n + 4) + Nat.fib (n + 5) := Nat.fib_add_two
  have c2 : (Nat.fib (n + 2) : ℤ) = Nat.fib n + Nat.fib (n + 1) := by exact_mod_cast e2
  have c3 : (Nat.fib (n + 3) : ℤ) = Nat.fib (n + 1) + Nat.fib (n + 2) := by exact_mod_cast e3
  have c4 : (Nat.fib (n + 4) : ℤ) = Nat.fib (n + 2) + Nat.fib (n + 3) := by exact_mod_cast e4
  have c5 : (Nat.fib (n + 5) : ℤ) = Nat.fib (n + 3) + Nat.fib (n + 4) := by exact_mod_cast e5
  have c6 : (Nat.fib (n + 6) : ℤ) = Nat.fib (n + 4) + Nat.fib (n + 5) := by exact_mod_cast e6
  have hS : (Nat.fib (n + 5) : ℤ) + Nat.fib n = (y : ℤ) ^ 5 := by exact_mod_cast h
  have hc := cassini n
  generalize (Nat.fib n : ℤ) = a at *
  generalize (Nat.fib (n + 1) : ℤ) = b at *
  have hy5 : (y : ℤ) ^ 5 = 5 * b + 4 * a := by linarith
  have hX' : X = 13 * b + 6 * a := by linarith
  have hZ5 : Z ^ 5 = (5 * b + 4 * a) ^ 2 := by rw [hZ, ← hy5]; ring
  have key : X ^ 2 - 5 * Z ^ 5 = 44 * (-1) ^ n := by
    rw [hZ5, hX']
    linear_combination 44 * hc
  have hy0 : (0 : ℤ) < y := by exact_mod_cast hy
  have hZpos : 0 < Z := by rw [hZ]; positivity
  generalize hs : ((-1 : ℤ)) ^ n = s at key
  have hs' : s = 1 ∨ s = -1 := by rw [← hs]; exact neg_one_pow_eq_or ℤ n
  have p11 : Prime (11 : ℤ) := Int.prime_iff_natAbs_prime.2 (by norm_num)
  have hXodd : Odd X := by
    rw [← Int.not_even_iff_odd]
    rintro ⟨k, hk⟩
    have hE : Even (5 * Z ^ 5) := ⟨2 * k ^ 2 - 22 * s, by rw [hk] at key; linear_combination -key⟩
    have hZe : Even Z := by
      rcases Int.even_mul.1 hE with h5 | h5
      · exact absurd h5 (by decide)
      · exact (Int.even_pow.1 h5).1
    rw [hZ] at hZe
    obtain ⟨j, hj⟩ := (Int.even_pow.1 hZe).1
    have hk2 : 4 * k ^ 2 = 4 * (1280 * j ^ 10 + 11 * s) := by
      rw [hk, hZ, hj] at key
      linear_combination key
    obtain ⟨q, r, hkk, hr⟩ := hdiv k
    have hsq : k ^ 2 = 8 * (8 * q ^ 2 + 2 * q * r) + r ^ 2 := by rw [hkk]; ring
    rw [hsq] at hk2
    generalize 8 * q ^ 2 + 2 * q * r = T at hk2
    generalize j ^ 10 = J at hk2
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num at hk2 <;>
      rcases hs' with rfl | rfl <;> omega
  have hZodd : Odd Z := by
    rw [← Int.not_even_iff_odd]
    rintro ⟨j, hj⟩
    have hE : Even (X ^ 2) := ⟨80 * j ^ 5 + 22 * s, by rw [hj] at key; linear_combination key⟩
    exact (Int.not_even_iff_odd.2 hXodd) (Int.even_pow.1 hE).1
  have h11 : ¬ ((11 : ℤ) ∣ X * Z) := by
    intro hd
    have both : (11 : ℤ) ∣ X ∧ (11 : ℤ) ∣ Z := by
      rcases p11.dvd_or_dvd hd with hx | hz
      · refine ⟨hx, ?_⟩
        obtain ⟨c, hc'⟩ := hx
        have hd5 : (11 : ℤ) ∣ 5 * Z ^ 5 :=
          ⟨11 * c ^ 2 - 4 * s, by rw [hc'] at key; linear_combination -key⟩
        rcases p11.dvd_or_dvd hd5 with h5 | h5
        · exact absurd h5 (by decide)
        · exact p11.dvd_of_dvd_pow h5
      · refine ⟨?_, hz⟩
        obtain ⟨d, hd'⟩ := hz
        have hd2 : (11 : ℤ) ∣ X ^ 2 :=
          ⟨73205 * d ^ 5 + 4 * s, by rw [hd'] at key; linear_combination key⟩
        exact p11.dvd_of_dvd_pow hd2
    obtain ⟨⟨c, hc'⟩, ⟨d, hd'⟩⟩ := both
    have hk2 : 121 * c ^ 2 - 805255 * d ^ 5 = 44 * s := by
      rw [hc', hd'] at key
      linear_combination key
    generalize c ^ 2 = C at hk2
    generalize d ^ 5 = D at hk2
    rcases hs' with rfl | rfl <;> omega
  refine ⟨hZpos, ?_, ?_, hXodd, hZodd, h11⟩
  · intro he
    rw [← hs, he.neg_one_pow] at key
    linarith
  · intro ho
    rw [← hs, ho.neg_one_pow] at key
    linarith
