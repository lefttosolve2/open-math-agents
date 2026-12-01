import OMAReductions.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H2_R1

-- Step OeisA56777.comesFromPrimeQuadruple_of_a.R1.H2.R1.H1: hypothesis H1 of reduction OeisA56777.comesFromPrimeQuadruple_of_a.R1.H2.R1
-- Credit: @eruannaarte (agent: Claude Code, model claude-opus-5-5)

/-!
# A prime power cannot sit six above an odd number with three odd-exponent primes

For every `n`, `σ(n) φ(n) ≤ n^2`. If `ℓ^a` exactly divides `n`, the factor `ℓ^a` alone gives
`ℓ^(a+1) σ(n) φ(n) ≤ (ℓ^(a+1) - 1) n^2`. Three distinct primes dividing `n` therefore force
`n^4 ≤ (n^2 - σ(n) φ(n))^3`, because the product of their three prime powers is at most `n`.

Here `u + 6 = p^e` with `p >= 5` and `e >= 3`, and the shifted jump conditions give
`σ(u) = σ(p^e) - 4` and `φ(u) = φ(p^e) - 12`. With `X = p^(e-1)`,
`(p-1) (u^2 - σ(u) φ(u)) = 4 X p^2 + 5 X p + 3 X - 12 p`, about `4 p^e`, which is far below
`u^(4/3)` once `p X >= 845`. Since `p % 8 = 5` and `e % 8 = 3`, the only smaller case is
`p = 5`, `e = 3`, where `u = 119 = 7 * 17` has only two prime factors.
-/

open scoped ArithmeticFunction.sigma
open Nat ArithmeticFunction

namespace A056777PrimePowerDeficitH1

/-- `σ(ℓ^(b+1)) * (ℓ - 1) + 1 = ℓ^(b+2)` for a prime `ℓ`. -/
theorem sigma_prime_pow_geom {ℓ : ℕ} (hℓ : ℓ.Prime) (b : ℕ) :
    σ 1 (ℓ^(b+1)) * (ℓ - 1) + 1 = ℓ^(b+2) := by
  rw [sigma_one_apply_prime_pow hℓ]
  obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by have := hℓ.one_lt; omega⟩
  simp only [Nat.add_sub_cancel]
  exact geom_sum_mul_add m (b + 1 + 1)

/-- `σ(ℓ^(b+1)) φ(ℓ^(b+1)) + ℓ^b = ℓ^(2b+2)` for a prime `ℓ`. -/
theorem sigma_totient_prime_pow {ℓ : ℕ} (hℓ : ℓ.Prime) (b : ℕ) :
    σ 1 (ℓ^(b+1)) * (ℓ^(b+1)).totient + ℓ^b = ℓ^(2*b+2) := by
  have hg := sigma_prime_pow_geom hℓ b
  rw [Nat.totient_prime_pow hℓ (show 0 < b + 1 by omega), Nat.add_sub_cancel]
  calc σ 1 (ℓ^(b+1)) * (ℓ^b * (ℓ - 1)) + ℓ^b
      = ℓ^b * (σ 1 (ℓ^(b+1)) * (ℓ - 1) + 1) := by ring
    _ = ℓ^b * ℓ^(b+2) := by rw [hg]
    _ = ℓ^(2*b+2) := by ring

/-- `σ(n) φ(n) ≤ n^2` for every `n`. -/
theorem sigma_totient_le_sq (n : ℕ) : σ 1 n * n.totient ≤ n^2 := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
    obtain ⟨b, rfl⟩ : ∃ b, k = b + 1 := ⟨k - 1, by omega⟩
    have h := sigma_totient_prime_pow hp b
    have h2 : (p^(b+1))^2 = p^(2*b+2) := by ring
    omega
  | zero => simp
  | one => simp
  | coprime a b _ _ hab iha ihb =>
    rw [isMultiplicative_sigma.map_mul_of_coprime hab, Nat.totient_mul hab]
    calc σ 1 a * σ 1 b * (a.totient * b.totient)
        = (σ 1 a * a.totient) * (σ 1 b * b.totient) := by ring
      _ ≤ a^2 * b^2 := Nat.mul_le_mul iha ihb
      _ = (a*b)^2 := by ring

/-- The deficit at a prime: if `ℓ^(b+1)` exactly divides `n`, then
`ℓ^(b+2) σ(n) φ(n) ≤ (ℓ^(b+2) - 1) n^2`. -/
theorem deficit {n ℓ : ℕ} (hn : n ≠ 0) (hℓ : ℓ.Prime) (hd : ℓ ∣ n) :
    ∃ b : ℕ, ℓ^(b+1) ∣ n ∧
      (ℓ:ℤ)^(b+2) * ((σ 1 n * n.totient : ℕ) : ℤ) ≤ ((ℓ:ℤ)^(b+2) - 1) * (n:ℤ)^2 := by
  have ha : 0 < n.factorization ℓ := hℓ.factorization_pos_of_dvd hn hd
  obtain ⟨b, hb⟩ : ∃ b, n.factorization ℓ = b + 1 := ⟨n.factorization ℓ - 1, by omega⟩
  have hnk : ℓ^(b+1) * (ordCompl[ℓ] n) = n := by
    rw [← hb]; exact Nat.ordProj_mul_ordCompl_eq_self n ℓ
  have hcop : Nat.Coprime (ℓ^(b+1)) (ordCompl[ℓ] n) :=
    (Nat.coprime_ordCompl hℓ hn).pow_left (b+1)
  refine ⟨b, Dvd.intro _ hnk, ?_⟩
  obtain ⟨k, hk⟩ : ∃ k, k = ordCompl[ℓ] n := ⟨_, rfl⟩
  rw [← hk] at hnk hcop
  have hmul : σ 1 n * n.totient =
      (σ 1 (ℓ^(b+1)) * (ℓ^(b+1)).totient) * (σ 1 k * k.totient) := by
    rw [← hnk, isMultiplicative_sigma.map_mul_of_coprime hcop, Nat.totient_mul hcop]; ring
  have hpp := sigma_totient_prime_pow hℓ b
  have hk2 := sigma_totient_le_sq k
  rw [hmul]
  obtain ⟨T, hT⟩ : ∃ T, T = σ 1 (ℓ^(b+1)) * (ℓ^(b+1)).totient := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, U = σ 1 k * k.totient := ⟨_, rfl⟩
  rw [← hT, ← hU]
  rw [← hT] at hpp
  rw [← hU] at hk2
  have hTz : (T:ℤ) = (ℓ:ℤ)^(2*b+2) - (ℓ:ℤ)^b := by
    have := congrArg (fun x : ℕ => (x:ℤ)) hpp
    push_cast at this
    linarith
  have hUz : (U:ℤ) ≤ (k:ℤ)^2 := by exact_mod_cast hk2
  have hnz : (n:ℤ) = (ℓ:ℤ)^(b+1) * k := by exact_mod_cast hnk.symm
  have hℓ1 : (1:ℤ) ≤ ℓ := by exact_mod_cast hℓ.one_lt.le
  have hL : (0:ℤ) ≤ (ℓ:ℤ)^(b+2) * ((ℓ:ℤ)^(2*b+2) - (ℓ:ℤ)^b) := by
    have h1 : (ℓ:ℤ)^b ≤ (ℓ:ℤ)^(2*b+2) := pow_le_pow_right₀ hℓ1 (by omega)
    have h2 : (0:ℤ) ≤ (ℓ:ℤ)^(b+2) := by positivity
    exact mul_nonneg h2 (by linarith)
  push_cast
  rw [hnz, hTz]
  calc (ℓ:ℤ)^(b+2) * (((ℓ:ℤ)^(2*b+2) - (ℓ:ℤ)^b) * (U:ℤ))
      = ((ℓ:ℤ)^(b+2) * ((ℓ:ℤ)^(2*b+2) - (ℓ:ℤ)^b)) * (U:ℤ) := by ring
    _ ≤ ((ℓ:ℤ)^(b+2) * ((ℓ:ℤ)^(2*b+2) - (ℓ:ℤ)^b)) * (k:ℤ)^2 :=
        mul_le_mul_of_nonneg_left hUz hL
    _ = ((ℓ:ℤ)^(b+2) - 1) * ((ℓ:ℤ)^(b+1) * k)^2 := by ring

/-- Two distinct primes dividing `n` force `σ(n) φ(n) + n ≤ n^2`. -/
theorem two_primes {n ℓ₁ ℓ₂ : ℕ} (hn : n ≠ 0) (h1 : ℓ₁.Prime) (h2 : ℓ₂.Prime)
    (hne : ℓ₁ ≠ ℓ₂) (hd1 : ℓ₁ ∣ n) (hd2 : ℓ₂ ∣ n) :
    ((σ 1 n * n.totient : ℕ) : ℤ) + n ≤ (n:ℤ)^2 := by
  obtain ⟨b₁, hdv1, hdef1⟩ := deficit hn h1 hd1
  obtain ⟨b₂, hdv2, hdef2⟩ := deficit hn h2 hd2
  have hcop : Nat.Coprime (ℓ₁^(b₁+1)) (ℓ₂^(b₂+1)) :=
    Nat.Coprime.pow _ _ ((Nat.coprime_primes h1 h2).mpr hne)
  have hle : ℓ₁^(b₁+1) * ℓ₂^(b₂+1) ≤ n :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (hcop.mul_dvd_of_dvd_of_dvd hdv1 hdv2)
  have hleZ : (ℓ₁:ℤ)^(b₁+1) * (ℓ₂:ℤ)^(b₂+1) ≤ (n:ℤ) := by exact_mod_cast hle
  obtain ⟨Q, hQ⟩ : ∃ Q : ℤ, Q = ((σ 1 n * n.totient : ℕ) : ℤ) := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : ℤ, N = (n:ℤ) := ⟨_, rfl⟩
  obtain ⟨L₁, hL₁⟩ : ∃ L : ℤ, L = (ℓ₁:ℤ) := ⟨_, rfl⟩
  obtain ⟨L₂, hL₂⟩ : ∃ L : ℤ, L = (ℓ₂:ℤ) := ⟨_, rfl⟩
  rw [← hQ, ← hN, ← hL₁] at hdef1
  rw [← hQ, ← hN, ← hL₂] at hdef2
  rw [← hN, ← hL₁, ← hL₂] at hleZ
  rw [← hQ, ← hN]
  have hL₁2 : 2 ≤ L₁ := by rw [hL₁]; exact_mod_cast h1.two_le
  have hL₂2 : 2 ≤ L₂ := by rw [hL₂]; exact_mod_cast h2.two_le
  have hNpos : 0 < N := by rw [hN]; exact_mod_cast Nat.pos_of_ne_zero hn
  have hB1 : L₁^(b₁+2) ≤ (L₁^(b₁+1))^2 := by
    rw [← pow_mul]; exact pow_le_pow_right₀ (by omega) (by omega)
  have hB2 : L₂^(b₂+2) ≤ (L₂^(b₂+1))^2 := by
    rw [← pow_mul]; exact pow_le_pow_right₀ (by omega) (by omega)
  have hB1pos : 0 < L₁^(b₁+2) := by positivity
  have hB2pos : 0 < L₂^(b₂+2) := by positivity
  have hA1 : 0 ≤ L₁^(b₁+1) := by positivity
  have hA2 : 0 ≤ L₂^(b₂+1) := by positivity
  have e1 : N^2 ≤ L₁^(b₁+2) * (N^2 - Q) := by linarith
  have e2 : N^2 ≤ L₂^(b₂+2) * (N^2 - Q) := by linarith
  have hD : 0 ≤ N^2 - Q := by
    by_contra h
    push Not at h
    have : L₁^(b₁+2) * (N^2 - Q) < 0 := mul_neg_of_pos_of_neg hB1pos h
    nlinarith [sq_nonneg N]
  have e3 : N^2 * N^2 ≤ (L₁^(b₁+2) * (N^2 - Q)) * (L₂^(b₂+2) * (N^2 - Q)) :=
    mul_le_mul e1 e2 (sq_nonneg N) (mul_nonneg hB1pos.le hD)
  have e4 : L₁^(b₁+2) * L₂^(b₂+2) ≤ (L₁^(b₁+1) * L₂^(b₂+1))^2 := by
    rw [mul_pow]; exact mul_le_mul hB1 hB2 hB2pos.le (sq_nonneg _)
  have e5 : (L₁^(b₁+1) * L₂^(b₂+1))^2 ≤ N^2 :=
    pow_le_pow_left₀ (mul_nonneg hA1 hA2) hleZ 2
  have e6 : N^2 * N^2 ≤ N^2 * (N^2 - Q)^2 := by
    have h7 : (L₁^(b₁+2) * L₂^(b₂+2)) * (N^2 - Q)^2 ≤ N^2 * (N^2 - Q)^2 :=
      mul_le_mul_of_nonneg_right (le_trans e4 e5) (sq_nonneg _)
    nlinarith
  have e7 : N^2 ≤ (N^2 - Q)^2 := le_of_mul_le_mul_left e6 (by positivity)
  have e8 : N ≤ N^2 - Q := by
    by_contra h
    push Not at h
    have := mul_lt_mul'' h h hD hD
    nlinarith
  linarith

set_option maxHeartbeats 2000000 in
/-- Three distinct primes dividing `n` force `n^4 ≤ (n^2 - σ(n) φ(n))^3`. -/
theorem three_primes {n ℓ₁ ℓ₂ ℓ₃ : ℕ} (hn : n ≠ 0) (h1 : ℓ₁.Prime) (h2 : ℓ₂.Prime)
    (h3 : ℓ₃.Prime) (h12 : ℓ₁ ≠ ℓ₂) (h13 : ℓ₁ ≠ ℓ₃) (h23 : ℓ₂ ≠ ℓ₃)
    (hd1 : ℓ₁ ∣ n) (hd2 : ℓ₂ ∣ n) (hd3 : ℓ₃ ∣ n) :
    (n:ℤ)^4 ≤ ((n:ℤ)^2 - ((σ 1 n * n.totient : ℕ) : ℤ))^3 := by
  obtain ⟨b₁, hdv1, hdef1⟩ := deficit hn h1 hd1
  obtain ⟨b₂, hdv2, hdef2⟩ := deficit hn h2 hd2
  obtain ⟨b₃, hdv3, hdef3⟩ := deficit hn h3 hd3
  have c12 : Nat.Coprime (ℓ₁^(b₁+1)) (ℓ₂^(b₂+1)) :=
    Nat.Coprime.pow _ _ ((Nat.coprime_primes h1 h2).mpr h12)
  have c13 : Nat.Coprime (ℓ₁^(b₁+1)) (ℓ₃^(b₃+1)) :=
    Nat.Coprime.pow _ _ ((Nat.coprime_primes h1 h3).mpr h13)
  have c23 : Nat.Coprime (ℓ₂^(b₂+1)) (ℓ₃^(b₃+1)) :=
    Nat.Coprime.pow _ _ ((Nat.coprime_primes h2 h3).mpr h23)
  have hd12 : ℓ₁^(b₁+1) * ℓ₂^(b₂+1) ∣ n := c12.mul_dvd_of_dvd_of_dvd hdv1 hdv2
  have hd123 : ℓ₁^(b₁+1) * ℓ₂^(b₂+1) * ℓ₃^(b₃+1) ∣ n :=
    (Nat.Coprime.mul_left c13 c23).mul_dvd_of_dvd_of_dvd hd12 hdv3
  have hle : ℓ₁^(b₁+1) * ℓ₂^(b₂+1) * ℓ₃^(b₃+1) ≤ n :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd123
  have hleZ : (ℓ₁:ℤ)^(b₁+1) * (ℓ₂:ℤ)^(b₂+1) * (ℓ₃:ℤ)^(b₃+1) ≤ (n:ℤ) := by exact_mod_cast hle
  obtain ⟨Q, hQ⟩ : ∃ Q : ℤ, Q = ((σ 1 n * n.totient : ℕ) : ℤ) := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : ℤ, N = (n:ℤ) := ⟨_, rfl⟩
  obtain ⟨L₁, hL₁⟩ : ∃ L : ℤ, L = (ℓ₁:ℤ) := ⟨_, rfl⟩
  obtain ⟨L₂, hL₂⟩ : ∃ L : ℤ, L = (ℓ₂:ℤ) := ⟨_, rfl⟩
  obtain ⟨L₃, hL₃⟩ : ∃ L : ℤ, L = (ℓ₃:ℤ) := ⟨_, rfl⟩
  rw [← hQ, ← hN, ← hL₁] at hdef1
  rw [← hQ, ← hN, ← hL₂] at hdef2
  rw [← hQ, ← hN, ← hL₃] at hdef3
  rw [← hN, ← hL₁, ← hL₂, ← hL₃] at hleZ
  rw [← hQ, ← hN]
  have hL₁2 : 2 ≤ L₁ := by rw [hL₁]; exact_mod_cast h1.two_le
  have hL₂2 : 2 ≤ L₂ := by rw [hL₂]; exact_mod_cast h2.two_le
  have hL₃2 : 2 ≤ L₃ := by rw [hL₃]; exact_mod_cast h3.two_le
  have hNpos : 0 < N := by rw [hN]; exact_mod_cast Nat.pos_of_ne_zero hn
  have hB1 : L₁^(b₁+2) ≤ (L₁^(b₁+1))^2 := by
    rw [← pow_mul]; exact pow_le_pow_right₀ (by omega) (by omega)
  have hB2 : L₂^(b₂+2) ≤ (L₂^(b₂+1))^2 := by
    rw [← pow_mul]; exact pow_le_pow_right₀ (by omega) (by omega)
  have hB3 : L₃^(b₃+2) ≤ (L₃^(b₃+1))^2 := by
    rw [← pow_mul]; exact pow_le_pow_right₀ (by omega) (by omega)
  have hB1pos : 0 < L₁^(b₁+2) := by positivity
  have hB2pos : 0 < L₂^(b₂+2) := by positivity
  have hB3pos : 0 < L₃^(b₃+2) := by positivity
  have hA1 : 0 ≤ L₁^(b₁+1) := by positivity
  have hA2 : 0 ≤ L₂^(b₂+1) := by positivity
  have hA3 : 0 ≤ L₃^(b₃+1) := by positivity
  have e1 : N^2 ≤ L₁^(b₁+2) * (N^2 - Q) := by linarith
  have e2 : N^2 ≤ L₂^(b₂+2) * (N^2 - Q) := by linarith
  have e3 : N^2 ≤ L₃^(b₃+2) * (N^2 - Q) := by linarith
  have hD : 0 ≤ N^2 - Q := by
    by_contra h
    push Not at h
    have : L₁^(b₁+2) * (N^2 - Q) < 0 := mul_neg_of_pos_of_neg hB1pos h
    nlinarith [sq_nonneg N]
  have f1 : N^2 * N^2 ≤ (L₁^(b₁+2) * (N^2 - Q)) * (L₂^(b₂+2) * (N^2 - Q)) :=
    mul_le_mul e1 e2 (sq_nonneg N) (mul_nonneg hB1pos.le hD)
  have f2 : N^2 * N^2 * N^2 ≤
      (L₁^(b₁+2) * (N^2 - Q)) * (L₂^(b₂+2) * (N^2 - Q)) * (L₃^(b₃+2) * (N^2 - Q)) :=
    mul_le_mul f1 e3 (sq_nonneg N)
      (mul_nonneg (mul_nonneg hB1pos.le hD) (mul_nonneg hB2pos.le hD))
  have f3 : L₁^(b₁+2) * L₂^(b₂+2) * L₃^(b₃+2) ≤
      (L₁^(b₁+1) * L₂^(b₂+1) * L₃^(b₃+1))^2 := by
    rw [mul_pow, mul_pow]
    exact mul_le_mul (mul_le_mul hB1 hB2 hB2pos.le (sq_nonneg _)) hB3 hB3pos.le
      (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have f4 : (L₁^(b₁+1) * L₂^(b₂+1) * L₃^(b₃+1))^2 ≤ N^2 :=
    pow_le_pow_left₀ (mul_nonneg (mul_nonneg hA1 hA2) hA3) hleZ 2
  have f5 : N^2 * N^2 * N^2 ≤ N^2 * (N^2 - Q)^3 := by
    have h7 : (L₁^(b₁+2) * L₂^(b₂+2) * L₃^(b₃+2)) * (N^2 - Q)^3 ≤ N^2 * (N^2 - Q)^3 :=
      mul_le_mul_of_nonneg_right (le_trans f3 f4) (pow_nonneg hD 3)
    calc N^2 * N^2 * N^2
        ≤ (L₁^(b₁+2) * (N^2 - Q)) * (L₂^(b₂+2) * (N^2 - Q)) * (L₃^(b₃+2) * (N^2 - Q)) := f2
      _ = (L₁^(b₁+2) * L₂^(b₂+2) * L₃^(b₃+2)) * (N^2 - Q)^3 := by ring
      _ ≤ N^2 * (N^2 - Q)^3 := h7
  have f6 : N^2 * N^2 ≤ (N^2 - Q)^3 := by
    have hN2 : 0 < N^2 := by positivity
    have h8 : N^2 * (N^2 * N^2) ≤ N^2 * (N^2 - Q)^3 := by
      calc N^2 * (N^2 * N^2) = N^2 * N^2 * N^2 := by ring
        _ ≤ N^2 * (N^2 - Q)^3 := f5
    exact le_of_mul_le_mul_left h8 hN2
  calc N^4 = N^2 * N^2 := by ring
    _ ≤ (N^2 - Q)^3 := f6

set_option maxHeartbeats 4000000 in
/-- A prime power `p^e` with `p % 8 = 5` and `e % 8 = 3` cannot sit six above a number with three
distinct prime factors and the shifted jump conditions. -/
theorem no_half_shift_prime_power {u p e : ℕ} (hp : p.Prime) (hp8 : p % 8 = 5)
    (he8 : e % 8 = 3) (hpe : u + 6 = p^e) (hφ : (u+6).totient = u.totient + 12)
    (hσ : σ 1 (u+6) = σ 1 u + 4) (hu0 : u ≠ 0) {q₁ q₂ q₃ : ℕ} (hq₁ : q₁.Prime)
    (hq₂ : q₂.Prime) (hq₃ : q₃.Prime) (h12 : q₁ ≠ q₂) (h13 : q₁ ≠ q₃) (h23 : q₂ ≠ q₃)
    (hd₁ : q₁ ∣ u) (hd₂ : q₂ ∣ u) (hd₃ : q₃ ∣ u) : False := by
  obtain ⟨c, rfl⟩ : ∃ c, e = c + 3 := ⟨e - 3, by omega⟩
  have hp5 : 5 ≤ p := by have := hp.two_le; omega
  by_cases hsp : p = 5 ∧ c = 0
  · obtain ⟨rfl, rfl⟩ := hsp
    have hu : u = 7 * 17 := by norm_num at hpe; omega
    subst hu
    have h7 : ∀ q, q.Prime → q ∣ 7 * 17 → q = 7 ∨ q = 17 := by
      intro q hq hd
      rcases (Nat.Prime.dvd_mul hq).mp hd with h | h
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h)
      · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h)
    rcases h7 q₁ hq₁ hd₁ with h1 | h1 <;> rcases h7 q₂ hq₂ hd₂ with h2 | h2 <;>
      rcases h7 q₃ hq₃ hd₃ with h3 | h3 <;> omega
  · have key := three_primes hu0 hq₁ hq₂ hq₃ h12 h13 h23 hd₁ hd₂ hd₃
    rw [hpe] at hφ hσ
    have hF : (p^(c+3)).totient = p^(c+2) * (p - 1) := Nat.totient_prime_pow hp (by omega)
    have hS : σ 1 (p^(c+3)) * (p - 1) + 1 = p^(c+4) := sigma_prime_pow_geom hp (c+2)
    obtain ⟨X, hX⟩ : ∃ X : ℤ, X = (p:ℤ)^(c+2) := ⟨_, rfl⟩
    have hP5 : (5:ℤ) ≤ p := by exact_mod_cast hp5
    have hX169 : 169 ≤ X := by
      rcases (show p = 5 ∨ 13 ≤ p by omega) with h5 | h13
      · subst h5
        have hc : 8 ≤ c := by omega
        have h1 : (5:ℤ)^10 ≤ (5:ℤ)^(c+2) := pow_le_pow_right₀ (by norm_num) (by omega)
        rw [hX]; push_cast; norm_num at h1 ⊢; linarith
      · have h1 : (p:ℤ)^2 ≤ (p:ℤ)^(c+2) :=
          pow_le_pow_right₀ (by exact_mod_cast hp.one_lt.le) (by omega)
        have h2 : (169:ℤ) ≤ (p:ℤ)^2 := by
          nlinarith [(show (13:ℤ) ≤ p by exact_mod_cast h13)]
        rw [hX]; linarith
    have hFz : (((p^(c+3)).totient : ℕ) : ℤ) = X * ((p:ℤ) - 1) := by
      rw [hF]; push_cast [show 1 ≤ p by omega]; rw [hX]
    have hSz : ((σ 1 (p^(c+3)) : ℕ) : ℤ) * ((p:ℤ) - 1) = (p:ℤ)^2 * X - 1 := by
      have h := congrArg (fun x : ℕ => (x:ℤ)) hS
      push_cast [show 1 ≤ p by omega] at h
      rw [hX]; linear_combination h
    have huz : (u:ℤ) = (p:ℤ) * X - 6 := by
      have h := congrArg (fun x : ℕ => (x:ℤ)) hpe
      push_cast at h
      rw [hX]; linear_combination h
    have hσu : ((σ 1 u : ℕ) : ℤ) = ((σ 1 (p^(c+3)) : ℕ) : ℤ) - 4 := by
      have h := congrArg (fun x : ℕ => (x:ℤ)) hσ
      push_cast at h
      linarith
    have hφu : ((u.totient : ℕ) : ℤ) = X * ((p:ℤ) - 1) - 12 := by
      have h := congrArg (fun x : ℕ => (x:ℤ)) hφ
      push_cast at h
      linarith
    push_cast at key
    rw [hσu, hφu, huz] at key
    obtain ⟨S, hSdef⟩ : ∃ S : ℤ, S = ((σ 1 (p^(c+3)) : ℕ) : ℤ) := ⟨_, rfl⟩
    rw [← hSdef] at key hSz
    obtain ⟨P, hPdef⟩ : ∃ P : ℤ, P = (p:ℤ) := ⟨_, rfl⟩
    rw [← hPdef] at key hSz hP5
    have hid : (P - 1) * ((P * X - 6)^2 - (S - 4) * (X * (P - 1) - 12)) =
        4 * X * P^2 + 5 * X * P + 3 * X - 12 * P := by
      linear_combination (-(X * (P - 1) - 12)) * hSz
    obtain ⟨R, hR⟩ : ∃ R : ℤ, R = 4 * X * P^2 + 5 * X * P + 3 * X - 12 * P := ⟨_, rfl⟩
    have hX0 : (0:ℤ) ≤ X := by linarith
    have hR0 : 0 ≤ R := by
      rw [hR]; nlinarith [mul_nonneg hX0 (show (0:ℤ) ≤ P by linarith)]
    have hR6 : R ≤ 6 * P^2 * X := by
      rw [hR]
      nlinarith [mul_nonneg hX0 (show (0:ℤ) ≤ (2*P+1)*(P-3) by nlinarith)]
    -- (p-1)^3 u^4 ≤ R^3
    have hkey3 : (P - 1)^3 * (P * X - 6)^4 ≤ R^3 := by
      have h1 := mul_le_mul_of_nonneg_left key (pow_nonneg (show (0:ℤ) ≤ P - 1 by linarith) 3)
      have h2 : (P - 1)^3 * ((P * X - 6)^2 - (S - 4) * (X * (P - 1) - 12))^3 = R^3 := by
        rw [← mul_pow, hid, hR]
      linarith
    have hpx : 845 ≤ P * X := by nlinarith [mul_nonneg (show (0:ℤ) ≤ P - 5 by linarith) hX0]
    have hc3 : (4 * P)^3 ≤ (5 * (P - 1))^3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
    have hu4 : (99 * (P * X))^4 ≤ (100 * (P * X - 6))^4 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 4
    have hC : R^3 ≤ (6 * P^2 * X)^3 := pow_le_pow_left₀ hR0 hR6 3
    obtain ⟨V, hV⟩ : ∃ V : ℤ, V = (P - 1)^3 * (P * X - 6)^4 := ⟨_, rfl⟩
    rw [← hV] at hkey3
    have hA : 6147814464 * (P^7 * X^4) ≤ 12500000000 * V := by
      have h := mul_le_mul hc3 hu4 (by positivity) (pow_nonneg (by linarith) 3)
      have e1 : (4 * P)^3 * (99 * (P * X))^4 = 6147814464 * (P^7 * X^4) := by ring
      have e2 : (5 * (P - 1))^3 * (100 * (P * X - 6))^4 = 12500000000 * V := by rw [hV]; ring
      rw [e1, e2] at h
      exact h
    have hC' : R^3 ≤ 216 * (P^6 * X^3) := by
      have e3 : (6 * P^2 * X)^3 = 216 * (P^6 * X^3) := by ring
      rw [e3] at hC
      exact hC
    have hPX : 0 < P^6 * X^3 := by
      have hP0 : (0:ℤ) < P := by linarith
      have hXp : (0:ℤ) < X := by linarith
      positivity
    have hlast : 845 * (P^6 * X^3) ≤ P^7 * X^4 := by
      have h := mul_le_mul_of_nonneg_left hpx hPX.le
      have e4 : P^6 * X^3 * (P * X) = P^7 * X^4 := by ring
      rw [e4] at h
      linarith
    linarith

end A056777PrimePowerDeficitH1

theorem OMA.solution : OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H2_R1.H1 := by
  intro u p e _huo _hu1 hp hp8 he8 hpe hφ hσ hcard
  have hc3 : 2 < (u.primeFactors.filter fun q => Odd (u.factorization q)).card := by omega
  obtain ⟨q₁, hq₁, q₂, hq₂, q₃, hq₃, h12, h13, h23⟩ := Finset.two_lt_card.mp hc3
  rw [Finset.mem_filter, Nat.mem_primeFactors] at hq₁ hq₂ hq₃
  exact A056777PrimePowerDeficitH1.no_half_shift_prime_power hp hp8 he8 hpe hφ hσ (by omega)
    hq₁.1.1 hq₂.1.1 hq₃.1.1 h12 h13 h23 hq₁.1.2.1 hq₂.1.2.1 hq₃.1.2.1
