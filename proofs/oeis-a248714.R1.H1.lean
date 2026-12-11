import OMAReductions.R_oeis_a248714_R1

/-!
For each primorial, any prime in the required interval suffices. Its existence bounds
the least prime offset, whose prime factors all exceed the last primorial factor.
The interval argument was also identified in an earlier A248714 desk note by mikkolaaks0.
The multiplicative certificate verifier is adapted from the Apache-2.0 Left to Solve
proof of `OeisA38771.conjecture2.R1.H1.R1.H1` by LostBee (PR 44922).
-/




/-!
The Pocklington and Brillhart–Lehmer–Selfridge verification lemmas are adapted from
Left to Solve, proof OeisA38771.conjecture2.R1.H1.R1.H1 (Apache 2.0).
-/

namespace PocklingtonBlocks

open Finset

-- Modular exponentiation the kernel can evaluate

/-- `b ^ e % m` by binary exponentiation with fuel `k` (correct when `e < 2 ^ k`). -/
noncomputable def pm (k : ℕ) : ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ) (fun _ _ m => 1 % m)
    (fun _ ih b e m =>
      bif Nat.beq e 0 then 1 % m
      else bif Nat.beq (e % 2) 1 then b * ih (b * b % m) (e / 2) m % m
      else ih (b * b % m) (e / 2) m) k

theorem pm_eq (k : ℕ) : ∀ b e m : ℕ, e < 2 ^ k → pm k b e m = b ^ e % m := by
  induction k with
  | zero =>
    intro b e m he
    have : e = 0 := by simpa using he
    subst this
    rfl
  | succ k ih =>
    intro b e m he
    show (bif Nat.beq e 0 then 1 % m
      else bif Nat.beq (e % 2) 1 then b * pm k (b * b % m) (e / 2) m % m
      else pm k (b * b % m) (e / 2) m) = b ^ e % m
    have he2 : e / 2 < 2 ^ k := by rw [pow_succ] at he; omega
    have key : (b * b % m) ^ (e / 2) % m = b ^ (2 * (e / 2)) % m := by
      rw [← Nat.pow_mod, ← sq, ← pow_mul]
    rw [ih _ _ _ he2, key]
    cases h0 : Nat.beq e 0
    · cases h1 : Nat.beq (e % 2) 1
      · have hev : e % 2 = 0 := by
          have : e % 2 ≠ 1 := fun h => by rw [h] at h1; exact absurd h1 (by decide)
          omega
        simp only [cond_false]
        rw [show 2 * (e / 2) = e by omega]
      · have hod : e % 2 = 1 := by simpa using h1
        simp only [cond_false, cond_true]
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← pow_succ', show 2 * (e / 2) + 1 = e by omega]
    · have : e = 0 := by simpa using h0
      subst this
      simp

-- Pocklington's and the Brillhart–Lehmer–Selfridge criteria

/-- The factored part `∏ q ^ e`. -/
def fprod (fs : List (ℕ × ℕ)) : ℕ := (fs.map fun p => p.1 ^ p.2).prod

/-- All first components are prime. -/
def AllPrime : List (ℕ × ℕ) → Prop
  | [] => True
  | p :: l => p.1.Prime ∧ AllPrime l

theorem mem_of_dvd_fprod (fs : List (ℕ × ℕ)) (hfs : AllPrime fs) (q : ℕ) (hq : q.Prime)
    (hd : q ∣ fprod fs) : ∃ p ∈ fs, q = p.1 := by
  induction fs with
  | nil =>
    simp only [fprod, List.map_nil, List.prod_nil, Nat.dvd_one] at hd
    exact absurd hd hq.one_lt.ne'
  | cons p l ih =>
    obtain ⟨hp, hl⟩ := hfs
    simp only [fprod, List.map_cons, List.prod_cons] at hd
    rcases (Nat.Prime.dvd_mul hq).mp hd with h | h
    · exact ⟨p, List.mem_cons_self .., (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h)⟩
    · obtain ⟨r, hr, e⟩ := ih hl h
      exact ⟨r, List.mem_cons_of_mem _ hr, e⟩

theorem cast_mod_zmod (x N p : ℕ) (hp : p ∣ N) : ((x % N : ℕ) : ZMod p) = (x : ZMod p) := by
  conv_rhs => rw [← Nat.mod_add_div x N]
  push_cast
  rw [(ZMod.natCast_eq_zero_iff N p).mpr hp, zero_mul, add_zero]

/-- Under Pocklington's hypotheses every prime factor `p` of `N` satisfies `p ≡ 1 (mod F)`. -/
theorem pock_dvd (N R a : ℕ) (fs : List (ℕ × ℕ)) (hfs : AllPrime fs) (h1 : 1 < N)
    (hFR : N - 1 = fprod fs * R) (ha : a ^ (N - 1) % N = 1)
    (hg : ∀ p ∈ fs, Nat.gcd (a ^ ((N - 1) / p.1) % N + N - 1) N = 1)
    (p : ℕ) (hp : p.Prime) (hpN : p ∣ N) : fprod fs ∣ p - 1 := by
  set F := fprod fs with hFdef
  have := Fact.mk hp
  have hF : 0 < F := by
    rcases Nat.eq_zero_or_pos F with h | h
    · rw [h, zero_mul] at hFR; omega
    · exact h
  set x : ZMod p := (a : ZMod p)
  set y : ZMod p := x ^ R
  have hx : x ^ (N - 1) = 1 := by
    have := cast_mod_zmod (a ^ (N - 1)) N p hpN
    rw [ha] at this
    simpa [x] using this.symm
  have hy : y ^ F = 1 := by
    rw [← pow_mul, mul_comm, ← hFR, hx]
  have hord : orderOf y = F := by
    apply orderOf_eq_of_pow_and_pow_div_prime hF hy
    intro q hq hqF heq
    obtain ⟨r, hr, rfl⟩ := mem_of_dvd_fprod fs hfs q hq hqF
    have hdiv : (N - 1) / r.1 = R * (F / r.1) := by
      rw [hFR, mul_comm, Nat.mul_div_assoc _ hqF]
    have hx1 : x ^ ((N - 1) / r.1) = 1 := by
      rw [hdiv, pow_mul]
      exact heq
    have hcast : ((a ^ ((N - 1) / r.1) % N + N - 1 : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, cast_mod_zmod _ N p hpN,
        (ZMod.natCast_eq_zero_iff N p).mpr hpN]
      push_cast
      rw [show (a : ZMod p) = x from rfl, hx1]
      ring
    have hdvd : p ∣ a ^ ((N - 1) / r.1) % N + N - 1 :=
      (ZMod.natCast_eq_zero_iff _ p).mp hcast
    have := Nat.dvd_gcd hdvd hpN
    rw [hg r hr] at this
    exact hp.one_lt.ne' (Nat.dvd_one.mp this)
  have hy0 : y ≠ 0 := by
    intro h0
    rw [h0, zero_pow hF.ne'] at hy
    exact zero_ne_one hy
  have hfer : y ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hy0
  exact hord ▸ orderOf_dvd_of_pow_eq_one hfer

theorem le_of_pock_dvd {F p : ℕ} (hp : p.Prime) (h : F ∣ p - 1) : F + 1 ≤ p := by
  have h2 := hp.two_le
  have := Nat.le_of_dvd (by omega) h
  omega

/-- Pocklington: if `N - 1 = F * R` with `N < (F + 1) ^ 2`, `a ^ (N - 1) ≡ 1`, and
`gcd (a ^ ((N - 1) / q) - 1, N) = 1` for every prime `q ∣ F`, then `N` is prime. -/
theorem pocklington (N R a : ℕ) (fs : List (ℕ × ℕ)) (hfs : AllPrime fs) (h1 : 1 < N)
    (hFR : N - 1 = fprod fs * R) (hsq : N < (fprod fs + 1) ^ 2)
    (ha : a ^ (N - 1) % N = 1)
    (hg : ∀ p ∈ fs, Nat.gcd (a ^ ((N - 1) / p.1) % N + N - 1) N = 1) : N.Prime := by
  by_contra hN
  have hp : N.minFac.Prime := Nat.minFac_prime (by omega)
  have hsq2 : N.minFac ^ 2 ≤ N := Nat.minFac_sq_le_self (by omega) hN
  have hFle := le_of_pock_dvd hp
    (pock_dvd N R a fs hfs h1 hFR ha hg _ hp (Nat.minFac_dvd N))
  have : (fprod fs + 1) ^ 2 ≤ N.minFac ^ 2 := Nat.pow_le_pow_left hFle 2
  omega

/-- Brillhart–Lehmer–Selfridge: the same hypotheses with only `N < F ^ 3`, plus: writing
`R = c₂ F + c₁` with `0 < c₁ < F`, `c₁ ^ 2 - 4 c₂` is not a perfect square. -/
theorem bls (N R a s : ℕ) (fs : List (ℕ × ℕ)) (hfs : AllPrime fs) (h1 : 1 < N)
    (hFR : N - 1 = fprod fs * R) (hcube : N < fprod fs ^ 3)
    (ha : a ^ (N - 1) % N = 1)
    (hg : ∀ p ∈ fs, Nat.gcd (a ^ ((N - 1) / p.1) % N + N - 1) N = 1)
    (hc1 : 0 < R % fprod fs)
    (hd : (R % fprod fs) ^ 2 < 4 * (R / fprod fs) ∨
      (s ^ 2 < (R % fprod fs) ^ 2 - 4 * (R / fprod fs) ∧
        (R % fprod fs) ^ 2 - 4 * (R / fprod fs) < (s + 1) ^ 2)) : N.Prime := by
  have hD := pock_dvd N R a fs hfs h1 hFR ha hg
  set F := fprod fs with hFdef
  have hF : 0 < F := by
    rcases Nat.eq_zero_or_pos F with h | h
    · rw [h, zero_mul] at hFR; omega
    · exact h
  by_contra hN
  have hp : N.minFac.Prime := Nat.minFac_prime (by omega)
  have hpd : N.minFac ∣ N := Nat.minFac_dvd N
  generalize N.minFac = p at hp hpd
  obtain ⟨y, hy⟩ := hpd
  have hy1 : y ≠ 1 := fun h => hN (by rw [hy, h, mul_one]; exact hp)
  have hy0 : y ≠ 0 := by rintro rfl; rw [mul_zero] at hy; omega
  have hq : y.minFac.Prime := Nat.minFac_prime hy1
  have hqd : y.minFac ∣ y := Nat.minFac_dvd y
  generalize y.minFac = q at hq hqd
  obtain ⟨z, hz⟩ := hqd
  have hqN : q ∣ N := ⟨p * z, by rw [hy, hz]; ring⟩
  have hp1 := hD p hp ⟨y, hy⟩
  have hq1 := hD q hq hqN
  have hpF := le_of_pock_dvd hp hp1
  have hqF := le_of_pock_dvd hq hq1
  have hz1 : z = 1 := by
    by_contra hz1
    have hz0 : z ≠ 0 := by rintro rfl; rw [mul_zero] at hz; exact hy0 hz
    have hr : z.minFac.Prime := Nat.minFac_prime hz1
    have hrz : z.minFac ≤ z := Nat.minFac_le (by omega)
    have hrd : z.minFac ∣ z := Nat.minFac_dvd z
    generalize z.minFac = r at hr hrz hrd
    obtain ⟨t, ht⟩ := hrd
    have hrN : r ∣ N := ⟨p * q * t, by rw [hy, hz, ht]; ring⟩
    have hrF := le_of_pock_dvd hr (hD r hr hrN)
    have h3 : (F + 1) ^ 3 ≤ N := by
      rw [hy, hz]
      calc (F + 1) ^ 3 = (F + 1) * ((F + 1) * (F + 1)) := by ring
        _ ≤ p * (q * z) := Nat.mul_le_mul hpF (Nat.mul_le_mul hqF (le_trans hrF hrz))
    have : F ^ 3 < (F + 1) ^ 3 := Nat.pow_lt_pow_left (by omega) (by norm_num)
    omega
  rw [hz1, mul_one] at hz
  obtain ⟨u, hu⟩ := hp1
  obtain ⟨v, hv⟩ := hq1
  have hpe : p = F * u + 1 := by have := hp.two_le; omega
  have hqe : q = F * v + 1 := by have := hq.two_le; omega
  have hNe : N = (F * u + 1) * (F * v + 1) := by rw [hy, hz, hpe, hqe]
  have hR : R = F * (u * v) + (u + v) := by
    have h2 : F * R = F * (F * (u * v) + (u + v)) := by
      rw [← hFR, hNe]
      have : (F * u + 1) * (F * v + 1) = F * (F * (u * v) + (u + v)) + 1 := by ring
      omega
    exact Nat.eq_of_mul_eq_mul_left hF h2
  have hu1 : 1 ≤ u := by
    rcases Nat.eq_zero_or_pos u with h | h
    · rw [h, mul_zero] at hpe; omega
    · exact h
  have hv1 : 1 ≤ v := by
    rcases Nat.eq_zero_or_pos v with h | h
    · rw [h, mul_zero] at hqe; omega
    · exact h
  have huv : u * v < F := by
    by_contra hc
    have : F ^ 3 ≤ N := by
      rw [hNe]
      calc F ^ 3 = F * F * F := by ring
        _ ≤ F * F * (u * v) := Nat.mul_le_mul_left _ (by omega)
        _ = (F * u) * (F * v) := by ring
        _ ≤ (F * u + 1) * (F * v + 1) := Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)
    omega
  have hsum : u + v < F := by
    obtain ⟨u', rfl⟩ : ∃ u', u = u' + 1 := ⟨u - 1, by omega⟩
    obtain ⟨v', rfl⟩ : ∃ v', v = v' + 1 := ⟨v - 1, by omega⟩
    have e : (u' + 1) * (v' + 1) + 1 = u' * v' + (u' + 1 + (v' + 1)) := by ring
    have h2 : u' + 1 + (v' + 1) ≤ (u' + 1) * (v' + 1) + 1 := by
      rw [e]; exact Nat.le_add_left _ _
    rcases Nat.lt_or_ge (u' + 1 + (v' + 1)) F with h | h
    · exact h
    · have hEq : u' + 1 + (v' + 1) = F := by omega
      have : R % F = 0 := by rw [hR, hEq]; simp
      omega
  have hc1' : R % F = u + v := by
    rw [hR, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hsum
  have hc2' : R / F = u * v := by
    rw [hR, Nat.mul_add_div hF, Nat.div_eq_of_lt hsum, add_zero]
  rw [hc1', hc2'] at hd
  -- (u + v) ^ 2 - 4 u v is the square of the gap between u and v
  obtain ⟨m, M, w, hmM, hsq⟩ : ∃ m M w : ℕ, M = m + w ∧
      (u + v) ^ 2 = 4 * (u * v) + w ^ 2 := by
    rcases Nat.le_total u v with h | h
    · obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le h
      exact ⟨u, u + w, w, rfl, by ring⟩
    · obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le h
      exact ⟨v, v + w, w, rfl, by ring⟩
  have hsub : (u + v) ^ 2 - 4 * (u * v) = w ^ 2 := by
    rw [hsq]; exact Nat.add_sub_cancel_left _ _
  rcases hd with hd | ⟨h1, h2⟩
  · rw [hsq] at hd; omega
  · rw [hsub] at h1 h2
    have := (Nat.pow_lt_pow_iff_left (by norm_num : (2 : ℕ) ≠ 0)).mp h1
    have := (Nat.pow_lt_pow_iff_left (by norm_num : (2 : ℕ) ≠ 0)).mp h2
    omega

-- The kernel-checkable forms

/-- Everything in Pocklington's criterion except the primality of the `q`s, as one Boolean,
with modular powers computed by `pm` (fuel `k`, needs `N - 1 < 2 ^ k`). -/
noncomputable def pockB (N R a k : ℕ) (fs : List (ℕ × ℕ)) : Bool :=
  Nat.blt 1 N && Nat.beq (N - 1) (fprod fs * R) && Nat.blt N ((fprod fs + 1) ^ 2) &&
    Nat.blt (N - 1) (2 ^ k) && Nat.beq (pm k a (N - 1) N) 1 &&
    fs.all (fun p => Nat.beq (Nat.gcd (pm k a ((N - 1) / p.1) N + N - 1) N) 1)

theorem pock_of (N R a k : ℕ) (fs : List (ℕ × ℕ)) (hfs : AllPrime fs)
    (h : pockB N R a k fs = true) : N.Prime := by
  simp only [pockB, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, hFR⟩, hsq⟩, hk⟩, ha⟩, hg⟩ := h
  refine pocklington N R a fs hfs h1 hFR hsq ?_ ?_
  · rw [← pm_eq k _ _ _ hk]; exact ha
  · intro p hp
    have := hg p hp
    rw [← pm_eq k _ _ _ (lt_of_le_of_lt (Nat.div_le_self _ _) hk)]
    exact this

/-- The Brillhart–Lehmer–Selfridge test as one Boolean (`s` is an integer square root witness). -/
noncomputable def blsB (N R a k s : ℕ) (fs : List (ℕ × ℕ)) : Bool :=
  Nat.blt 1 N && Nat.beq (N - 1) (fprod fs * R) && Nat.blt N (fprod fs ^ 3) &&
    Nat.blt (N - 1) (2 ^ k) && Nat.beq (pm k a (N - 1) N) 1 &&
    fs.all (fun p => Nat.beq (Nat.gcd (pm k a ((N - 1) / p.1) N + N - 1) N) 1) &&
    Nat.blt 0 (R % fprod fs) &&
    (Nat.blt ((R % fprod fs) ^ 2) (4 * (R / fprod fs)) ||
      (Nat.blt (s ^ 2) ((R % fprod fs) ^ 2 - 4 * (R / fprod fs)) &&
        Nat.blt ((R % fprod fs) ^ 2 - 4 * (R / fprod fs)) ((s + 1) ^ 2)))

theorem bls_of (N R a k s : ℕ) (fs : List (ℕ × ℕ)) (hfs : AllPrime fs)
    (h : blsB N R a k s fs = true) : N.Prime := by
  simp only [blsB, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.beq_eq,
    List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, hFR⟩, hcube⟩, hk⟩, ha⟩, hg⟩, hc1⟩, hd⟩ := h
  refine bls N R a s fs hfs h1 hFR hcube ?_ ?_ hc1 hd
  · rw [← pm_eq k _ _ _ hk]; exact ha
  · intro p hp
    have := hg p hp
    rw [← pm_eq k _ _ _ (lt_of_le_of_lt (Nat.div_le_self _ _) hk)]
    exact this

end PocklingtonBlocks
namespace PocklingtonBlocks

-- Certificates with the cofactor R = (N - 1) / F computed by the kernel
theorem pk (N a k : ℕ) (fs : List (ℕ × ℕ)) (hfs : AllPrime fs)
    (h : pockB N ((N - 1) / fprod fs) a k fs = true) : N.Prime := pock_of N _ a k fs hfs h

theorem bk (N a k s : ℕ) (fs : List (ℕ × ℕ)) (hfs : AllPrime fs)
    (h : blsB N ((N - 1) / fprod fs) a k s fs = true) : N.Prime := bls_of N _ a k s fs hfs h
end PocklingtonBlocks


/-!
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison

The elliptic curve addition, scalar replay and reduction proofs are adapted
from HexECPP and HexECPPTheory, commit 3a1b9813b1d1876ae0c89f5cfc20da05547bd854
of https://github.com/kim-em/hex-dev. This adaptation counts affine points
over a prime field, checks a stronger numerical bound and batches modular inverses.
-/
namespace Hex.ECPP



/-- Coordinates used when checking a primality certificate's scalar
multiplication: either the point at infinity or a finite pair of natural
numbers. Curve membership and reduced coordinates are checked separately. -/
inductive Point where
  | infinity
  | affine (x y : Nat)
deriving BEq, DecidableEq

/-- Natural subtraction interpreted modulo `n`, for canonical operands. -/

def modSub (n a b : Nat) : Nat := (a % n + n - b % n) % n

/-- The equation of the short Weierstrass curve. -/

def onCurve (n a b x y : Nat) : Bool :=
  (y * y) % n == (x * x * x + a * x + b) % n

/-- A canonical point has both coordinates below the modulus. -/

def Point.canonical (n : Nat) : Point → Bool
  | .infinity => true
  | .affine x y => x < n && y < n

/-- Infinity belongs to every short curve; finite points satisfy its equation. -/

def Point.onCurve (n a b : Nat) : Point → Bool
  | .infinity => true
  | .affine x y => Hex.ECPP.onCurve n a b x y

/-- Complete one division branch, consuming exactly one inverse witness. -/

def addWithInverse (n x₁ y₁ x₂ d v : Nat)
    (inverses : List Nat) : Option (Point × List Nat) := do
  let u :: rest := inverses | none
  if !(u < n && d * u % n == 1) then none
  else
    let slope := v * u % n
    let x₃ := modSub n (modSub n (slope * slope % n) x₁) x₂
    let y₃ := modSub n (slope * (modSub n x₁ x₃) % n) y₁
    some (.affine x₃ y₃, rest)

/-- A candidate inverse produced by the Euclidean algorithm. Every use is checked. -/
def invFuel (fuel : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → ℕ → ℕ)
    (fun _ _ _ u _ => u)
    (fun _ go n r s u v =>
      bif Nat.beq s 0 then u
      else go n s (r % s) v ((u + n - (r / s * v % n)) % n)) fuel

def invCandidate (n d : ℕ) : ℕ :=
  invFuel (2 * n.log2 + 3) n n d 0 1



def add? (n a : Nat) (P Q : Point) (inverses : List Nat) :
    Option (Point × List Nat) :=
  match P, Q with
  | .infinity, Q => some (Q, inverses)
  | P, .infinity => some (P, inverses)
  | .affine x₁ y₁, .affine x₂ y₂ =>
    if x₁ == x₂ then
      if (y₁ + y₂) % n == 0 then some (.infinity, inverses)
      else if y₁ == y₂ then
        addWithInverse n x₁ y₁ x₂ (2 * y₁ % n)
          ((3 * x₁ * x₁ + a) % n) inverses
      else none
    else
      addWithInverse n x₁ y₁ x₂ (modSub n x₂ x₁)
        (modSub n y₂ y₁) inverses

/-- Replay accepts only canonical points on the supplied curve after each
addition. This makes both arithmetic invariants local, executable checks. -/

def checkedAdd? (n a b : Nat) (P Q : Point) (inverses : List Nat) :
    Option (Point × List Nat) := do
  let (R, rest) ← add? n a P Q inverses
  if R.canonical n && R.onCurve n a b then some (R, rest) else none

/-- Accepted checked additions satisfy the raw branch and both local arithmetic invariants. -/
theorem checkedAdd_facts {n a b : Nat} {P Q R : Point}
    {ws rest : List Nat}
    (h : checkedAdd? n a b P Q ws = some (R, rest)) :
    add? n a P Q ws = some (R, rest) ∧
      R.canonical n = true ∧ R.onCurve n a b = true := by
  unfold checkedAdd? at h
  cases hadd : add? n a P Q ws with
  | none => simp [hadd] at h
  | some pair =>
      rcases pair with ⟨S, tail⟩
      simp [hadd] at h
      rcases h with ⟨⟨hcan, hcurve⟩, rfl, rfl⟩
      exact ⟨rfl, hcan, hcurve⟩

/-- Modular subtraction returns a canonical residue for a positive modulus. -/
theorem modSub_lt {n a b : Nat} (hn : 0 < n) : modSub n a b < n := by
  exact Nat.mod_lt _ hn

/-- A successful division branch returns canonical coordinates. -/
theorem addWithInverse_canonical {n x₁ y₁ x₂ d v : Nat}
    {ws rest : List Nat} {R : Point} (hn : 0 < n)
    (h : addWithInverse n x₁ y₁ x₂ d v ws = some (R, rest)) :
    R.canonical n = true := by
  unfold addWithInverse at h
  cases ws with
  | nil => simp at h
  | cons u tail =>
    simp only at h
    split at h
    · simp at h
    · cases h
      simp [Point.canonical, modSub_lt hn]

/-- A successful division branch used exactly the next checked witness. -/
theorem addWithInverse_spec {n x₁ y₁ x₂ d v : Nat}
    {ws rest : List Nat} {R : Point}
    (h : addWithInverse n x₁ y₁ x₂ d v ws = some (R, rest)) :
    ∃ u, ws = u :: rest ∧ u < n ∧ d * u % n = 1 ∧
      R = .affine
        (modSub n (modSub n ((v * u % n) * (v * u % n) % n) x₁) x₂)
        (modSub n ((v * u % n) *
          (modSub n x₁ (modSub n (modSub n ((v * u % n) * (v * u % n) % n) x₁) x₂)) % n) y₁) := by
  cases ws with
  | nil => simp [addWithInverse] at h
  | cons u tail =>
    by_cases hu : u < n ∧ d * u % n = 1
    · have hbool : (u < n && d * u % n == 1) = true := by
        simp [hu.1, hu.2]
      simp only [addWithInverse, hbool, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨u, rfl, hu.1, hu.2, rfl⟩
    · have hbool : (u < n && d * u % n == 1) = false := by
        apply eq_false_of_ne_true
        intro htrue
        simp only [Bool.and_eq_true, decide_eq_true_iff, beq_iff_eq] at htrue
        exact hu htrue
      simp [addWithInverse, hbool] at h




/-- Replay the remaining `bits` of `q`, from high index to low index. -/

def replayBits (n a b q : Nat) (Q : Point) :
    (bits : Nat) → Point → List Nat → Option (Point × List Nat)
  | 0, R, inverses => some (R, inverses)
  | bits + 1, R, inverses => do
      let (D, inverses) ← checkedAdd? n a b R R inverses
      let (S, inverses) ←
        if q.testBit bits then checkedAdd? n a b D Q inverses
        else some (D, inverses)
      replayBits n a b q Q bits S inverses

/-- Calculate `q • Q` by binary doubling and addition modulo `n`, verifying
the supplied inverse for every division. Return the resulting point and any
unused inverses, or `none` if a required arithmetic check fails. -/

def replay (n a b q : Nat) (Q : Point) (inverses : List Nat) :
    Option (Point × List Nat) :=
  replayBits n a b q Q ((q.log2 + 1)) .infinity inverses

/-- Verify `q • Q = O` modulo `n`, with every supplied inverse used exactly
once. The certificate for `q` and the curve's nonsingularity are checked
separately by `check`. -/

def replayDone (n a b q : Nat) (Q : Point) (inverses : List Nat) : Bool :=
  match replay n a b q Q inverses with
  | some (.infinity, []) => true
  | _ => false

/-- Every point returned by an accepted replay prefix is a canonical point
on the supplied curve. The induction follows the actual bit schedule. -/
theorem replayBits_facts {n a b q : Nat} (Q : Point) :
    ∀ bits R S ws rest,
      R.canonical n = true → R.onCurve n a b = true →
      replayBits n a b q Q bits R ws = some (S, rest) →
      S.canonical n = true ∧ S.onCurve n a b = true
  | 0, R, S, ws, rest, hcan, hcurve, h => by
      simp only [replayBits, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨hcan, hcurve⟩
  | bits + 1, R, S, ws, rest, _, _, h => by
      cases hD : checkedAdd? n a b R R ws with
      | none => simp [replayBits, hD] at h
      | some pair =>
          rcases pair with ⟨D, ws₁⟩
          have hDf := checkedAdd_facts hD
          cases hbit : q.testBit bits with
          | false =>
              have hrec : replayBits n a b q Q bits D ws₁ =
                  some (S, rest) := by
                simpa [replayBits, hD, hbit] using h
              exact replayBits_facts Q bits D S ws₁ rest hDf.2.1 hDf.2.2 hrec
          | true =>
              cases hT : checkedAdd? n a b D Q ws₁ with
              | none => simp [replayBits, hD, hbit, hT] at h
              | some pair =>
                  rcases pair with ⟨T, ws₂⟩
                  have hTf := checkedAdd_facts hT
                  have hrec : replayBits n a b q Q bits T ws₂ =
                      some (S, rest) := by
                    simpa [replayBits, hD, hbit, hT] using h
                  exact replayBits_facts Q bits T S ws₂ rest
                    hTf.2.1 hTf.2.2 hrec

/-- A successful scalar replay returns canonical coordinates satisfying the curve equation. -/
theorem replay_facts {n a b q : Nat} {Q S : Point} {ws rest : List Nat}
    (h : replay n a b q Q ws = some (S, rest)) :
    S.canonical n = true ∧ S.onCurve n a b = true := by
  exact replayBits_facts Q ((q.log2 + 1)) .infinity S ws rest
    (by rfl) (by rfl) h

/-- Scalar acceptance means infinity with no unused inverse witnesses. -/
theorem replayDone_eq_true_iff {n a b q : Nat} {Q : Point}
    {inverses : List Nat} :
    replayDone n a b q Q inverses = true ↔
      replay n a b q Q inverses = some (.infinity, []) := by
  unfold replayDone
  cases h : replay n a b q Q inverses with
  | none => simp
  | some pair =>
    rcases pair with ⟨P, ws⟩
    cases P <;> cases ws <;> simp

/-- The next binary digit extends the truncated scalar by its positional value. -/
theorem bit_mod_succ (q k : Nat) :
    q % 2 ^ (k + 1) =
      q % 2 ^ k + (q.testBit k).toNat * 2 ^ k := by
  rw [Nat.mod_pow_succ, Nat.toNat_testBit, Nat.mul_comm]




open WeierstrassCurve

/-- The short Weierstrass curve supplied by an ECPP step, reduced modulo `p`. -/
def shortCurve (p a b : ℕ) : WeierstrassCurve (ZMod p) :=
  ⟨0, 0, 0, a, b⟩

/-- The checker's short curve has zero coefficients `a₁`, `a₂` and `a₃`. -/
instance shortCurveIsShortNF (p a b : ℕ) : (shortCurve p a b).IsShortNF :=
  ⟨rfl, rfl, rfl⟩

/-- The checker coprimality guard excludes characteristics two and three. -/
theorem prime_divisor_gt_three {p n : ℕ} (prime : p.Prime) (hp : p ∣ n)
    (hmod : n % 6 = 1 ∨ n % 6 = 5) : 3 < p := by
  have hp2 := prime.two_le
  by_contra h
  have hsmall : p = 2 ∨ p = 3 := by omega
  rcases hsmall with rfl | rfl
  · obtain ⟨k, rfl⟩ := hp
    rcases hmod with hmod | hmod <;> omega
  · obtain ⟨k, rfl⟩ := hp
    rcases hmod with hmod | hmod <;> omega

/-- Reduction modulo a multiple of `p` preserves the residue in `ZMod p`. -/
theorem cast_mod {p n : ℕ} (hp : p ∣ n) (t : ℕ) :
    ((t % n : ℕ) : ZMod p) = t := by
  exact (ZMod.natCast_eq_natCast_iff _ _ p).mpr
    ((Nat.mod_modEq t n).of_dvd hp)

/-- The checker's natural modular subtraction is field subtraction after
reduction at any prime divisor. -/
theorem cast_modSub {p n : ℕ} (hp : p ∣ n) (hn : 0 < n) (a b : ℕ) :
    ((modSub n a b : ℕ) : ZMod p) = (a : ZMod p) - b := by
  have hle : b % n ≤ a % n + n := by
    have hb := Nat.mod_lt b hn
    omega
  simp only [modSub, cast_mod hp, Nat.cast_sub hle, Nat.cast_add]
  rw [(ZMod.natCast_eq_zero_iff n p).mpr hp]
  ring

/-- A consumed inverse witness is an actual inverse in every prime residue field. -/
theorem inverse_witness {p n d u : ℕ} [Fact p.Prime] (hp : p ∣ n)
    (h : d * u % n = 1) : (u : ZMod p) = (d : ZMod p)⁻¹ := by
  have hdu := congrArg (fun t : ℕ => (t : ZMod p)) h
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_one] at hdu
  exact eq_inv_of_mul_eq_one_left (by simpa only [mul_comm] using hdu)

/-- The coordinates produced by a checked division branch are the field
secant or tangent formulas over every prime divisor. -/
theorem addWithInverse_reduced {p n x₁ y₁ x₂ d v : ℕ} [Fact p.Prime]
    {ws rest : List ℕ} {R : Point} (hp : p ∣ n) (hn : 0 < n)
    (h : addWithInverse n x₁ y₁ x₂ d v ws = some (R, rest)) :
    ∃ X Y : ℕ, R = .affine X Y ∧
      (X : ZMod p) = ((v : ZMod p) / d) ^ 2 - x₁ - x₂ ∧
      (Y : ZMod p) = ((v : ZMod p) / d) * ((x₁ : ZMod p) - X) - y₁ := by
  obtain ⟨u, _, _, hdu, rfl⟩ := addWithInverse_spec h
  let s := v * u % n
  let X := modSub n (modSub n (s * s % n) x₁) x₂
  let Y := modSub n (s * (modSub n x₁ X) % n) y₁
  have hs : (s : ZMod p) = (v : ZMod p) / d := by
    dsimp [s]
    rw [cast_mod hp, Nat.cast_mul, inverse_witness hp hdu, div_eq_mul_inv]
  refine ⟨X, Y, rfl, ?_, ?_⟩
  · dsimp [X]
    rw [cast_modSub hp hn, cast_modSub hp hn, cast_mod hp, Nat.cast_mul, hs]
    ring
  · dsimp [Y]
    rw [cast_modSub hp hn, cast_mod hp, Nat.cast_mul, cast_modSub hp hn, hs]

/-- A checked raw point lies on the reduced short curve. -/
theorem onCurve_reduced {p n a b x y : ℕ} (hp : p ∣ n)
    (h : onCurve n a b x y = true) :
    (shortCurve p a b).toAffine.Equation (x : ZMod p) (y : ZMod p) := by
  have heq : (y * y) % n = (x * x * x + a * x + b) % n := by
    simpa only [onCurve, beq_iff_eq] using h
  have heq' := congrArg (fun t : ℕ => (t : ZMod p)) heq
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_add] at heq'
  rw [WeierstrassCurve.Affine.equation_iff]
  dsimp [shortCurve]
  simp only [zero_mul, add_zero]
  calc
    (y : ZMod p) ^ 2 = y * y := by ring
    _ = x * x * x + (a : ZMod p) * x + b := heq'
    _ = x ^ 3 + (a : ZMod p) * x + b := by ring

/-- The checked discriminant inverse makes the reduced short curve nonsingular. -/
theorem shortCurve_elliptic {p n a b inv : ℕ} (prime : p.Prime)
    (hp3 : 3 < p) (hp : p ∣ n)
    (h : ((4 * a * a * a + 27 * b * b) * inv) % n = 1) :
    (shortCurve p a b).toAffine.IsElliptic := by
  let : Fact p.Prime := ⟨prime⟩
  have hcast := congrArg (fun t : ℕ => (t : ZMod p)) h
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hcast
  have hfactor : (4 * (a : ZMod p) ^ 3 + 27 * (b : ZMod p) ^ 2) * inv = 1 := by
    calc
      _ = (4 * (a : ZMod p) * a * a + 27 * (b : ZMod p) * b) * inv := by ring
      _ = 1 := hcast
  have hD : (4 * (a : ZMod p) ^ 3 + 27 * (b : ZMod p) ^ 2) ≠ 0 := by
    intro hz
    have hzero : (0 : ZMod p) = 1 := by simpa only [hz, zero_mul] using hfactor
    exact zero_ne_one hzero
  have h16 : (16 : ZMod p) ≠ 0 := by
    intro hz
    have hdiv : p ∣ 16 := (ZMod.natCast_eq_zero_iff 16 p).mp hz
    have hpow : p ∣ 2 ^ 4 := by simpa using hdiv
    have h2 : p ∣ 2 := prime.dvd_of_dvd_pow hpow
    have : p ≤ 2 := Nat.le_of_dvd (by omega) h2
    omega
  apply (WeierstrassCurve.isElliptic_iff (shortCurve p a b)).2
  rw [WeierstrassCurve.Δ_of_isShortNF]
  dsimp [shortCurve]
  have hne : (-16 * (4 * (a : ZMod p) ^ 3 + 27 * (b : ZMod p) ^ 2)) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr h16) hD
  exact isUnit_iff_ne_zero.mpr hne

/-- A raw point represents an actual nonsingular affine point after reducing
its coordinates into a prime field. -/
def Point.Rep (p a b : ℕ) (raw : Point)
    (P : (shortCurve p a b).toAffine.Point) : Prop :=
  match raw with
  | .infinity => P = 0
  | .affine x y =>
      ∃ h : (shortCurve p a b).toAffine.Nonsingular (x : ZMod p) (y : ZMod p),
        P = .some _ _ h

/-- The checked starting point represents a nonidentity group element over
every prime divisor of the candidate. -/
theorem startingPoint_rep {p n a b x y inv : ℕ} (prime : p.Prime)
    (hp3 : 3 < p) (hp : p ∣ n)
    (hdisc : ((4 * a * a * a + 27 * b * b) * inv) % n = 1)
    (hcurve : onCurve n a b x y = true) :
    ∃ P : (shortCurve p a b).toAffine.Point,
      (Point.affine x y).Rep p a b P ∧ P ≠ 0 := by
  let : Fact p.Prime := ⟨prime⟩
  let : (shortCurve p a b).toAffine.IsElliptic :=
    shortCurve_elliptic prime hp3 hp hdisc
  have heq := onCurve_reduced hp hcurve
  have hnon : (shortCurve p a b).toAffine.Nonsingular (x : ZMod p) (y : ZMod p) :=
    (WeierstrassCurve.Affine.equation_iff_nonsingular).mp heq
  refine ⟨.some _ _ hnon, ⟨hnon, rfl⟩, ?_⟩
  exact WeierstrassCurve.Affine.Point.some_ne_zero hnon

/-- The witness quotient in the distinct-abscissa branch is Mathlib's
secant slope. -/
theorem secant_slope {p n a b x₁ y₁ x₂ y₂ : ℕ} [Fact p.Prime]
    (hp : p ∣ n) (hn : 0 < n) (hne : (x₁ : ZMod p) ≠ x₂) :
    (shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂ =
      ((modSub n y₂ y₁ : ℕ) : ZMod p) /
        ((modSub n x₂ x₁ : ℕ) : ZMod p) := by
  rw [WeierstrassCurve.Affine.slope, if_neg hne,
    cast_modSub hp hn, cast_modSub hp hn]
  have hy : (y₁ : ZMod p) - y₂ = -((y₂ : ZMod p) - y₁) := by ring
  have hx : (x₁ : ZMod p) - x₂ = -((x₂ : ZMod p) - x₁) := by ring
  rw [hy, hx]
  simp only [div_neg, neg_div, neg_neg]

/-- The witness quotient in the equal-point branch is Mathlib's tangent
slope. The inverse witness excludes a vertical tangent in every field. -/
theorem tangent_slope {p n a b x y u : ℕ} [Fact p.Prime]
    (hp : p ∣ n)
    (hu : (2 * y % n) * u % n = 1) :
    (shortCurve p a b).toAffine.slope x x y y =
      (((3 * x * x + a) % n : ℕ) : ZMod p) /
        (((2 * y) % n : ℕ) : ZMod p) := by
  have hdu := congrArg (fun t : ℕ => (t : ZMod p)) hu
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_one] at hdu
  have h2y : (2 : ZMod p) * y ≠ 0 := by
    intro hz
    simp [hz] at hdu
  have hne : (y : ZMod p) ≠ (shortCurve p a b).toAffine.negY x y := by
    intro hy
    simp only [WeierstrassCurve.Affine.negY, shortCurve, zero_mul,
      sub_zero] at hy
    apply h2y
    have hsum : (y : ZMod p) + y = 0 := by
      nth_rw 1 [hy]
      exact neg_add_cancel _
    simpa only [two_mul] using hsum
  rw [WeierstrassCurve.Affine.slope, if_pos rfl, if_neg hne,
    cast_mod hp, cast_mod hp]
  simp only [WeierstrassCurve.Affine.negY, shortCurve, zero_mul,
    sub_zero, Nat.cast_add, Nat.cast_mul]
  congr 1 <;> ring

/-- If raw coordinates equal Mathlib's affine addition formulas, they
represent the actual group sum. -/
theorem formula_rep {p a b x₁ y₁ x₂ y₂ X Y : ℕ} [Fact p.Prime]
    (h₁ : (shortCurve p a b).toAffine.Nonsingular (x₁ : ZMod p) (y₁ : ZMod p))
    (h₂ : (shortCurve p a b).toAffine.Nonsingular (x₂ : ZMod p) (y₂ : ZMod p))
    (hxy : ¬((x₁ : ZMod p) = x₂ ∧
      (y₁ : ZMod p) = (shortCurve p a b).toAffine.negY x₂ y₂))
    (hx : (X : ZMod p) = (shortCurve p a b).toAffine.addX x₁ x₂
      ((shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂))
    (hy : (Y : ZMod p) = (shortCurve p a b).toAffine.addY x₁ x₂ y₁
      ((shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂)) :
    (Point.affine X Y).Rep p a b
      (.some _ _ h₁ + .some _ _ h₂) := by
  have hsum := (shortCurve p a b).toAffine.nonsingular_add h₁ h₂ hxy
  have hXY : (shortCurve p a b).toAffine.Nonsingular (X : ZMod p) (Y : ZMod p) := by
    rw [hx, hy]
    exact hsum
  refine ⟨hXY, ?_⟩
  rw [WeierstrassCurve.Affine.Point.add_some hxy]
  simp only [← hx, ← hy]

/-- A checked secant branch is the actual affine group sum in every prime
residue field. -/
theorem secant_rep {p n a b x₁ y₁ x₂ y₂ : ℕ} [Fact p.Prime]
    {ws rest : List ℕ} {R : Point} (hp : p ∣ n) (hn : 0 < n)
    (h₁ : (shortCurve p a b).toAffine.Nonsingular (x₁ : ZMod p) (y₁ : ZMod p))
    (h₂ : (shortCurve p a b).toAffine.Nonsingular (x₂ : ZMod p) (y₂ : ZMod p))
    (h : addWithInverse n x₁ y₁ x₂ (modSub n x₂ x₁)
      (modSub n y₂ y₁) ws = some (R, rest)) :
    R.Rep p a b (.some _ _ h₁ + .some _ _ h₂) := by
  obtain ⟨u, _, _, hdu, _⟩ := addWithInverse_spec h
  have hduF := congrArg (fun t : ℕ => (t : ZMod p)) hdu
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_one,
    cast_modSub hp hn] at hduF
  have hneq : (x₁ : ZMod p) ≠ x₂ := by
    intro heq
    have hz : (x₂ : ZMod p) - x₁ = 0 := sub_eq_zero.mpr heq.symm
    rw [hz] at hduF
    simp at hduF
  obtain ⟨X, Y, rfl, hx, hy⟩ := addWithInverse_reduced hp hn h
  have hslope := secant_slope (a := a) (b := b)
    (x₁ := x₁) (y₁ := y₁) (x₂ := x₂) (y₂ := y₂) hp hn hneq
  have hxF : (X : ZMod p) = (shortCurve p a b).toAffine.addX x₁ x₂
      ((shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂) := by
    rw [hslope]
    simpa only [WeierstrassCurve.Affine.addX, shortCurve,
      zero_mul, add_zero, zero_sub, sub_zero] using hx
  have hyF : (Y : ZMod p) = (shortCurve p a b).toAffine.addY x₁ x₂ y₁
      ((shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂) := by
    rw [hslope]
    simp only [WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY]
    have hxF' := hxF
    rw [hslope] at hxF'
    rw [← hxF']
    dsimp [shortCurve]
    simp only [zero_mul, sub_zero]
    ring_nf at hy ⊢
    exact hy
  exact formula_rep h₁ h₂ (fun hxy => hneq hxy.1) hxF hyF

/-- A checked tangent branch is the actual affine group sum in every prime
residue field. -/
theorem tangent_rep {p n a b x y : ℕ} [Fact p.Prime]
    {ws rest : List ℕ} {R : Point} (hp : p ∣ n) (hn : 0 < n)
    (hpoint : (shortCurve p a b).toAffine.Nonsingular (x : ZMod p) (y : ZMod p))
    (h : addWithInverse n x y x (2 * y % n)
      ((3 * x * x + a) % n) ws = some (R, rest)) :
    R.Rep p a b (.some _ _ hpoint + .some _ _ hpoint) := by
  obtain ⟨u, _, _, hdu, _⟩ := addWithInverse_spec h
  have hduF := congrArg (fun t : ℕ => (t : ZMod p)) hdu
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_one] at hduF
  have hne : (y : ZMod p) ≠ (shortCurve p a b).toAffine.negY x y := by
    intro heq
    simp only [WeierstrassCurve.Affine.negY, shortCurve, zero_mul,
      sub_zero] at heq
    have hz : (2 : ZMod p) * y = 0 := by
      have hsum : (y : ZMod p) + y = 0 := by
        nth_rw 1 [heq]
        exact neg_add_cancel _
      simpa only [two_mul] using hsum
    norm_num only [Nat.cast_ofNat] at hduF
    rw [hz] at hduF
    simp at hduF
  obtain ⟨X, Y, rfl, hx, hy⟩ := addWithInverse_reduced hp hn h
  have hslope := tangent_slope (a := a) (b := b) (x := x) (y := y) hp hdu
  have hxF : (X : ZMod p) = (shortCurve p a b).toAffine.addX x x
      ((shortCurve p a b).toAffine.slope x x y y) := by
    rw [hslope]
    simpa only [WeierstrassCurve.Affine.addX, shortCurve,
      zero_mul, add_zero, zero_sub, sub_zero] using hx
  have hyF : (Y : ZMod p) = (shortCurve p a b).toAffine.addY x x y
      ((shortCurve p a b).toAffine.slope x x y y) := by
    rw [hslope]
    simp only [WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY]
    have hxF' := hxF
    rw [hslope] at hxF'
    rw [← hxF']
    dsimp [shortCurve]
    simp only [zero_mul, sub_zero]
    ring_nf at hy ⊢
    exact hy
  exact formula_rep hpoint hpoint (fun hxy => hne hxy.2) hxF hyF

/-- Every accepted raw addition agrees with Mathlib's group law after
reduction to a prime divisor. -/
theorem add_rep {p n a b : ℕ} [Fact p.Prime] (hp : p ∣ n) (hn : 0 < n)
    {P Q R : Point} {U V : (shortCurve p a b).toAffine.Point}
    {ws rest : List ℕ} (hP : P.Rep p a b U) (hQ : Q.Rep p a b V)
    (h : add? n a P Q ws = some (R, rest)) :
    R.Rep p a b (U + V) := by
  cases P with
  | infinity =>
    simp only [Point.Rep] at hP
    simp only [add?] at h
    cases h
    simpa [hP] using hQ
  | affine x₁ y₁ =>
    cases Q with
    | infinity =>
      simp only [Point.Rep] at hQ
      simp only [add?] at h
      cases h
      simpa [hQ] using hP
    | affine x₂ y₂ =>
      obtain ⟨h₁, rfl⟩ := hP
      obtain ⟨h₂, rfl⟩ := hQ
      by_cases hx : x₁ = x₂
      · subst x₂
        by_cases hzero : (y₁ + y₂) % n = 0
        · have hfield := congrArg (fun t : ℕ => (t : ZMod p)) hzero
          simp only [cast_mod hp, Nat.cast_add, Nat.cast_zero] at hfield
          have hy : (y₁ : ZMod p) =
              (shortCurve p a b).toAffine.negY x₁ y₂ := by
            simp only [WeierstrassCurve.Affine.negY, shortCurve,
              zero_mul, sub_zero]
            exact eq_neg_of_add_eq_zero_left hfield
          have hgroup := WeierstrassCurve.Affine.Point.add_of_Y_eq
            (h₁ := h₁) (h₂ := h₂) rfl hy
          simp [add?, hzero] at h
          rcases h with ⟨rfl, rfl⟩
          simp [Point.Rep, hgroup]
        · by_cases hy : y₁ = y₂
          · subst y₂
            have h' : addWithInverse n x₁ y₁ x₁ (2 * y₁ % n)
                ((3 * x₁ * x₁ + a) % n) ws = some (R, rest) := by
              simpa [add?, hzero] using h
            exact tangent_rep hp hn h₁ h'
          · simp [add?, hzero, hy] at h
      · have h' : addWithInverse n x₁ y₁ x₂ (modSub n x₂ x₁)
            (modSub n y₂ y₁) ws = some (R, rest) := by
          simpa [add?, hx] using h
        exact secant_rep hp hn h₁ h₂ h'




open WeierstrassCurve

/-- Over a finite ring, the nonsingular affine points and infinity form a
finite type, via Mathlib's nonsingular-point equivalence. -/
noncomputable instance pointFintype {F : Type*} [CommRing F] [Fintype F]
    (W : WeierstrassCurve.Affine F) : Fintype W.Point := by
  classical
  letI : Fintype (WithZero {xy : F × F // W.Nonsingular xy.fst xy.snd}) :=
    Fintype.ofEquiv
      (Option {xy : F × F // W.Nonsingular xy.fst xy.snd}) (Equiv.refl _)
  exact Fintype.ofEquiv
    (WithZero {xy : F × F // W.Nonsingular xy.fst xy.snd})
    (W.nonsingularPointEquiv).symm




/-- A nonzero point annihilated by a prime has that order, which divides the
cardinality of its finite group. -/
theorem prime_order_dvd_card {G : Type*} [AddGroup G] [Fintype G]
    {q : ℕ} (hq : q.Prime) {Q : G} (hne : Q ≠ 0) (hzero : q • Q = 0) :
    q ∣ Fintype.card G := by
  let : Fact q.Prime := ⟨hq⟩
  have hord : addOrderOf Q = q := addOrderOf_eq_prime hzero hne
  rw [← hord]
  exact addOrderOf_dvd_card

/-- A prime annihilating a nonzero point is at most the finite group order. -/
theorem prime_order_le_card {G : Type*} [AddGroup G] [Fintype G]
    {q : ℕ} (hq : q.Prime) {Q : G} (hne : Q ≠ 0) (hzero : q • Q = 0) :
    q ≤ Fintype.card G := by
  exact Nat.le_of_dvd Fintype.card_pos (prime_order_dvd_card hq hne hzero)




/-- The structurally recursive raw replay computes the canonical binary
prefix of the scalar in the actual elliptic-curve group. -/
theorem replayBits_rep {p n a b q : ℕ} [Fact p.Prime] (hp : p ∣ n) (hn : 0 < n)
    (Q : Point) (V : (shortCurve p a b).toAffine.Point)
    (hQ : Q.Rep p a b V) :
    ∀ (k : ℕ) {R S : Point} {ws rest : List ℕ}
      (U : (shortCurve p a b).toAffine.Point),
      R.Rep p a b U → replayBits n a b q Q k R ws = some (S, rest) →
      S.Rep p a b ((2 ^ k) • U + (q % 2 ^ k) • V)
  | 0, R, S, ws, rest, U, hR, h => by
      simp only [replayBits, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simpa [Nat.mod_one] using hR
  | k + 1, R, S, ws, rest, U, hR, h => by
      cases hD : checkedAdd? n a b R R ws with
      | none => simp [replayBits, hD] at h
      | some pair =>
        rcases pair with ⟨D, ws₁⟩
        have hDrep := add_rep hp hn hR hR (checkedAdd_facts hD).1
        cases hbit : q.testBit k with
        | false =>
          have hrec : replayBits n a b q Q k D ws₁ = some (S, rest) := by
            simpa [replayBits, hD, hbit] using h
          have hrecRep := replayBits_rep hp hn Q V hQ k (U + U) hDrep hrec
          have hscalar : (2 ^ k) • (U + U) + (q % 2 ^ k) • V =
              (2 ^ (k + 1)) • U + (q % 2 ^ (k + 1)) • V := by
            rw [bit_mod_succ]
            simp [hbit, pow_succ, mul_nsmul, nsmul_add, two_nsmul]
          rw [← hscalar]
          exact hrecRep
        | true =>
          cases hT : checkedAdd? n a b D Q ws₁ with
          | none => simp [replayBits, hD, hbit, hT] at h
          | some pair =>
            rcases pair with ⟨T, ws₂⟩
            have hrec : replayBits n a b q Q k T ws₂ = some (S, rest) := by
              simpa [replayBits, hD, hbit, hT] using h
            have hTrep := add_rep hp hn hDrep hQ (checkedAdd_facts hT).1
            have hrecRep := replayBits_rep hp hn Q V hQ k
              ((U + U) + V) hTrep hrec
            have hscalar : (2 ^ k) • ((U + U) + V) + (q % 2 ^ k) • V =
                (2 ^ (k + 1)) • U + (q % 2 ^ (k + 1)) • V := by
              rw [bit_mod_succ]
              simp [hbit, pow_succ, mul_nsmul, nsmul_add, add_nsmul, two_nsmul]
              abel
            rw [← hscalar]
            exact hrecRep

/-- If the complete replay returns infinity, its field point is annihilated
by the child subject. -/
theorem replay_zero {p n a b q : ℕ} [Fact p.Prime] (hp : p ∣ n) (hn : 0 < n)
    (Q : Point) (V : (shortCurve p a b).toAffine.Point)
    (hQ : Q.Rep p a b V) {ws rest : List ℕ}
    (h : replay n a b q Q ws = some (.infinity, rest)) : q • V = 0 := by
  have hrep := replayBits_rep hp hn Q V hQ ((q.log2 + 1))
    (R := .infinity) (S := .infinity) (ws := ws) (rest := rest)
    0 (by rfl) h
  change (2 ^ (q.log2 + 1)) • (0 : (shortCurve p a b).toAffine.Point) +
    (q % 2 ^ (q.log2 + 1)) • V = 0 at hrep
  simpa [Nat.mod_eq_of_lt (Nat.lt_log2_self (n := q))] using hrep

/-- Arithmetic on numerator-denominator pairs for generating candidate inverses in bulk. -/
abbrev Fr := ℕ × ℕ

def frMul (n : ℕ) (x y : Fr) : Fr := (x.1*y.1%n, x.2*y.2%n)
def frSub (n : ℕ) (x y : Fr) : Fr := (modSub n (x.1*y.2) (y.1*x.2), x.2*y.2%n)
def frAdd (n : ℕ) (x y : Fr) : Fr := ((x.1*y.2+y.1*x.2)%n, x.2*y.2%n)
def frDiv (n : ℕ) (x y : Fr) : Fr := (x.1*y.2%n, x.2*y.1%n)
abbrev RP := Option (Fr × Fr)
abbrev Batch := ℕ × List (ℕ × ℕ × ℕ)

/-- Each prospective affine denominator contributes a numerator and denominator to the batch. -/
def frPointAdd (n a : ℕ) (P Q : RP) (st : Batch) : RP × Batch :=
  match P, Q with
  | none, _ => (Q, st)
  | _, none => (P, st)
  | some (x,y), some (z,w) =>
    let dx := frSub n z x
    let tangent := Nat.beq dx.1 0
    bif tangent && Nat.beq (frAdd n y w).1 0 then (none, st)
    else
      let d := bif tangent then frMul n (2,1) y else dx
      let v := bif tangent then frAdd n (frMul n (3,1) (frMul n x x)) (a,1) else frSub n w y
      let k := frDiv n v d
      let x' := frSub n (frSub n (frMul n k k) x) z
      let y' := frSub n (frMul n k (frSub n x x')) y
      (some (x',y'), (st.1*d.1%n,(d.2,d.1,st.1)::st.2))

def frLoop (n a q : ℕ) (Q : RP) : ℕ → RP → Batch → Batch
  | 0, _, st => st
  | k+1, P, st =>
    let (D, st) := frPointAdd n a P P st
    let (S, st) := bif q.testBit k then frPointAdd n a D Q st else (D,st)
    frLoop n a q Q k S st

def batchFinish (n : ℕ) (ws : List (ℕ × ℕ × ℕ)) (v : ℕ) (acc : List ℕ) : List ℕ :=
  match ws with
  | [] => acc
  | (u,d,k)::tail => batchFinish n tail (v*d%n) ((u*v%n*k%n)::acc)

def autoTrace (n a x y q : ℕ) : List ℕ :=
  let st := frLoop n a q (some ((x,1),(y,1))) (q.log2+1) none (1,[])
  batchFinish n st.2 (invCandidate n st.1) []
theorem card_short_le (p a b : ℕ) [Fact p.Prime] :
    Fintype.card (shortCurve p a b).toAffine.Point ≤ 2 * p + 1 := by
  classical
  let f : (shortCurve p a b).toAffine.Point → Option (ZMod p × Bool)
    | .zero => none
    | .some x y _ => some (x, decide (y.val ≤ (-y).val))
  have fi : Function.Injective f := by
    intro P Q h
    cases P with
    | zero => cases Q <;> simp_all [f]
    | some x y hy =>
      cases Q with
      | zero => simp [f] at h
      | some z w hw =>
        have hp := Option.some.inj h
        have hx : x = z := congrArg Prod.fst hp
        subst z
        have hsign : (y.val ≤ (-y).val) ↔ (w.val ≤ (-w).val) := by
          exact decide_eq_decide.mp (congrArg Prod.snd hp)
        have e1 := (WeierstrassCurve.Affine.equation_iff ..).mp hy.1
        have e2 := (WeierstrassCurve.Affine.equation_iff ..).mp hw.1
        simp [shortCurve] at e1 e2
        have hysq : y ^ 2 = w ^ 2 := e1.trans e2.symm
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hysq with hsame | hneg
        · subst w; rfl
        · subst y
          simp only [neg_neg] at hsign
          have hwv : (-w).val = w.val := by omega
          have hw' := ZMod.val_injective p hwv
          simp only [hw']
  have bound := Fintype.card_le_of_injective f fi
  simpa [Fintype.card_option, Fintype.card_prod, ZMod.card, Nat.mul_comm] using bound

def checkRough (n a b x y u q : ℕ) (ws : List ℕ) : Bool :=
  3 < n && (n % 6 == 1 || n % 6 == 5) &&
  onCurve n a b x y && (4*a*a*a+27*b*b)*u % n == 1 &&
  2*Nat.sqrt n + 1 < q && replayDone n a b q (.affine x y) ws

theorem rough_sound {n a b x y u q : ℕ} {ws : List ℕ}
    (hq : q.Prime) (h : checkRough n a b x y u q ws = true) : n.Prime := by
  simp only [checkRough, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_iff, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hn, hm⟩, hc⟩, hd⟩, hsize⟩, hr⟩ := h
  by_contra hnp
  let p := Nat.minFac n
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hdvd : p ∣ n := Nat.minFac_dvd n
  let : Fact p.Prime := ⟨hp⟩
  have hsmall : p ≤ Nat.sqrt n := Nat.le_sqrt'.mpr (Nat.minFac_sq_le_self (by omega) hnp)
  have h3 := prime_divisor_gt_three hp hdvd hm
  obtain ⟨P, hP, hP0⟩ := startingPoint_rep hp h3 hdvd hd hc
  have hzero : q • P = 0 :=
    replay_zero hdvd (by omega) _ P hP (replayDone_eq_true_iff.mp hr)
  have hl := prime_order_le_card hq hP0 hzero
  have hu := card_short_le p a b
  omega

/-- Recover the constant coefficient from the point and verify a complete step. -/
def compactCheck (n a x y q : ℕ) : Bool :=
  let b := modSub n (y*y) (x*x*x+a*x)
  let d := (4*a*a*a+27*b*b) % n
  checkRough n a b x y (invCandidate n d) q (autoTrace n a x y q)

theorem compact_sound (n a x y q : ℕ) (hq : q.Prime)
    (h : compactCheck n a x y q = true) : n.Prime :=
  rough_sound hq h

end Hex.ECPP


namespace PrimorialGap

open PocklingtonBlocks

open OMA.S_oeis_a248714

private theorem gap_of_prime {n W : ℕ} (hw : W.Prime) (hlo : P n ^ 2 + 1 < W)
    (hhi : W < P n ^ 2 + (Nat.nth Nat.Prime n) ^ 2) : (a n).Prime := by
  let S : Set ℕ := {x | x.Prime ∧ P n ^ 2 + 1 < x}
  let z := sInf S
  have hm : z ∈ S := Nat.sInf_mem ⟨W, hw, hlo⟩
  have hz : z.Prime ∧ P n ^ 2 + 1 < z := hm
  have hwz : z ≤ W := Nat.sInf_le (show W ∈ S from ⟨hw, hlo⟩)
  have hsum : a n + P n ^ 2 = z := Nat.sub_add_cancel (by omega : P n ^ 2 ≤ z)
  have hoff : 1 < a n := by omega
  by_contra hn
  let f := (a n).minFac
  have hf : f.Prime := Nat.minFac_prime (by omega)
  have hs : f ^ 2 ≤ a n := Nat.minFac_sq_le_self (by omega) hn
  have hlt : f < Nat.nth Nat.Prime n := by nlinarith
  have hj : Nat.count Nat.Prime f < n := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).lt_iff_lt.mp (by simpa [Nat.nth_count hf] using hlt)
  have hdiv : f ∣ P n := by
    have h := Finset.dvd_prod_of_mem (fun i => Nat.nth Nat.Prime i) (Finset.mem_range.mpr hj)
    simpa [P, Nat.nth_count hf] using h
  have hdivz : f ∣ z := hsum ▸ dvd_add (Nat.minFac_dvd _) (dvd_pow hdiv (by decide : 2 ≠ 0))
  have hp : 0 < P n := Finset.prod_pos fun i _ => (Nat.prime_nth_prime i).pos
  have hf_le := Nat.le_of_dvd hp hdiv
  rcases (Nat.dvd_prime hz.1).mp hdivz with he|he
  · exact hf.ne_one he
  · nlinarith


private theorem prime0 : Nat.Prime 2 := by norm_num

private theorem prime1 : Nat.Prime 3 := by norm_num

private theorem prime2 : Nat.Prime 5 := by norm_num

private theorem prime3 : Nat.Prime 7 := by norm_num

private theorem prime4 : Nat.Prime 13 := by norm_num

private theorem prime5 : Nat.Prime 17 := by norm_num

private theorem prime6 : Nat.Prime 19 := by norm_num

private theorem prime7 : Nat.Prime 31 := by norm_num

private theorem prime8 : Nat.Prime 37 := by norm_num

private theorem prime9 : Nat.Prime 41 := by norm_num

private theorem prime10 : Nat.Prime 43 := by norm_num

private theorem prime11 : Nat.Prime 47 := by norm_num

private theorem prime12 : Nat.Prime 59 := by norm_num

private theorem prime13 : Nat.Prime 61 := by norm_num

private theorem prime14 : Nat.Prime 67 := by norm_num

private theorem prime15 : Nat.Prime 71 := by norm_num

private theorem prime16 : Nat.Prime 73 := by norm_num

private theorem prime17 : Nat.Prime 79 := by norm_num

private theorem prime18 : Nat.Prime 83 := by norm_num

private theorem prime19 : Nat.Prime 89 := by norm_num

private theorem prime20 : Nat.Prime 97 := by norm_num

private theorem prime21 : Nat.Prime 101 := by norm_num

private theorem prime22 : Nat.Prime 103 := by norm_num

private theorem prime23 : Nat.Prime 107 := by norm_num

private theorem prime24 : Nat.Prime 109 := by norm_num

private theorem prime25 : Nat.Prime 113 := by norm_num

private theorem prime26 : Nat.Prime 127 := by norm_num

private theorem prime27 : Nat.Prime 131 := by norm_num

private theorem prime28 : Nat.Prime 137 := by norm_num

private theorem prime29 : Nat.Prime 139 := by norm_num

private theorem prime30 : Nat.Prime 149 := by norm_num

private theorem prime31 : Nat.Prime 151 := by norm_num

private theorem prime32 : Nat.Prime 157 := by norm_num

private theorem prime33 : Nat.Prime 163 := by norm_num

private theorem prime34 : Nat.Prime 167 := by norm_num

private theorem prime35 : Nat.Prime 173 := by norm_num

private theorem prime36 : Nat.Prime 179 := by norm_num

private theorem prime37 : Nat.Prime 181 := by norm_num

private theorem prime38 : Nat.Prime 191 := by norm_num

private theorem prime39 : Nat.Prime 193 := by norm_num

private theorem prime40 : Nat.Prime 197 := by norm_num

private theorem prime41 : Nat.Prime 199 := by norm_num

private theorem prime42 : Nat.Prime 211 := by norm_num

private theorem prime43 : Nat.Prime 223 := by norm_num

private theorem prime44 : Nat.Prime 227 := by norm_num

private theorem prime45 : Nat.Prime 241 := by norm_num

private theorem prime46 : Nat.Prime 251 := by norm_num

private theorem prime47 : Nat.Prime 269 := by norm_num

private theorem prime48 : Nat.Prime 281 := by norm_num

private theorem prime49 : Nat.Prime 293 := by norm_num

private theorem prime50 : Nat.Prime 401 := by norm_num

private theorem prime51 : Nat.Prime 433 := by norm_num

private theorem prime52 : Nat.Prime 499 := by norm_num

private theorem prime53 : Nat.Prime 521 := by norm_num

private theorem prime54 : Nat.Prime 673 := by norm_num

private theorem prime55 : Nat.Prime 719 := by norm_num

private theorem prime56 : Nat.Prime 769 := by norm_num

private theorem prime57 : Nat.Prime 809 := by norm_num

private theorem prime58 : Nat.Prime 827 := by norm_num

private theorem prime59 : Nat.Prime 877 := by norm_num

private theorem prime60 : Nat.Prime 883 := by norm_num

private theorem prime61 : Nat.Prime 907 := by norm_num

private theorem prime62 : Nat.Prime 1103 := by norm_num

private theorem prime63 : Nat.Prime 1153 := by norm_num

private theorem prime64 : Nat.Prime 1483 := by norm_num

private theorem prime65 : Nat.Prime 1523 := by norm_num

private theorem prime66 : Nat.Prime 1667 := by norm_num

private theorem prime67 : Nat.Prime 1697 := by norm_num

private theorem prime68 : Nat.Prime 1721 := by norm_num

private theorem prime69 : Nat.Prime 1753 := by norm_num

private theorem prime70 : Nat.Prime 2687 := by norm_num

private theorem prime71 : Nat.Prime 2837 := by norm_num

private theorem prime72 : Nat.Prime 3989 := by norm_num

private theorem prime73 : Nat.Prime 5527 := by norm_num

private theorem prime74 : Nat.Prime 6661 := by norm_num

private theorem prime75 : Nat.Prime 7187 := by norm_num

private theorem prime76 : Nat.Prime 7951 := by norm_num

private theorem prime77 : Nat.Prime 8233 := by norm_num

private theorem prime78 : Nat.Prime 8969 := by norm_num

private theorem prime79 : Nat.Prime 10883 := by norm_num

private theorem prime80 : Nat.Prime 12799 := by norm_num

private theorem prime81 : Nat.Prime 13109 := by norm_num

private theorem prime82 : Nat.Prime 13567 := by norm_num

private theorem prime83 : Nat.Prime 14197 := by norm_num

private theorem prime84 : Nat.Prime 16001 := by norm_num

private theorem prime85 : Nat.Prime 16831 := by norm_num

private theorem prime86 : Nat.Prime 16903 := by norm_num

set_option maxRecDepth 4096 in
private theorem prime87 : Nat.Prime 22697 :=
  pk _ 2 15 [(2837,1)] ⟨prime71, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime88 : Nat.Prime 23371 :=
  pk _ 2 15 [(41,1), (19,1)] ⟨prime9, prime6, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime89 : Nat.Prime 24677 :=
  pk _ 2 15 [(199,1)] ⟨prime41, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime90 : Nat.Prime 26947 :=
  pk _ 2 15 [(499,1)] ⟨prime52, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime91 : Nat.Prime 27449 :=
  bk _ 2 15 10 [(73,1)] ⟨prime16, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime92 : Nat.Prime 29173 :=
  pk _ 2 15 [(17,1), (13,1)] ⟨prime5, prime4, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime93 : Nat.Prime 30703 :=
  pk _ 2 15 [(43,1), (17,1)] ⟨prime10, prime5, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime94 : Nat.Prime 39901 :=
  pk _ 2 16 [(5,2), (19,1)] ⟨prime2, prime6, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime95 : Nat.Prime 44111 :=
  pk _ 2 16 [(401,1)] ⟨prime50, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime96 : Nat.Prime 51197 :=
  pk _ 2 16 [(12799,1)] ⟨prime80, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime97 : Nat.Prime 54217 :=
  pk _ 2 16 [(251,1)] ⟨prime46, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime98 : Nat.Prime 61121 :=
  pk _ 3 16 [(191,1), (2,6)] ⟨prime38, prime0, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime99 : Nat.Prime 65563 :=
  bk _ 2 17 70 [(223,1)] ⟨prime43, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime100 : Nat.Prime 67957 :=
  pk _ 2 17 [(809,1)] ⟨prime57, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime101 : Nat.Prime 72901 :=
  pk _ 2 17 [(3,6)] ⟨prime1, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime102 : Nat.Prime 77617 :=
  bk _ 2 17 11 [(7,2)] ⟨prime3, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime103 : Nat.Prime 86293 :=
  pk _ 2 17 [(47,1), (3,3)] ⟨prime11, prime1, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime104 : Nat.Prime 129499 :=
  bk _ 2 17 104 [(191,1)] ⟨prime38, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime105 : Nat.Prime 139483 :=
  bk _ 2 18 87 [(3,5)] ⟨prime1, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime106 : Nat.Prime 140227 :=
  pk _ 2 18 [(23371,1)] ⟨prime88, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime107 : Nat.Prime 148063 :=
  pk _ 2 18 [(24677,1)] ⟨prime89, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime108 : Nat.Prime 149111 :=
  pk _ 2 18 [(37,1), (31,1)] ⟨prime8, prime7, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime109 : Nat.Prime 158657 :=
  bk _ 2 18 19 [(67,1)] ⟨prime14, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime110 : Nat.Prime 175039 :=
  pk _ 2 18 [(29173,1)] ⟨prime92, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime111 : Nat.Prime 271829 :=
  pk _ 2 19 [(67957,1)] ⟨prime100, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime112 : Nat.Prime 379877 :=
  pk _ 2 19 [(13567,1)] ⟨prime82, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime113 : Nat.Prime 384257 :=
  pk _ 3 19 [(2,8), (79,1)] ⟨prime0, prime17, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime114 : Nat.Prime 431153 :=
  pk _ 2 19 [(26947,1)] ⟨prime90, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime115 : Nat.Prime 507779 :=
  pk _ 2 19 [(827,1)] ⟨prime58, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime116 : Nat.Prime 590123 :=
  pk _ 2 20 [(22697,1)] ⟨prime87, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime117 : Nat.Prime 879449 :=
  pk _ 2 20 [(521,1), (211,1)] ⟨prime53, prime42, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime118 : Nat.Prime 951943 :=
  pk _ 2 20 [(158657,1)] ⟨prime109, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime119 : Nat.Prime 1015559 :=
  pk _ 2 20 [(507779,1)] ⟨prime115, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime120 : Nat.Prime 1180247 :=
  pk _ 2 21 [(590123,1)] ⟨prime116, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime121 : Nat.Prime 1397107 :=
  pk _ 2 21 [(77617,1)] ⟨prime102, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime122 : Nat.Prime 1651211 :=
  bk _ 2 21 103 [(883,1)] ⟨prime60, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime123 : Nat.Prime 1673797 :=
  pk _ 2 21 [(139483,1)] ⟨prime105, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime124 : Nat.Prime 1758899 :=
  pk _ 2 21 [(879449,1)] ⟨prime117, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime125 : Nat.Prime 1883491 :=
  pk _ 2 21 [(8969,1)] ⟨prime78, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime126 : Nat.Prime 3517799 :=
  pk _ 2 22 [(1758899,1)] ⟨prime124, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime127 : Nat.Prime 5336117 :=
  bk _ 2 23 43 [(293,1)] ⟨prime49, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime128 : Nat.Prime 5549749 :=
  bk _ 2 23 131 [(241,1)] ⟨prime45, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime129 : Nat.Prime 5577041 :=
  bk _ 2 23 322 [(433,1)] ⟨prime51, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime130 : Nat.Prime 7666859 :=
  pk _ 2 23 [(3989,1)] ⟨prime72, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime131 : Nat.Prime 10210601 :=
  bk _ 2 24 1112 [(2687,1)] ⟨prime70, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime132 : Nat.Prime 11672069 :=
  pk _ 2 24 [(7951,1)] ⟨prime76, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime133 : Nat.Prime 12523463 :=
  bk _ 2 24 323 [(1103,1)] ⟨prime62, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime134 : Nat.Prime 12850349 :=
  pk _ 2 24 [(65563,1)] ⟨prime99, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime135 : Nat.Prime 13056817 :=
  pk _ 2 24 [(16001,1)] ⟨prime84, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime136 : Nat.Prime 15410761 :=
  pk _ 2 24 [(769,1), (167,1)] ⟨prime56, prime34, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime137 : Nat.Prime 45242381 :=
  bk _ 2 26 467 [(1667,1)] ⟨prime66, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime138 : Nat.Prime 60916421 :=
  bk _ 2 26 176 [(877,1)] ⟨prime59, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime139 : Nat.Prime 64579091 :=
  pk _ 2 26 [(379877,1)] ⟨prime112, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime140 : Nat.Prime 75454501 :=
  pk _ 2 27 [(269,1), (5,3)] ⟨prime47, prime2, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime141 : Nat.Prime 90484763 :=
  pk _ 2 27 [(45242381,1)] ⟨prime137, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime142 : Nat.Prime 122527213 :=
  pk _ 2 27 [(10210601,1)] ⟨prime131, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime143 : Nat.Prime 149575553 :=
  bk _ 2 28 861 [(1721,1)] ⟨prime68, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime144 : Nat.Prime 161270111 :=
  bk _ 2 28 356 [(1153,1)] ⟨prime63, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime145 : Nat.Prime 180969527 :=
  pk _ 2 28 [(90484763,1)] ⟨prime141, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime146 : Nat.Prime 202066027 :=
  pk _ 2 28 [(61121,1)] ⟨prime98, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime147 : Nat.Prime 214188553 :=
  pk _ 2 28 [(1753,1), (1697,1)] ⟨prime69, prime67, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime148 : Nat.Prime 259066903 :=
  bk _ 2 28 235 [(883,1)] ⟨prime60, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime149 : Nat.Prime 322540223 :=
  pk _ 2 29 [(161270111,1)] ⟨prime144, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime150 : Nat.Prime 408496019 :=
  pk _ 2 29 [(27449,1)] ⟨prime91, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime151 : Nat.Prime 673998733 :=
  pk _ 2 30 [(673,1), (281,1)] ⟨prime54, prime48, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime152 : Nat.Prime 796656977 :=
  pk _ 2 30 [(86293,1)] ⟨prime103, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime153 : Nat.Prime 901800929 :=
  pk _ 2 30 [(175039,1)] ⟨prime110, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime154 : Nat.Prime 1138650433 :=
  bk _ 2 31 1516 [(5527,1)] ⟨prime73, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime155 : Nat.Prime 1184357243 :=
  pk _ 2 31 [(140227,1)] ⟨prime106, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime156 : Nat.Prime 1659999023 :=
  pk _ 2 31 [(75454501,1)] ⟨prime140, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime157 : Nat.Prime 1765299689 :=
  pk _ 2 31 [(30703,1), (7187,1)] ⟨prime93, prime75, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime158 : Nat.Prime 2196702097 :=
  pk _ 2 32 [(1523,1), (199,1)] ⟨prime65, prime41, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime159 : Nat.Prime 3404503099 :=
  pk _ 2 32 [(1673797,1)] ⟨prime123, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime160 : Nat.Prime 4198068631 :=
  pk _ 2 32 [(951943,1)] ⟨prime118, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime161 : Nat.Prime 4343268649 :=
  pk _ 2 33 [(180969527,1)] ⟨prime145, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime162 : Nat.Prime 6722908001 :=
  bk _ 2 33 15565 [(54217,1)] ⟨prime97, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime163 : Nat.Prime 18366397393 :=
  pk _ 2 35 [(1483,1), (41,1), (31,1)] ⟨prime64, prime9, prime7, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime164 : Nat.Prime 33181670831 :=
  bk _ 2 35 73418 [(149111,1)] ⟨prime108, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime165 : Nat.Prime 34844192813 :=
  pk _ 2 36 [(60916421,1)] ⟨prime138, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime166 : Nat.Prime 50055075731 :=
  bk _ 2 36 3855 [(8233,1)] ⟨prime77, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime167 : Nat.Prime 57246573311 :=
  bk _ 2 36 6169 [(16903,1)] ⟨prime86, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime168 : Nat.Prime 61281055783 :=
  pk _ 2 36 [(3404503099,1)] ⟨prime159, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime169 : Nat.Prime 73443803863 :=
  bk _ 2 37 49141 [(129499,1)] ⟨prime104, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime170 : Nat.Prime 106592151871 :=
  pk _ 2 37 [(1184357243,1)] ⟨prime155, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime171 : Nat.Prime 174795608027 :=
  pk _ 2 38 [(6722908001,1)] ⟨prime162, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime172 : Nat.Prime 183231104711 :=
  pk _ 2 38 [(796656977,1)] ⟨prime152, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime173 : Nat.Prime 260620460123 :=
  pk _ 2 38 [(408496019,1)] ⟨prime150, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime174 : Nat.Prime 804331934639 :=
  pk _ 2 40 [(12523463,1)] ⟨prime133, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime175 : Nat.Prime 918006181087 :=
  pk _ 2 40 [(5549749,1)] ⟨prime128, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime176 : Nat.Prime 2352099652403 :=
  pk _ 2 42 [(64579091,1)] ⟨prime139, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime177 : Nat.Prime 4263686074841 :=
  pk _ 2 42 [(106592151871,1)] ⟨prime170, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime178 : Nat.Prime 4704199304807 :=
  pk _ 2 43 [(2352099652403,1)] ⟨prime176, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime179 : Nat.Prime 9531589495177 :=
  pk _ 2 44 [(259066903,1)] ⟨prime148, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime180 : Nat.Prime 12271727852581 :=
  pk _ 2 44 [(7666859,1)] ⟨prime130, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime181 : Nat.Prime 19084419996527 :=
  pk _ 2 45 [(4198068631,1)] ⟨prime160, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime182 : Nat.Prime 21418813716569 :=
  pk _ 2 45 [(148063,1), (41,2)] ⟨prime107, prime9, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime183 : Nat.Prime 27119721659281 :=
  pk _ 2 45 [(384257,1), (719,1)] ⟨prime113, prime55, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime184 : Nat.Prime 27739876814717 :=
  pk _ 2 45 [(33181670831,1)] ⟨prime164, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime185 : Nat.Prime 39080164600489 :=
  bk _ 2 46 905748 [(1015559,1)] ⟨prime119, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime186 : Nat.Prime 94083986096141 :=
  pk _ 2 47 [(4704199304807,1)] ⟨prime178, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime187 : Nat.Prime 179145840171323 :=
  pk _ 2 48 [(18366397393,1)] ⟨prime163, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime188 : Nat.Prime 183778240611359 :=
  bk _ 2 48 213935 [(1397107,1)] ⟨prime121, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime189 : Nat.Prime 438806954559587 :=
  pk _ 2 49 [(918006181087,1)] ⟨prime175, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime190 : Nat.Prime 546645848731313 :=
  pk _ 2 49 [(122527213,1)] ⟨prime142, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime191 : Nat.Prime 910603795302217 :=
  bk _ 2 50 6610438 [(12850349,1)] ⟨prime134, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime192 : Nat.Prime 1115827748195453 :=
  pk _ 2 50 [(50055075731,1)] ⟨prime166, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime193 : Nat.Prime 1511337498987439 :=
  bk _ 2 51 3294749 [(5577041,1)] ⟨prime129, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime194 : Nat.Prime 4393989056905913 :=
  bk _ 2 52 1134373 [(1883491,1)] ⟨prime125, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime195 : Nat.Prime 6743394230093197 :=
  pk _ 2 53 [(149575553,1)] ⟨prime143, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime196 : Nat.Prime 8137800780126713 :=
  pk _ 2 53 [(322540223,1)] ⟨prime149, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime197 : Nat.Prime 9388636736799883 :=
  pk _ 2 54 [(4263686074841,1)] ⟨prime177, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime198 : Nat.Prime 49770428644836929 :=
  pk _ 2 56 [(1138650433,1)] ⟨prime154, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime199 : Nat.Prime 56001782156121761 :=
  bk _ 2 56 710680 [(11672069,1)] ⟨prime132, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime200 : Nat.Prime 59763314642069471 :=
  pk _ 2 56 [(12271727852581,1)] ⟨prime180, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime201 : Nat.Prime 81752501394021191 :=
  pk _ 2 57 [(73443803863,1)] ⟨prime169, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime202 : Nat.Prime 90148396779756883 :=
  pk _ 2 57 [(202066027,1), (1180247,1)] ⟨prime146, prime120, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime203 : Nat.Prime 113434572818865241 :=
  pk _ 2 57 [(34844192813,1)] ⟨prime165, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime204 : Nat.Prime 153708640827440233 :=
  pk _ 2 58 [(2196702097,1)] ⟨prime158, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime205 : Nat.Prime 288480092667502133 :=
  pk _ 2 59 [(19084419996527,1)] ⟨prime181, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime206 : Nat.Prime 427732361520457711 :=
  pk _ 2 59 [(15410761,1), (3517799,1)] ⟨prime136, prime126, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime207 : Nat.Prime 496509277261046867 :=
  pk _ 2 59 [(804331934639,1)] ⟨prime174, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime208 : Nat.Prime 717159775704833653 :=
  pk _ 2 60 [(59763314642069471,1)] ⟨prime200, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime209 : Nat.Prime 903249449584012987 :=
  pk _ 2 60 [(27119721659281,1)] ⟨prime183, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime210 : Nat.Prime 1542634551691747447 :=
  pk _ 2 61 [(183778240611359,1)] ⟨prime188, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime211 : Nat.Prime 6170538206766989789 :=
  pk _ 2 63 [(1542634551691747447,1)] ⟨prime210, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime212 : Nat.Prime 6910036638284713889 :=
  pk _ 2 63 [(9388636736799883,1)] ⟨prime197, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime213 : Nat.Prime 34289574579000078047 :=
  pk _ 2 65 [(57246573311,1)] ⟨prime167, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime214 : Nat.Prime 41856930490307832937 :=
  pk _ 2 66 [(1115827748195453,1)] ⟨prime192, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime215 : Nat.Prime 47252945805744248399 :=
  pk _ 2 66 [(81752501394021191,1)] ⟨prime201, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime216 : Nat.Prime 78796462815949226983 :=
  pk _ 2 67 [(1765299689,1), (51197,1)] ⟨prime157, prime96, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime217 : Nat.Prime 97029605076489083827 :=
  pk _ 2 67 [(271829,1), (72901,1)] ⟨prime111, prime101, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime218 : Nat.Prime 108792096306378159509 :=
  pk _ 2 67 [(1651211,1), (431153,1)] ⟨prime122, prime114, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime219 : Nat.Prime 370232292406019387341 :=
  pk _ 2 69 [(6170538206766989789,1)] ⟨prime211, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime220 : Nat.Prime 413970843792446713987 :=
  bk _ 2 69 8254254 [(13056817,1)] ⟨prime135, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime221 : Nat.Prime 589293716613667729883 :=
  bk _ 2 69 1038447698 [(4343268649,1)] ⟨prime161, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime222 : Nat.Prime 1059441714829511474599 :=
  pk _ 2 70 [(56001782156121761,1)] ⟨prime199, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime223 : Nat.Prime 1178587433227335459767 :=
  pk _ 2 70 [(589293716613667729883,1)] ⟨prime221, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime224 : Nat.Prime 3650109615601839288449 :=
  bk _ 2 72 23262200 [(673998733,1)] ⟨prime151, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime225 : Nat.Prime 4239318506964847179959 :=
  pk _ 2 72 [(90148396779756883,1)] ⟨prime202, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime226 : Nat.Prime 4423176416981466921043 :=
  pk _ 2 72 [(214188553,1), (14197,1)] ⟨prime147, prime83, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime227 : Nat.Prime 6860204885422768586297 :=
  pk _ 2 73 [(910603795302217,1)] ⟨prime191, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime228 : Nat.Prime 18409416363130588715239 :=
  pk _ 2 74 [(183231104711,1)] ⟨prime172, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime229 : Nat.Prime 40224510201185827416989 :=
  pk _ 2 76 [(288480092667502133,1)] ⟨prime205, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime230 : Nat.Prime 44619278242645509032159 :=
  pk _ 2 76 [(21418813716569,1)] ⟨prime182, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime231 : Nat.Prime 45440948484390165244897 :=
  pk _ 2 76 [(39080164600489,1)] ⟨prime185, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime232 : Nat.Prime 58808460477324698221427 :=
  pk _ 2 76 [(1511337498987439,1)] ⟨prime193, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime233 : Nat.Prime 80847428667931152501301 :=
  pk _ 2 77 [(6910036638284713889,1)] ⟨prime212, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime234 : Nat.Prime 237914185504717629515851 :=
  pk _ 2 78 [(546645848731313,1)] ⟨prime190, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime235 : Nat.Prime 506349883291964473976003 :=
  bk _ 2 79 51085907971 [(61281055783,1)] ⟨prime168, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime236 : Nat.Prime 1351399427960405119770469 :=
  pk _ 2 81 [(6743394230093197,1)] ⟨prime195, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime237 : Nat.Prime 1352463308594879355562483 :=
  bk _ 2 81 46391936977 [(174795608027,1)] ⟨prime171, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime238 : Nat.Prime 1924145506434309044667523 :=
  bk _ 2 81 283472249 [(1659999023,1)] ⟨prime156, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime239 : Nat.Prime 3251737115690392309904779 :=
  pk _ 2 82 [(6860204885422768586297,1)] ⟨prime227, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime240 : Nat.Prime 7403497340052327006463519 :=
  pk _ 2 83 [(179145840171323,1)] ⟨prime187, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime241 : Nat.Prime 7451157619464406653399361 :=
  pk _ 2 83 [(903249449584012987,1)] ⟨prime209, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime242 : Nat.Prime 15259793158984764088998379 :=
  pk _ 2 84 [(44619278242645509032159,1)] ⟨prime230, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime243 : Nat.Prime 30209739101490762892022017 :=
  pk _ 2 85 [(27739876814717,1)] ⟨prime184, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime244 : Nat.Prime 55067354465423397733736227 :=
  pk _ 2 86 [(47252945805744248399,1)] ⟨prime215, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime245 : Nat.Prime 279331031374726851570261779 :=
  pk _ 2 88 [(113434572818865241,1)] ⟨prime203, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime246 : Nat.Prime 662681790371730981476830963 :=
  pk _ 2 90 [(4239318506964847179959,1)] ⟨prime225, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime247 : Nat.Prime 1626088265467357755641145751 :=
  pk _ 2 91 [(108792096306378159509,1)] ⟨prime218, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime248 : Nat.Prime 14989805207968286932668789499 :=
  pk _ 2 94 [(427732361520457711,1)] ⟨prime206, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime249 : Nat.Prime 18519572707711601439648878567 :=
  pk _ 2 94 [(413970843792446713987,1)] ⟨prime220, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime250 : Nat.Prime 27127338941224763905445840593 :=
  pk _ 2 95 [(78796462815949226983,1)] ⟨prime216, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime251 : Nat.Prime 92568222856376731590410384341 :=
  bk _ 2 97 3717862097 [(16831,1), (6661,1), (83,1)] ⟨prime85, prime74, prime18, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime252 : Nat.Prime 317296781044436089339823588449 :=
  pk _ 2 99 [(34289574579000078047,1)] ⟨prime213, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime253 : Nat.Prime 171158644061440576710668800201063 :=
  pk _ 2 108 [(237914185504717629515851,1)] ⟨prime234, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime254 : Nat.Prime 1235586420691902725339435881188853 :=
  pk _ 2 110 [(1626088265467357755641145751,1)] ⟨prime247, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime255 : Nat.Prime 18280071401586485447368474157717789 :=
  pk _ 2 114 [(1059441714829511474599,1)] ⟨prime222, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime256 : Nat.Prime 23411799096272001219871377276420019 :=
  pk _ 2 115 [(1924145506434309044667523,1)] ⟨prime238, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime257 : Nat.Prime 31226448291039785679091851206048473 :=
  pk _ 2 115 [(97029605076489083827,1)] ⟨prime217, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime258 : Nat.Prime 378089444731722233953867379643789019 :=
  pk _ 2 119 [(1235586420691902725339435881188853,1)] ⟨prime254, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime259 : Nat.Prime 904645017249921426896433960323169313 :=
  pk _ 2 120 [(1351399427960405119770469,1)] ⟨prime236, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime260 : Nat.Prime 1062053250251407755176413469419400773463 :=
  pk _ 2 130 [(904645017249921426896433960323169313,1)] ⟨prime259, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime261 : Nat.Prime 6435509424360754076817125978795956389079 :=
  bk _ 2 133 3978841057104543 [(4393989056905913,1)] ⟨prime194, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime262 : Nat.Prime 649139505563877152824499979384158349878251 :=
  bk _ 2 139 139952907358957 [(39901,1), (13109,1), (10883,1), (5,3)] ⟨prime94, prime81, prime79, prime2, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime263 : Nat.Prime 3697007364125150395769095287048934090465841 :=
  pk _ 2 142 [(317296781044436089339823588449,1)] ⟨prime252, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime264 : Nat.Prime 300897244839828582647574233234895693468635809 :=
  pk _ 2 148 [(506349883291964473976003,1)] ⟨prime235, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime265 : Nat.Prime 336466602806821982751204193934899502031564047 :=
  pk _ 2 148 [(3251737115690392309904779,1)] ⟨prime239, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime266 : Nat.Prime 12573441447235747404076159926195408747825111233 :=
  pk _ 2 154 [(23411799096272001219871377276420019,1)] ⟨prime256, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime267 : Nat.Prime 13756564401909684622656803563109083750619895193 :=
  pk _ 2 154 [(649139505563877152824499979384158349878251,1)] ⟨prime262, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime268 : Nat.Prime 41316100985937405453520608030790133828938538113 :=
  pk _ 2 155 [(438806954559587,1), (9531589495177,1)] ⟨prime189, prime179, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime269 : Nat.Prime 1404747433521871785419700673046864550183910295843 :=
  pk _ 2 160 [(41316100985937405453520608030790133828938538113,1)] ⟨prime268, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime270 : Nat.Prime 61753217600172574271106391194796676956532699228251 :=
  pk _ 2 166 [(18280071401586485447368474157717789,1)] ⟨prime255, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime271 : Nat.Prime 101074387336765718704518302827067998114832713606495537 :=
  pk _ 2 177 [(1404747433521871785419700673046864550183910295843,1)] ⟨prime269, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime272 : Nat.Prime 311297969922469946900647318012970048537881336808852173 :=
  bk _ 2 178 3035681583814361156556918 [(30209739101490762892022017,1)] ⟨prime243, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime273 : Nat.Prime 1442527723232036823507434397992275990137712733786411167 :=
  bk _ 2 180 911929007748521213 [(73,2), (71,2), (67,2), (61,2), (59,2)] ⟨prime16, prime15, prime14, prime13, prime12, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime274 : Nat.Prime 32977759395206671345491778115980918308820802063739810943 :=
  pk _ 2 185 [(31226448291039785679091851206048473,1)] ⟨prime257, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime275 : Nat.Prime 38041883733665099217818758987733541089150744743911178349 :=
  pk _ 2 185 [(717159775704833653,1), (496509277261046867,1)] ⟨prime208, prime207, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime276 : Nat.Prime 950907836064291881572108192997055726264346169609910012097 :=
  pk _ 2 190 [(101074387336765718704518302827067998114832713606495537,1)] ⟨prime271, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime277 : Nat.Prime 1658906881716842347033549557691117388658369643854372842051 :=
  pk _ 2 191 [(1442527723232036823507434397992275990137712733786411167,1)] ⟨prime273, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime278 : Nat.Prime 2151231111986810473316540574179583404437007818729925932511681 :=
  pk _ 2 201 [(12573441447235747404076159926195408747825111233,1)] ⟨prime266, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime279 : Nat.Prime 10353237848794813087836382789550263622616884947295140900057111 :=
  pk _ 2 203 [(336466602806821982751204193934899502031564047,1)] ⟨prime265, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime280 : Nat.Prime 103180583064156628258221294361646326898830904617055086601099743 :=
  bk _ 2 207 38174404293555259060114 [(45440948484390165244897,1)] ⟨prime231, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime281 : Nat.Prime 7429001980619277234591933194038535536715825132427966235279181497 :=
  pk _ 2 213 [(103180583064156628258221294361646326898830904617055086601099743,1)] ⟨prime280, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime282 : Nat.Prime 71323455540347467362104841037211766096207720401916225660491984213 :=
  bk _ 2 216 6986494153482647647999902 [(279331031374726851570261779,1)] ⟨prime245, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime283 : Nat.Prime 1023465745172268639447884865680714491391415495115178303363690228363 :=
  pk _ 2 220 [(3650109615601839288449,1), (1178587433227335459767,1)] ⟨prime224, prime223, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime284 : Nat.Prime 564953091335092288975232445855754399248061353303578423456757006056377 :=
  pk _ 2 229 [(1023465745172268639447884865680714491391415495115178303363690228363,1)] ⟨prime283, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime285 : Nat.Prime 674862772846899126199609234822974765722099953489991559499369534666810937 :=
  pk _ 2 239 [(370232292406019387341,1), (8137800780126713,1)] ⟨prime219, prime196, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime286 : Nat.Prime 5315643636371883346967962083056793142525009273233369386304626669981845319 :=
  pk _ 2 242 [(300897244839828582647574233234895693468635809,1)] ⟨prime264, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime287 : Nat.Prime 16980093098745643169506294162966238425483770846584642563610626075993240537 :=
  pk _ 2 244 [(2151231111986810473316540574179583404437007818729925932511681,1)] ⟨prime278, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime288 : Nat.Prime 54224880734629582022420181209262346846897619596253601109693496660484799825067 :=
  bk _ 2 255 2245690543397046026287117831 [(18519572707711601439648878567,1)] ⟨prime249, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime289 : Nat.Prime 575271759713685235675855702449064237698736846296654454172738306071083241342364239 :=
  pk _ 2 269 [(950907836064291881572108192997055726264346169609910012097,1)] ⟨prime276, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime290 : Nat.Prime 613362486213632172029509400012976015776945255471260648707737089421478117911038051 :=
  bk _ 2 269 832570719237001812091950305 [(107,2), (103,2), (101,2), (97,2), (89,2), (83,2), (79,2)] ⟨prime23, prime22, prime21, prime20, prime19, prime18, prime17, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime291 : Nat.Prime 68723962600079455693383950764319374930330797259972086323106021232003282052094730787 :=
  pk _ 2 276 [(38041883733665099217818758987733541089150744743911178349,1)] ⟨prime275, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime292 : Nat.Prime 1632624234629793712275038554171199709669395369998226002195526207139956243627316583027 :=
  pk _ 2 280 [(1352463308594879355562483,1), (58808460477324698221427,1)] ⟨prime237, prime232, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime293 : Nat.Prime 6586286376961982263252871937339336457412838153250396845823680866207832030128726591639 :=
  pk _ 2 282 [(613362486213632172029509400012976015776945255471260648707737089421478117911038051,1)] ⟨prime290, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime294 : Nat.Prime 584479475997466148994463802393289496061643542459364908785998382156104335218579336723667 :=
  pk _ 2 289 [(1632624234629793712275038554171199709669395369998226002195526207139956243627316583027,1)] ⟨prime292, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime295 : Nat.Prime 78251668444685311269707371487528656450521930098767964925231152371415252349959400507673073 :=
  pk _ 2 296 [(32977759395206671345491778115980918308820802063739810943,1)] ⟨prime274, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime296 : Nat.Prime 999195554370186739602893426524253414216714525431168144130276584630601357256631585082475260249 :=
  bk _ 2 309 3062435642691976328169877934880443454752 [(6435509424360754076817125978795956389079,1)] ⟨prime261, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime297 : Nat.Prime 1177211475269301820529953840497420256968691642124127903336539885573920328063711529276496966411 :=
  bk _ 2 310 42070677768716426291804040729619 [(127,2), (113,2), (109,2), (107,2), (103,2), (101,2), (97,2), (89,2)] ⟨prime26, prime25, prime24, prime23, prime22, prime21, prime20, prime19, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime298 : Nat.Prime 843503371622830037697028508504104918981813260486086826635509582951875639175933548592631236702073 :=
  pk _ 2 319 [(584479475997466148994463802393289496061643542459364908785998382156104335218579336723667,1)] ⟨prime294, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime299 : Nat.Prime 16116025096436741923055068076409683317901388580679310996677231033506969291192210835795243470166591 :=
  pk _ 2 323 [(1177211475269301820529953840497420256968691642124127903336539885573920328063711529276496966411,1)] ⟨prime297, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime300 : Nat.Prime 276567106679950928141548023259266575418505729433037656013977961766013100006149530153082173191293917721 :=
  pk _ 2 337 [(16980093098745643169506294162966238425483770846584642563610626075993240537,1)] ⟨prime287, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime301 : Nat.Prime 23293650955584978955477088586660935823663444604723583680970839187685074354824786632330102134035432045427 :=
  pk _ 2 344 [(843503371622830037697028508504104918981813260486086826635509582951875639175933548592631236702073,1)] ⟨prime298, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime302 : Nat.Prime 5190888025275998970288714848553174354029934035728683765726352364386299874015420531443199308627395526296501 :=
  pk _ 2 352 [(674862772846899126199609234822974765722099953489991559499369534666810937,1)] ⟨prime285, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime303 : Nat.Prime 100293147536357576104948259588895881694212355504313899037598854032307699865851940088014053841989908963566948857 :=
  pk _ 2 366 [(68723962600079455693383950764319374930330797259972086323106021232003282052094730787,1)] ⟨prime291, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime304 : Nat.Prime 2226608168454674547105956311133077469493208504551272872533732158371263244721778921894000009346017968900149814772457 :=
  pk _ 2 380 [(7429001980619277234591933194038535536715825132427966235279181497,1)] ⟨prime281, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime305 : Nat.Prime 5318342012249636952499781044431730503028980422404522602832770473813447856997829582872940939985182873338813736279851 :=
  bk _ 2 382 873666534918016378585892744689886414296815 [(151,2), (149,2), (139,2), (137,2), (131,2), (127,2), (113,2), (109,2), (107,2), (103,2)] ⟨prime31, prime30, prime29, prime28, prime27, prime26, prime25, prime24, prime23, prime22, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime306 : Nat.Prime 50768892848935034348562909850145299381914647112273572766641626943023173242901281198105094213098555708892315926527457647 :=
  pk _ 2 395 [(5318342012249636952499781044431730503028980422404522602832770473813447856997829582872940939985182873338813736279851,1)] ⟨prime305, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime307 : Nat.Prime 282994672056399742572982172070608657726099985678523585509938820108226638910961935832675818014171483416663657908859128951 :=
  bk _ 2 397 1232046244608810174123211205189139730418620 [(157,2), (151,2), (149,2), (139,2), (137,2), (131,2), (127,2), (113,2), (109,2), (107,2)] ⟨prime32, prime31, prime30, prime29, prime28, prime27, prime26, prime25, prime24, prime23, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime308 : Nat.Prime 1251402439833399661657727164896231484464814136670431295124949462518578197264273680252092467258666299668486695272975068221323 :=
  pk _ 2 409 [(282994672056399742572982172070608657726099985678523585509938820108226638910961935832675818014171483416663657908859128951,1)] ⟨prime307, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime309 : Nat.Prime 33248511423933595610584153044127974310745646797196689080174782269656104123114487410617844762595504915892023006707674587454819459 :=
  pk _ 2 424 [(23293650955584978955477088586660935823663444604723583680970839187685074354824786632330102134035432045427,1)] ⟨prime301, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime310 : Nat.Prime 1525473110575295294154937080794116731292898019866708010252811703537262256651560388365313671703332191728951321624838369563376959950368902571604504003583 :=
  bk _ 2 499 71690208083066429317696259061519364964341408636361013 [(193,2), (191,2), (181,2), (179,2), (167,2), (163,2), (157,2), (151,2), (149,2), (139,2), (137,2), (131,2)] ⟨prime39, prime38, prime37, prime36, prime34, prime33, prime32, prime31, prime30, prime29, prime28, prime27, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime311 : Nat.Prime 39586027219428912883320617246607329177050703615541072866060463706791955560107992078079889780701470375366286796164555690169632110712073021733136878892978851 :=
  pk _ 2 514 [(1525473110575295294154937080794116731292898019866708010252811703537262256651560388365313671703332191728951321624838369563376959950368902571604504003583,1)] ⟨prime310, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime312 : Nat.Prime 179042397096344290425660290745327426689693073616849656914220455421793400518035022676255127061115737001003866269239003223635933854108618216360061334441496174759980335066884351 :=
  bk _ 2 576 132934310642984676218539917191331564742416801007734129180158 [(227,2), (223,2), (211,2), (199,2), (197,2), (193,2), (191,2), (181,2), (179,2), (173,2), (167,2), (163,2), (157,2)] ⟨prime44, prime43, prime42, prime41, prime40, prime39, prime38, prime37, prime36, prime35, prime34, prime33, prime32, trivial⟩ (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem prime313 : Nat.Prime 6940757565836882762641146831033363023052641691830793799936670174881242964482145689067706255651212660580915879793319198967470611788374693775414137690959040710745397669202838750867 :=
  pk _ 2 591 [(179042397096344290425660290745327426689693073616849656914220455421793400518035022676255127061115737001003866269239003223635933854108618216360061334441496174759980335066884351,1)] ⟨prime312, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell39_0 : Nat.Prime 207935691060261382399512327209461013929 :=
  Hex.ECPP.compact_sound _ 0x0 0x207d8de044c25bc54c8bf7aa48a3720e 0x207d8de044c25bc54c8bf7aa48a3720e 7451157619464406653399361 prime241 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell39_1 : Nat.Prime 389255613664809307853090388207924102856741 :=
  Hex.ECPP.compact_sound _ 0x0 0x103dbc21752b908794f2cdb36ee602adc7d 0x103dbc21752b908794f2cdb36ee602adc7d 207935691060261382399512327209461013929 ell39_0 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell39_2 : Nat.Prime 62444385544108709165792358036641336980262215529 :=
  Hex.ECPP.compact_sound _ 0x1f184453b67b90d55e46af616301c1a7af1c9e8 0x7db79d70ffa969f83c65f9aa5f341e544da9ea0 0x7db79d70ffa969f83c65f9aa5f341e544da9ea0 389255613664809307853090388207924102856741 ell39_1 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell39_3 : Nat.Prime 4246218216999392223273878524296329905197355206257 :=
  Hex.ECPP.compact_sound _ 0x1b0b37e9aae28c3237fc9074c4d08d99de9cb481 0x2e70881b7d32523449052041fae284d5e3923bd51 0x2e70881b7d32523449052041fae284d5e3923bd51 62444385544108709165792358036641336980262215529 ell39_2 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell39_4 : Nat.Prime 51069891624420309504330001201085568939099583363153651323724613 :=
  Hex.ECPP.compact_sound _ (51069891624420309504330001201085568939099583363153651323724613-0xa7f95effa80b5e162dca20794224858609169b1715791878da9) 0x8176912f71fdc2b62f6e127f17684b4cd41c1a41199b4d6bec5 0x8176912f71fdc2b62f6e127f17684b4cd41c1a41199b4d6bec5 4246218216999392223273878524296329905197355206257 ell39_3 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell39_5 : Nat.Prime 743481202096172800838700642445538286107469751525656465791287572195181 :=
  Hex.ECPP.compact_sound _ (743481202096172800838700642445538286107469751525656465791287572195181-0xc733c761a002fead53bc228b4c938157aed246ed93ac5d093092fbe1f) 0x79520216720c4f2a6e19c9adff0560b93ac8da28309ecc8eeb204d29 0x79520216720c4f2a6e19c9adff0560b93ac8da28309ecc8eeb204d29 51069891624420309504330001201085568939099583363153651323724613 ell39_4 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell39_6 : Nat.Prime 46839315732058886452838140474068912113237679122824108192956191795927209 :=
  Hex.ECPP.compact_sound _ 0x0 0x4706fc4c6700439abb6c15eb35c2e50ab3e49004061f7df84a077e2cd54 0x4706fc4c6700439abb6c15eb35c2e50ab3e49004061f7df84a077e2cd54 743481202096172800838700642445538286107469751525656465791287572195181 ell39_5 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell39_7 : Nat.Prime 782169733409651344875944107776476763405337583303823877338680592524164626961 :=
  Hex.ECPP.compact_sound _ 0x0 0xef14aac0b93a02d62a0a2c996747282818bc287bb9da6e05ca781e951b6290 0xef14aac0b93a02d62a0a2c996747282818bc287bb9da6e05ca781e951b6290 46839315732058886452838140474068912113237679122824108192956191795927209 ell39_6 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell39_8 : Nat.Prime 417678637640753818163754153552638591657251262632859417190658079874641753417867 :=
  Hex.ECPP.compact_sound _ 0x1f9d35888d9154a6f1cdbd6bdd3019dae2395d520d361a8306278b780e284b24 0xf436e6eaf85cb726112ae854d6386a3d3f227b62c5ba7e5af274612d7b2b2232 0xf436e6eaf85cb726112ae854d6386a3d3f227b62c5ba7e5af274612d7b2b2232 782169733409651344875944107776476763405337583303823877338680592524164626961 ell39_7 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell39_9 : Nat.Prime 904691929129872770142691496595015189529560055970709609648433629487434103967370323 :=
  Hex.ECPP.compact_sound _ 0x3475d4c54b81a29d7d1eeaf2e5eb0ee71ad08fe8338b615d95d084be7008f84f13a 0x32cd0b2ba185d4aefdacc210997999fb8f6b58bbaa879a7f34431f1323b7b466fdf 0x32cd0b2ba185d4aefdacc210997999fb8f6b58bbaa879a7f34431f1323b7b466fdf 417678637640753818163754153552638591657251262632859417190658079874641753417867 ell39_8 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell39_10 : Nat.Prime 18093838582597455402853829931900303790591438629395352937815663147075909124585396343 :=
  Hex.ECPP.compact_sound _ 0xfb2fced0cae21d3021f9b4f6f499c7ccf01f25c3dcafc565a66569a9d2d779d94117 0x261d12a0c7b6e2e589a35cdfcd429d924b5e7694322d6963d308223b645c3c89fb3f2 0x261d12a0c7b6e2e589a35cdfcd429d924b5e7694322d6963d308223b645c3c89fb3f2 904691929129872770142691496595015189529560055970709609648433629487434103967370323 ell39_9 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell39_11 : Nat.Prime 511259502989873699863037818555774983906951645432001076439123063259560552193963201111349 :=
  Hex.ECPP.compact_sound _ (511259502989873699863037818555774983906951645432001076439123063259560552193963201111349-0x40055fec28632dc0a46029674d23b24fecd563470ce828d8c423e1561b745d93c5feb799) 0xbdee334e34206b65ca6255defd9d54e93ec1207340c2b64ca44d643af1f6f84c5f25570e 0xbdee334e34206b65ca6255defd9d54e93ec1207340c2b64ca44d643af1f6f84c5f25570e 18093838582597455402853829931900303790591438629395352937815663147075909124585396343 ell39_10 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell39_12 : Nat.Prime 73621368430541812780277445872031597682601037480765808590811734341387413777347278510606977 :=
  Hex.ECPP.compact_sound _ 0xa668eed6e74bff061e1438f6db04d4cbcafb7d7ff0c2e26c46ba9d7a3df02ff2d40817305 0x50d141770ff29f9c854e284588d02fed043b7513412d84c5e837cbbb9b9f87849dca4fb8a6 0x50d141770ff29f9c854e284588d02fed043b7513412d84c5e837cbbb9b9f87849dca4fb8a6 511259502989873699863037818555774983906951645432001076439123063259560552193963201111349 ell39_11 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell39_13 : Nat.Prime 25761988259903034979312768178543519784223276620250207830522485871791958333694402180515511516191861751 :=
  Hex.ECPP.compact_sound _ 0x37b9924b1fb83a0409fe4e407dd3f44ce5ee1095da3ed397558b631baa77b429eff7e345f3b691d6559 0x297008f8a8cdb0d3b78f2ec0dc42d97785922df0b5e89d6de5a9c8f7dd35eec11089c815c02f464e9a85 0x297008f8a8cdb0d3b78f2ec0dc42d97785922df0b5e89d6de5a9c8f7dd35eec11089c815c02f464e9a85 73621368430541812780277445872031597682601037480765808590811734341387413777347278510606977 ell39_12 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell39_14 : Nat.Prime 3117200579448267232496844949603765893891016471050277544155778986367221514333097776753639513817829393633 :=
  Hex.ECPP.compact_sound _ 0xc4376a85a86f40490ec552256f74e9b4231e3b73c505fde5f8aaa81681030048c941c9112e1502c9aab4 0x618b271e0e5be636e218589a937462fec649d20bd37926c9ed397c174009516eac7284d4275c8c9108136 0x618b271e0e5be636e218589a937462fec649d20bd37926c9ed397c174009516eac7284d4275c8c9108136 25761988259903034979312768178543519784223276620250207830522485871791958333694402180515511516191861751 ell39_13 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell39_15 : Nat.Prime 458228485178895283177036207591753586401979421244390796043539399753470145420299268459486818026453694604581 :=
  Hex.ECPP.compact_sound _ 0x0 0x11dbc7efd790282a49b211e1fac628b8784082c18667b10f71395ccbf162e1f360935a7785f48024f03b8c1 0x11dbc7efd790282a49b211e1fac628b8784082c18667b10f71395ccbf162e1f360935a7785f48024f03b8c1 3117200579448267232496844949603765893891016471050277544155778986367221514333097776753639513817829393633 ell39_14 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell39_16 : Nat.Prime 4124056366610057548593325868325782277617814791199517190613856692330202919103092817468636615909052750598101 :=
  Hex.ECPP.compact_sound _ 0x3a03f6eceea9deab539464664743dbbf144a426cd516312bec482ca3ce4261538778b4fc015ea0b0c83cf30 0x473a45b773dea99f157e0e66afb06bf720e9859591a943fc5d2837b5e369eb1701c8f9bfea49ebbe28c54e05 0x473a45b773dea99f157e0e66afb06bf720e9859591a943fc5d2837b5e369eb1701c8f9bfea49ebbe28c54e05 458228485178895283177036207591753586401979421244390796043539399753470145420299268459486818026453694604581 ell39_15 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell39_17 : Nat.Prime 19159411140784779486608891402782722225795687121376033068438898573820108869106466316498696998134060389031051484137050959 :=
  Hex.ECPP.compact_sound _ 0x0 0x196168f60c9984c71fd45bea58a366668ed94890aa76bff2421a31d7f61fc09a1d1a477d20d83f8100016f068eab1f4216e 0x196168f60c9984c71fd45bea58a366668ed94890aa76bff2421a31d7f61fc09a1d1a477d20d83f8100016f068eab1f4216e 4124056366610057548593325868325782277617814791199517190613856692330202919103092817468636615909052750598101 ell39_16 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell39_18 : Nat.Prime 927267735102084047983581444247685075552385343527018461756994502718439087889539939394721072584026036599312629634070336569527366213123 :=
  Hex.ECPP.compact_sound _ (927267735102084047983581444247685075552385343527018461756994502718439087889539939394721072584026036599312629634070336569527366213123-0xf0c719d84382b89baef2cdb56e0b586e92f440b6a79b4525b07dd6016d48007a97f00a28fdcdc67cff80c55d755927f58a2d1227c3b) 0x27015e97bb3687eeb262658c0b250a89efa4cacfc0b430088cffa2b5844ab6626781cb41a1e1505d2a27651cf41ecef296c10f747ac238 0x27015e97bb3687eeb262658c0b250a89efa4cacfc0b430088cffa2b5844ab6626781cb41a1e1505d2a27651cf41ecef296c10f747ac238 19159411140784779486608891402782722225795687121376033068438898573820108869106466316498696998134060389031051484137050959 ell39_17 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell40_0 : Nat.Prime 228115749561144810383294791362241 :=
  Hex.ECPP.compact_sound _ (228115749561144810383294791362241-0x107a8b747ea40c095b485796851) 0x34b4715b31ca0669f5029740bb6 0x34b4715b31ca0669f5029740bb6 80847428667931152501301 prime233 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell40_1 : Nat.Prime 20758533210064177588112756140719103 :=
  Hex.ECPP.compact_sound _ 0x0 0x13ba343b74de5e9d5c61fc4bb009a 0x13ba343b74de5e9d5c61fc4bb009a 228115749561144810383294791362241 ell40_0 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell40_2 : Nat.Prime 144001944878215199907853030478579472241 :=
  Hex.ECPP.compact_sound _ 0x0 0x5b3a94b8135a448dec31a813f8aafe75 0x5b3a94b8135a448dec31a813f8aafe75 20758533210064177588112756140719103 ell40_1 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell40_3 : Nat.Prime 21168285897097634386597759471716584137549 :=
  Hex.ECPP.compact_sound _ 0x0 0x1db076ab7628687c807b57f1e04753852 0x1db076ab7628687c807b57f1e04753852 144001944878215199907853030478579472241 ell40_2 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell40_4 : Nat.Prime 1206592296134565160034748028516896029592067 :=
  Hex.ECPP.compact_sound _ 0x0 0xac047b6ef61b1106c23873b6710db16c23e 0xac047b6ef61b1106c23873b6710db16c23e 21168285897097634386597759471716584137549 ell40_3 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell40_5 : Nat.Prime 58811929193454956699315129008456304393078993590478881 :=
  Hex.ECPP.compact_sound _ 0x0 0x215d2b1cab01950ef7c9ba014917772b9e85eff75fe0 0x215d2b1cab01950ef7c9ba014917772b9e85eff75fe0 1206592296134565160034748028516896029592067 ell40_4 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell40_6 : Nat.Prime 96915656166667032844680252236940025172249522411299503722620369905469 :=
  Hex.ECPP.compact_sound _ 0x0 0x518d7775bd4dc6cbd1a33a5cdc27a622fdfc2874122b3d95b191b1aa 0x518d7775bd4dc6cbd1a33a5cdc27a622fdfc2874122b3d95b191b1aa 58811929193454956699315129008456304393078993590478881 ell40_5 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell40_7 : Nat.Prime 1866918266905042053807914443323413895021903222255961749602553045902717844733 :=
  Hex.ECPP.compact_sound _ 0xc707ff53bf24c85862ad4c512a76767e621532821b04b084de0608883166be 0x921fad54be554b3f49a7a04f71a75675fcea8699d2a6143b6db641c343a31a 0x921fad54be554b3f49a7a04f71a75675fcea8699d2a6143b6db641c343a31a 96915656166667032844680252236940025172249522411299503722620369905469 ell40_6 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell40_8 : Nat.Prime 7162093807841513826473931233598068345559268410111883363026078845656655432073671206289422999 :=
  Hex.ECPP.compact_sound _ 0x0 0x3810a7ad0f8513c89af7933f2c3ba6f630fc06ee8c2b082a0ff6fcfea76d72d073c05425ea54 0x3810a7ad0f8513c89af7933f2c3ba6f630fc06ee8c2b082a0ff6fcfea76d72d073c05425ea54 1866918266905042053807914443323413895021903222255961749602553045902717844733 ell40_7 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell40_9 : Nat.Prime 49783714058306362607820296004740173069982474718929338627063380055062749753428761493989227247869 :=
  Hex.ECPP.compact_sound _ (49783714058306362607820296004740173069982474718929338627063380055062749753428761493989227247869-0x11d65cdedf4dd3e0e67ecb9d9d5bcca1a1ec7453cbc57cb529907cf5de85efdace17dca2ec5e679) 0x14621683dd461a9f0e2a34705280dab9095275c556d3d92e272fcef66fabfe333a103eeda830715 0x14621683dd461a9f0e2a34705280dab9095275c556d3d92e272fcef66fabfe333a103eeda830715 7162093807841513826473931233598068345559268410111883363026078845656655432073671206289422999 ell40_8 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell40_10 : Nat.Prime 652465356448163188338092799438124708255190313666248666616922908435388338564300204148099663440775181 :=
  Hex.ECPP.compact_sound _ 0x7bcee82feb597ef0a1526169f3417f02b33879e3a2663255b3cdee04eaf34032de9588ac603b211e7c 0x6b8cb04098d161e8cde15c31a0a6f63a8cc212db9b801d7c9a16077295d9ce1a2bdd29a8e5696240cc 0x6b8cb04098d161e8cde15c31a0a6f63a8cc212db9b801d7c9a16077295d9ce1a2bdd29a8e5696240cc 49783714058306362607820296004740173069982474718929338627063380055062749753428761493989227247869 ell40_9 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell40_11 : Nat.Prime 130493071289632637667618559887624941651038062733250452833896592890672142298955832248584809773889399421 :=
  Hex.ECPP.compact_sound _ (130493071289632637667618559887624941651038062733250452833896592890672142298955832248584809773889399421-0x2331b1b7442e08c38c3b0115d90f7637d3cffd2799f8336bcfdec6f42fe5e91744ca11afd47379ffd07c) 0x12841b38a68df0b49115d3a541d5747580ba1688c4f1e5cea20f0f0f1177dbb1afd178acae032c3ee3d4 0x12841b38a68df0b49115d3a541d5747580ba1688c4f1e5cea20f0f0f1177dbb1afd178acae032c3ee3d4 652465356448163188338092799438124708255190313666248666616922908435388338564300204148099663440775181 ell40_10 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell40_12 : Nat.Prime 4166252287064101222814057761532201512092692228884487291720406339103029442465776608205867494773053613181861 :=
  Hex.ECPP.compact_sound _ 0x38521f0362f58d223d3f95b481f1c4869793089b38de60cfff73b782a3f276d2d9bddc57c8264679600c2cae 0x664c0253115d953718e92d160c14d121d62560df2661db2d484b4b40a492310ba7d465af1cface0283d0340b 0x664c0253115d953718e92d160c14d121d62560df2661db2d484b4b40a492310ba7d465af1cface0283d0340b 130493071289632637667618559887624941651038062733250452833896592890672142298955832248584809773889399421 ell40_11 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell40_13 : Nat.Prime 3945440915849703858004912700170994831951779540753609461716092004814962953408132326423444975893531056825535987 :=
  Hex.ECPP.compact_sound _ (3945440915849703858004912700170994831951779540753609461716092004814962953408132326423444975893531056825535987-0x7bfd762d5df1f3a8fb0a42002de1407cb3d1aac77ecec3647e80900c5acc37945128f86baf0eb9427e1594515b) 0x5a4cc7fcc3b040d9be562afda905bd429753da712ed7ce3dac9eeda20e5c94c6262e6f6e415b76f20a676a6c4 0x5a4cc7fcc3b040d9be562afda905bd429753da712ed7ce3dac9eeda20e5c94c6262e6f6e415b76f20a676a6c4 4166252287064101222814057761532201512092692228884487291720406339103029442465776608205867494773053613181861 ell40_12 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell40_14 : Nat.Prime 5576380602572181463129495682948002119316952509377081965093238404286580646894970226974064351382429123923329754869859411 :=
  Hex.ECPP.compact_sound _ (5576380602572181463129495682948002119316952509377081965093238404286580646894970226974064351382429123923329754869859411-0x4528c281955f50952a470b107869d5d7e7799535a631915d9d170ec10f5bbd1e48bdd3bdec4f229982e1d5a5852c708a39) 0x2d9776582c60d37f25c4a276f496a109e0297392873fbcf43406943a5df40777566b9aec3860273a77700c12f1568c9d04 0x2d9776582c60d37f25c4a276f496a109e0297392873fbcf43406943a5df40777566b9aec3860273a77700c12f1568c9d04 3945440915849703858004912700170994831951779540753609461716092004814962953408132326423444975893531056825535987 ell40_13 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell40_15 : Nat.Prime 22305522410288725852517982731792008477267810037508327860373210438617012320752831118385231338907630877461838931155724657 :=
  Hex.ECPP.compact_sound _ (22305522410288725852517982731792008477267810037508327860373210438617012320752831118385231338907630877461838931155724657-0xb7833965393ac4b8b20074f1c4dade404745c31004261375633eb60ffbfd76882a96ed2a4c8e4be4e63de6f6040d8f6c84) 0xa12d92815eaafb9f1a6d1324393ffaa53b65442534f3732c3a4e91ebf0811b4b1835aeeb2d0805d8a9a8ceb3da13a281c1 0xa12d92815eaafb9f1a6d1324393ffaa53b65442534f3732c3a4e91ebf0811b4b1835aeeb2d0805d8a9a8ceb3da13a281c1 5576380602572181463129495682948002119316952509377081965093238404286580646894970226974064351382429123923329754869859411 ell40_14 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell40_16 : Nat.Prime 32765284585443061950532005956185320692098395450318932162839537747178755890524174056290408557467522247136351487748186918377245494480893 :=
  Hex.ECPP.compact_sound _ 0x21c3dc30490b9aa225c06e4ba98549dc1d1a4f3e76e6e5cc4a3a9f73a7341b4b8ac5e529e7c60163a20cf5c07396d1840baa75d56bd4550 0x7e0974bd189e68db89a831c9ce54ea2de4b783e6f383afae7ab2bdc7a34f529723bf97a5ef4abebf4425eb667a1e01b8fc24a6119cdbd82 0x7e0974bd189e68db89a831c9ce54ea2de4b783e6f383afae7ab2bdc7a34f529723bf97a5ef4abebf4425eb667a1e01b8fc24a6119cdbd82 22305522410288725852517982731792008477267810037508327860373210438617012320752831118385231338907630877461838931155724657 ell40_15 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell40_17 : Nat.Prime 27752196043870273472100609044888966626207340946420135541925088471860163461446040846144606981367315249380827692318091103189384543385884431 :=
  Hex.ECPP.compact_sound _ 0x0 0x1f75ba1d1b8588b392b8b72b849bf292081ef1889e3c9e7541c863c44ae2e4121b36f816341ae0d799b4250d829d99bb9672d58ed44465b24c 0x1f75ba1d1b8588b392b8b72b849bf292081ef1889e3c9e7541c863c44ae2e4121b36f816341ae0d799b4250d829d99bb9672d58ed44465b24c 32765284585443061950532005956185320692098395450318932162839537747178755890524174056290408557467522247136351487748186918377245494480893 ell40_16 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell41_0 : Nat.Prime 68094907628887519816911422153132119 :=
  Hex.ECPP.compact_sound _ 0x0 0x83d61fd0d55ed5d30565ecd17f2a8 0x83d61fd0d55ed5d30565ecd17f2a8 14989805207968286932668789499 prime248 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell41_1 : Nat.Prime 393507156955628528399040477084278572470399143024251 :=
  Hex.ECPP.compact_sound _ 0x33945d0c807e5ab84673220f5688e431bc6a338b84 0xdb54dcddbf8a2194d19f27631dbc0601046030d218 0xdb54dcddbf8a2194d19f27631dbc0601046030d218 68094907628887519816911422153132119 ell41_0 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell41_2 : Nat.Prime 2256919188457988901529715282590299271256583748204830795765208948321 :=
  Hex.ECPP.compact_sound _ 0x0 0xd238fd0d3092a17aeaa6629af20e77ace80e7b99b0dfe8d9f23f83f 0xd238fd0d3092a17aeaa6629af20e77ace80e7b99b0dfe8d9f23f83f 393507156955628528399040477084278572470399143024251 ell41_1 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell41_3 : Nat.Prime 2936366967062454918324137598129391459434476664244907644737038815028142697 :=
  Hex.ECPP.compact_sound _ 0xa28b604601ffcb46a77fa1fb1db89e56e91e49a16da5b860ea3364e77a9f 0x1494f88b5bcd4377ce1876cd0a10bde7c09d547050d3aba72eaa0cbc27c54 0x1494f88b5bcd4377ce1876cd0a10bde7c09d547050d3aba72eaa0cbc27c54 2256919188457988901529715282590299271256583748204830795765208948321 ell41_2 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell41_4 : Nat.Prime 11745467868249819673296550392517565836989555947545919564512698047593855193 :=
  Hex.ECPP.compact_sound _ (11745467868249819673296550392517565836989555947545919564512698047593855193-0x266ead07aa0d3000bef6d2a36d9e2469246a204a2a47532e107fb342c502f) 0x3bb743c0316335e07c9fb83ed46cb7019fade92100341df5f0fea15e484a3 0x3bb743c0316335e07c9fb83ed46cb7019fade92100341df5f0fea15e484a3 2936366967062454918324137598129391459434476664244907644737038815028142697 ell41_3 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell41_5 : Nat.Prime 12443664919918540014464285562409061964795311580757377961906340474508251959417675301 :=
  Hex.ECPP.compact_sound _ (12443664919918540014464285562409061964795311580757377961906340474508251959417675301-0xa8abeac75273d0a85c0cc4e5aa5c87a788e3f4b3838e3e8e6cecd859ac235780ce9b) 0x140d821347170209a3ffe8a2dd5f5c5d874b8172ad86255d7b5f822d49b8057046e3e 0x140d821347170209a3ffe8a2dd5f5c5d874b8172ad86255d7b5f822d49b8057046e3e 11745467868249819673296550392517565836989555947545919564512698047593855193 ell41_4 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell41_6 : Nat.Prime 297279154936853920945551782085952490338959960175671928535019674916407025750554857025237 :=
  Hex.ECPP.compact_sound _ (297279154936853920945551782085952490338959960175671928535019674916407025750554857025237-0x2ee760b69e3df10e8af0bc1a924d999ebb3583e8b757f1b28e28140d55fec94e26837148) 0x3a4a6dc324b20ceed004525bd428203e24267509d33573dcefb58f9762240addf7f64d17 0x3a4a6dc324b20ceed004525bd428203e24267509d33573dcefb58f9762240addf7f64d17 12443664919918540014464285562409061964795311580757377961906340474508251959417675301 ell41_5 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell41_7 : Nat.Prime 594558309873707841891103564171904980677919933203615110245856396986582711426010533271317 :=
  Hex.ECPP.compact_sound _ 0x3a221376e9294daca2fb63e7382cd59f37cbfcea7518ff9d17b402a8084ecf3392de9eb0 0x6c878df199951881bcb3029a1c3057587c1a4a74516c9efc6b0c11af73ee59c5dd3df941 0x6c878df199951881bcb3029a1c3057587c1a4a74516c9efc6b0c11af73ee59c5dd3df941 297279154936853920945551782085952490338959960175671928535019674916407025750554857025237 ell41_6 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell41_8 : Nat.Prime 29727915493685392094555178208595249033895996812897566782080305136896103474272789956693737 :=
  Hex.ECPP.compact_sound _ 0x180f4363f385425207deac29dad3be05267207a4d5323b3620b32716a663d8630c3a8a62f4 0x31f064103935bc6ea67a075b1a19c4001feb1cfc3a23494a4967962c551dc863ac478ebba6 0x31f064103935bc6ea67a075b1a19c4001feb1cfc3a23494a4967962c551dc863ac478ebba6 594558309873707841891103564171904980677919933203615110245856396986582711426010533271317 ell41_7 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell41_9 : Nat.Prime 26547028535861055140437774140275557387269125163203222812741654465095024637435632879008559869 :=
  Hex.ECPP.compact_sound _ (26547028535861055140437774140275557387269125163203222812741654465095024637435632879008559869-0x5246f1adde25a8472cc56590246686d495923ab3deef35676bd894e650687c5e926b10e34826) 0x4b8f468cc6d9230d366dc8a81d10645184f3c7ce7b958acdc82cb1ab6c9122cb7a842c704583 0x4b8f468cc6d9230d366dc8a81d10645184f3c7ce7b958acdc82cb1ab6c9122cb7a842c704583 29727915493685392094555178208595249033895996812897566782080305136896103474272789956693737 ell41_8 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell41_10 : Nat.Prime 5866893306425293186036748085000898182586476661142111096166020754238809699213033385007353836391 :=
  Hex.ECPP.compact_sound _ 0x5050f3dfc869b896fb26188f30d1e56299038deeb25e8f27266c702f1383a50bf2dc7db15a4f59 0xad48dcc4dcac7dd3ec5103bcc5f39d1ea6dfc2b49c3650afa0773c5452a01928e202787664a39b 0xad48dcc4dcac7dd3ec5103bcc5f39d1ea6dfc2b49c3650afa0773c5452a01928e202787664a39b 26547028535861055140437774140275557387269125163203222812741654465095024637435632879008559869 ell41_9 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell41_11 : Nat.Prime 34309984691942753758264085124414093171875686931723126968104237486829180060837121300461956709464949670647 :=
  Hex.ECPP.compact_sound _ 0x0 0xd28a83a31bb7e4851b7a7c9ecfccb0ee37bb927571a560ab610200fcade2704db42e4cbc2f5310c8a4d834 0xd28a83a31bb7e4851b7a7c9ecfccb0ee37bb927571a560ab610200fcade2704db42e4cbc2f5310c8a4d834 5866893306425293186036748085000898182586476661142111096166020754238809699213033385007353836391 ell41_10 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell41_12 : Nat.Prime 1200849464217996381539242979354493261015649042610309450258640389802968677860595094372531648645684863782487 :=
  Hex.ECPP.compact_sound _ (1200849464217996381539242979354493261015649042610309450258640389802968677860595094372531648645684863782487-0x776ca9092f9f95af0f12234be37727ee4b0b277d427edba5b812321da3e4eae47a051b8b6f9a6548e253ba3) 0x3499afea97dc0a4ce6d56157a8b74815e4dc4441c7e84ce9e023452cad9427a19f3bd3ced57ddac34d8d503 0x3499afea97dc0a4ce6d56157a8b74815e4dc4441c7e84ce9e023452cad9427a19f3bd3ced57ddac34d8d503 34309984691942753758264085124414093171875686931723126968104237486829180060837121300461956709464949670647 ell41_11 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell41_13 : Nat.Prime 78652015515568542785081944186358687181594114100301501315018193231901098363068204696520249919533898087479927093311532479531 :=
  Hex.ECPP.compact_sound _ 0xf2fa90b04403e40118c4722d65de8efc1c92664ed5d1c0d21501be5e75f7a0c9245a04f5589bd730bdd33c7115bdf3cef6ffd 0x1838229f615fbc75883224796ff3da75f77ace5980759c7a2fe862f3b2c1fe26db778ea1519691cbe632202c5d9f58fb40d07c 0x1838229f615fbc75883224796ff3da75f77ace5980759c7a2fe862f3b2c1fe26db778ea1519691cbe632202c5d9f58fb40d07c 1200849464217996381539242979354493261015649042610309450258640389802968677860595094372531648645684863782487 ell41_12 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell41_14 : Nat.Prime 1258432248249096684561311106981738994905505825604824021040291034800984842530284436531524451843814345167301469970325430282281 :=
  Hex.ECPP.compact_sound _ (1258432248249096684561311106981738994905505825604824021040291034800984842530284436531524451843814345167301469970325430282281-0x8af5def86f6d0619824308a54b904e465c7319522786e8123567557a351aac4504572ea06a7284ab9d7d9d741f3b2ef8697045) 0xca097fa175deb565fb7f129d0a37dc3a2286af96d0b929e805e02fc2fc02d696c3de2804040dde5abf0ed16ea6a5ea06e3ef96 0xca097fa175deb565fb7f129d0a37dc3a2286af96d0b929e805e02fc2fc02d696c3de2804040dde5abf0ed16ea6a5ea06e3ef96 78652015515568542785081944186358687181594114100301501315018193231901098363068204696520249919533898087479927093311532479531 ell41_13 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell41_15 : Nat.Prime 955509454468790367616825411179827314228488056365714355194213497564658923167249651281505939145635919194892242128119375161072900178121 :=
  Hex.ECPP.compact_sound _ (955509454468790367616825411179827314228488056365714355194213497564658923167249651281505939145635919194892242128119375161072900178121-0xac8f45498add06eb874e68708a111a85206d187119dee2a06e6d59016480ba2151b34fca79cf2cbbf78de65d4173ed1ca4e177e9af9c8) 0x105a8c01bcdd49683df1bd97de18137d73f797ab0ef666007643b53ef42648057240e8618222f9c06adac70524f9d37e259950c965eefb 0x105a8c01bcdd49683df1bd97de18137d73f797ab0ef666007643b53ef42648057240e8618222f9c06adac70524f9d37e259950c965eefb 1258432248249096684561311106981738994905505825604824021040291034800984842530284436531524451843814345167301469970325430282281 ell41_14 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell41_16 : Nat.Prime 889208113441647432319575614407287379670309411264247562898821759726871497468192594751319352289990147905411100089563957037291070154627112448479 :=
  Hex.ECPP.compact_sound _ 0x5200aa854c431e2507c854a3c547e61a07cf2b754e13168ded55c67fffa51f662a6024208b3a3c38e45168494916ed3efcb6cc7f73931f9149e45 0xc3fe072e1385e3a70674b708be0dc9466ed8d7fb8354bac994f815a7111a7f81458c5f58f6046ac58b0d5266583f9d2461d56830ddde4a59047b8 0xc3fe072e1385e3a70674b708be0dc9466ed8d7fb8354bac994f815a7111a7f81458c5f58f6046ac58b0d5266583f9d2461d56830ddde4a59047b8 955509454468790367616825411179827314228488056365714355194213497564658923167249651281505939145635919194892242128119375161072900178121 ell41_15 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell42_0 : Nat.Prime 8615841669908620421091997746219883 :=
  Hex.ECPP.compact_sound _ 0x0 0x18a5621d5a6d956eaa3283397a2fb 0x18a5621d5a6d956eaa3283397a2fb 7403497340052327006463519 prime240 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell42_1 : Nat.Prime 8538299094879442838415680747069719669 :=
  Hex.ECPP.compact_sound _ 0x0 0x302d7b24052b8b2abf1e2a226d0771f 0x302d7b24052b8b2abf1e2a226d0771f 8615841669908620421091997746219883 ell42_0 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell42_2 : Nat.Prime 11924453038716891416011760292408745145893928863 :=
  Hex.ECPP.compact_sound _ 0x0 0x11b62928e7764d79ca8cf506180c85a7a57ae8 0x11b62928e7764d79ca8cf506180c85a7a57ae8 8538299094879442838415680747069719669 ell42_1 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell42_3 : Nat.Prime 5318830731201437114763549615305080363607380272929947 :=
  Hex.ECPP.compact_sound _ 0x0 0x9618356d352fdb961fa6d05df021e069181102c0c95 0x9618356d352fdb961fa6d05df021e069181102c0c95 11924453038716891416011760292408745145893928863 ell42_2 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell42_4 : Nat.Prime 577390988856303207430271892083726813319420745040180488183 :=
  Hex.ECPP.compact_sound _ 0x0 0x2ce066f2149084e036a03aaefb48dce454388cb800f4d7c 0x2ce066f2149084e036a03aaefb48dce454388cb800f4d7c 5318830731201437114763549615305080363607380272929947 ell42_3 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell42_5 : Nat.Prime 365488495946039930303362107687794441709658997116769326513213 :=
  Hex.ECPP.compact_sound _ 0x0 0x32ae615b2b9466ed0f8792dff17eadd7eb70b28c68d20aa966 0x32ae615b2b9466ed0f8792dff17eadd7eb70b28c68d20aa966 577390988856303207430271892083726813319420745040180488183 ell42_4 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell42_6 : Nat.Prime 161180426712203609263782689490302808606406637648981486507125927 :=
  Hex.ECPP.compact_sound _ 0x0 0x5f16de3cad074d4d3b11ec723c94196479bf909fc99ecb2e077f 0x5f16de3cad074d4d3b11ec723c94196479bf909fc99ecb2e077f 365488495946039930303362107687794441709658997116769326513213 ell42_5 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell42_7 : Nat.Prime 98095878790801718880279895368405267928325149456172689511063671813193623 :=
  Hex.ECPP.compact_sound _ 0x0 0x75acb6ba8b425a77c31e3a37eedc97601e62163bdd41f1c558e10ab372f 0x75acb6ba8b425a77c31e3a37eedc97601e62163bdd41f1c558e10ab372f 161180426712203609263782689490302808606406637648981486507125927 ell42_6 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell42_8 : Nat.Prime 231408178067501254838580273174068027072998121771089190908142416089356076637 :=
  Hex.ECPP.compact_sound _ 0x0 0x3251e6c8b76c5ad00af13bd7927ce9fc6e138d5f8a8daf3cb571cafde21399 0x3251e6c8b76c5ad00af13bd7927ce9fc6e138d5f8a8daf3cb571cafde21399 98095878790801718880279895368405267928325149456172689511063671813193623 ell42_7 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell42_9 : Nat.Prime 1237802344483064212131565881208089876813544561242247610014167659273192273018419 :=
  Hex.ECPP.compact_sound _ 0x0 0x2bad634b8ab3c5d42010e21e28e3eac5b03055f5da81a581bf4200d527c05c33f 0x2bad634b8ab3c5d42010e21e28e3eac5b03055f5da81a581bf4200d527c05c33f 231408178067501254838580273174068027072998121771089190908142416089356076637 ell42_8 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell42_10 : Nat.Prime 1675275113686680147432588815905821457706122660281901599612020627673108169270179959899 :=
  Hex.ECPP.compact_sound _ 0x0 0x23d056448e10a4b1c21ceede3b1824d8093a5c21da96caa1223fb91630c0f4835a2648 0x23d056448e10a4b1c21ceede3b1824d8093a5c21da96caa1223fb91630c0f4835a2648 1237802344483064212131565881208089876813544561242247610014167659273192273018419 ell42_9 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell42_11 : Nat.Prime 10046470848628430863823996184190606740373624151951943383569603668380382159679818004119723114443930293 :=
  Hex.ECPP.compact_sound _ 0x0 0x47d46fb9edbc291cda3d112cbd0d95f317b5fdeca8903e431a0d64cbb5ceed7018da197ee6c095d4260 0x47d46fb9edbc291cda3d112cbd0d95f317b5fdeca8903e431a0d64cbb5ceed7018da197ee6c095d4260 1675275113686680147432588815905821457706122660281901599612020627673108169270179959899 ell42_10 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell42_12 : Nat.Prime 203647580078902676902565280267410561176541230415966833126745321219890683477187467539649989187626135451548017 :=
  Hex.ECPP.compact_sound _ 0x0 0x9135b349d29611f452fd8c83e127206989cf1ba36d5dfd8c55d3ec9477859c8114bce9febffec5f348d52ddc4 0x9135b349d29611f452fd8c83e127206989cf1ba36d5dfd8c55d3ec9477859c8114bce9febffec5f348d52ddc4 10046470848628430863823996184190606740373624151951943383569603668380382159679818004119723114443930293 ell42_11 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell42_13 : Nat.Prime 1760329682202034739145774282631496890810022395715617305487324711797840357366272677274489519267366861273073059689 :=
  Hex.ECPP.compact_sound _ 0x0 0x1986a1d9ccf98efcbf79fc49649008fd457253cc4feeb7add797537da8dce947fa523720e9be1780e688370b62272 0x1986a1d9ccf98efcbf79fc49649008fd457253cc4feeb7add797537da8dce947fa523720e9be1780e688370b62272 203647580078902676902565280267410561176541230415966833126745321219890683477187467539649989187626135451548017 ell42_12 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell42_14 : Nat.Prime 3250473440345919436324017170220089749801743381198585029047307734547851391962971220032617202689701328127611115006627136009093 :=
  Hex.ECPP.compact_sound _ 0x0 0x18bea9dd7f0a603d6f478d42ab2263fa88ef082f140f76d86ad592bed3374428792ebd2a85bd4c7173ae01962c4571c80bb6bf7 0x18bea9dd7f0a603d6f478d42ab2263fa88ef082f140f76d86ad592bed3374428792ebd2a85bd4c7173ae01962c4571c80bb6bf7 1760329682202034739145774282631496890810022395715617305487324711797840357366272677274489519267366861273073059689 ell42_13 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell42_15 : Nat.Prime 186896585250763006671495337893459405613459624272026182443523175550738232562831127909561865587895314538551695112203944326550453927042151 :=
  Hex.ECPP.compact_sound _ 0x207abe4bcb25db56b582eb3b70b0d4b42a654009234f8bf0a8022385c4303a7c01b23eedd27e130353f87be41640e1d2147dda97352473e4 0x277e36a004c8d77db847bc72bb808e9586fedb48ec3f62eeae4e5beda333df91f781f1930e8062a0874f595790fbcf9743a01fa321635bb5 0x277e36a004c8d77db847bc72bb808e9586fedb48ec3f62eeae4e5beda333df91f781f1930e8062a0874f595790fbcf9743a01fa321635bb5 3250473440345919436324017170220089749801743381198585029047307734547851391962971220032617202689701328127611115006627136009093 ell42_14 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell42_16 : Nat.Prime 29131347004461811530221616703597141845379006622428014408128299670412037128555457596647973300372367235529173050034204796498692749335738830912204501 :=
  Hex.ECPP.compact_sound _ (29131347004461811530221616703597141845379006622428014408128299670412037128555457596647973300372367235529173050034204796498692749335738830912204501-0x193584532955bb11f900ccabbf575b3abb3dd55f78c6d6229fe5c4db014b241013b6fc4d32eb7f69362218cd61c21295e375fb6af86c0a4745fb4dda8) 0x5231440425d5d002c07ef6b9c7cdb91406480fb9a6aced12335d54dc6ae95cc02b34d1bcd3b42353fc5eecaa9410a6ba5884e2c201e4fbdd54ee137e9 0x5231440425d5d002c07ef6b9c7cdb91406480fb9a6aced12335d54dc6ae95cc02b34d1bcd3b42353fc5eecaa9410a6ba5884e2c201e4fbdd54ee137e9 186896585250763006671495337893459405613459624272026182443523175550738232562831127909561865587895314538551695112203944326550453927042151 ell42_15 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell43_0 : Nat.Prime 1409834847308100257046278982866257 :=
  Hex.ECPP.compact_sound _ 0x0 0x3fd53450ddf1394b34adda99125d 0x3fd53450ddf1394b34adda99125d 4423176416981466921043 prime226 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell43_1 : Nat.Prime 4027881326876344568313754693897353091464897781 :=
  Hex.ECPP.compact_sound _ (4027881326876344568313754693897353091464897781-0x4f30f4d6274bca36601dfd68f073f4876cd505) 0x1e45fa79eb89fa561dc728a8154ae587810ea3 0x1e45fa79eb89fa561dc728a8154ae587810ea3 1409834847308100257046278982866257 ell43_0 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell43_2 : Nat.Prime 28019879920670080338927836897370291116019804109817083 :=
  Hex.ECPP.compact_sound _ 0x0 0x13653bd12d95463fdcdc835b00e2103d3b1e399bd6a0 0x13653bd12d95463fdcdc835b00e2103d3b1e399bd6a0 4027881326876344568313754693897353091464897781 ell43_1 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell43_3 : Nat.Prime 43832262149950123664595336464957422996740852836794171687856939 :=
  Hex.ECPP.compact_sound _ 0x4f5649d36b71c435064e123bc69e923eb14937f743c42f023d6 0x7fcab8319383cb6946ce0e0528252c911d53c1c96afe2e6978 0x7fcab8319383cb6946ce0e0528252c911d53c1c96afe2e6978 28019879920670080338927836897370291116019804109817083 ell43_2 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell43_4 : Nat.Prime 397782958244811187962370646235801132609900669508518240590283511279790378726787533 :=
  Hex.ECPP.compact_sound _ 0x4bd6109645ce96b0de0d954b77db3ef1e7c63c21d1783f992244b00b29f5d223a58 0x7ffea0b614480bae11399bd552559767093aee229c7149bab692c120ce2e8127698 0x7ffea0b614480bae11399bd552559767093aee229c7149bab692c120ce2e8127698 43832262149950123664595336464957422996740852836794171687856939 ell43_3 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell43_5 : Nat.Prime 10740139872609902074984007448366630580467156380431575733297237143592981463749646167 :=
  Hex.ECPP.compact_sound _ 0x95921d0637c68c9a51d84286f871136366ce5d52f25d0d4e15d0d846415bed175d0d 0x5c0cf7afdedc60f184e8a285eea20e7b2b5524bf89364c4befb75cbb8cf139400395 0x5c0cf7afdedc60f184e8a285eea20e7b2b5524bf89364c4befb75cbb8cf139400395 397782958244811187962370646235801132609900669508518240590283511279790378726787533 ell43_4 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell43_6 : Nat.Prime 1223226750511159577026153560316820656701145898607495741157315588635475882447074704326543 :=
  Hex.ECPP.compact_sound _ 0x0 0x17f2682fa1a3faceb42b042655319a664bb43fc6e1e261c632845037d1c40b7b0400e9263 0x17f2682fa1a3faceb42b042655319a664bb43fc6e1e261c632845037d1c40b7b0400e9263 10740139872609902074984007448366630580467156380431575733297237143592981463749646167 ell43_5 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell43_7 : Nat.Prime 7750364691238707080037708958167375680858460418869475862918504278369382663126942731626250279 :=
  Hex.ECPP.compact_sound _ 0x1be9c13642f76bf95ef19afca536875e2cce09536887ff75710f9256f8d76d1906d18ae09828 0x3b1bd4db2158b79a551bfe6b9865253edd438e31bd6264bcd5ad34156d2ca4a20454381ce382 0x3b1bd4db2158b79a551bfe6b9865253edd438e31bd6264bcd5ad34156d2ca4a20454381ce382 1223226750511159577026153560316820656701145898607495741157315588635475882447074704326543 ell43_6 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell43_8 : Nat.Prime 504184474259151611677693080855662290166885425627867203118538475711457581376115414030478397914409 :=
  Hex.ECPP.compact_sound _ 0x0 0x328a539c40ac3dc9ec1dec9185321d73b0e7d9e440f047097b5de798160a4d446ead9a9ca2adda6d 0x328a539c40ac3dc9ec1dec9185321d73b0e7d9e440f047097b5de798160a4d446ead9a9ca2adda6d 7750364691238707080037708958167375680858460418869475862918504278369382663126942731626250279 ell43_7 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell43_9 : Nat.Prime 7686544314085612900480737820588710294998350977204699878133092780793589324372055641804849862877459928578221 :=
  Hex.ECPP.compact_sound _ (7686544314085612900480737820588710294998350977204699878133092780793589324372055641804849862877459928578221-0x34a5dcec4d8a9f82e8e1d83ca837769b6699c21a24d56e0c86544cd49d12244710b050847d51789aef701b5d) 0x2cf1d32f254cdb029f8b129ef8714f14010d89519a224f87ca7f82fe9743148f876542f61dc38c29c89bdd09 0x2cf1d32f254cdb029f8b129ef8714f14010d89519a224f87ca7f82fe9743148f876542f61dc38c29c89bdd09 504184474259151611677693080855662290166885425627867203118538475711457581376115414030478397914409 ell43_8 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell43_10 : Nat.Prime 22075483927353048713959679150204971365173140269744051746882657076299480672067501015795254605580550692941822989097307 :=
  Hex.ECPP.compact_sound _ (22075483927353048713959679150204971365173140269744051746882657076299480672067501015795254605580550692941822989097307-0x179034a4cfb737964a5dd41a1b2de4a0059bd8a4f0df8dddf4361bd6480d8f4e21a8cacf566eca0414f392c569a7690e) 0x4a8e9b9f4a22d580d9e5f3b1b29c956d91d8fd3065b28ed8e8ab96cbebb78cd9aff877a787c1d205ab522cb90e9721cc 0x4a8e9b9f4a22d580d9e5f3b1b29c956d91d8fd3065b28ed8e8ab96cbebb78cd9aff877a787c1d205ab522cb90e9721cc 7686544314085612900480737820588710294998350977204699878133092780793589324372055641804849862877459928578221 ell43_9 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell43_11 : Nat.Prime 1280378067786476825409661390711888339180042135645155001319265656032393688102423294375187921555004169679373992067446541 :=
  Hex.ECPP.compact_sound _ 0xb54c33f01064621a9da64aefad69d86500e2228731ba8e20dc265e1049a9d0d85e076588acc9699fc8cdfcc9d5753dd73 0x32b75c0d56c8c9734a66687fe58cd6ccbcf202018cec14c8e4cfccd5dcbe96af3225a7a64fd90518fae567a859b330200 0x32b75c0d56c8c9734a66687fe58cd6ccbcf202018cec14c8e4cfccd5dcbe96af3225a7a64fd90518fae567a859b330200 22075483927353048713959679150204971365173140269744051746882657076299480672067501015795254605580550692941822989097307 ell43_10 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell43_12 : Nat.Prime 1622239011885466137794040982031962525741113385862411386671512001087710077861515232043745479516304754674139650580518645607 :=
  Hex.ECPP.compact_sound _ 0x0 0x3e6e105a16104ee8d53854230ace8efb4923a64d4a45a52aef20f738d502046848e4964bdcd36afa3510f5f4105c1090a574 0x3e6e105a16104ee8d53854230ace8efb4923a64d4a45a52aef20f738d502046848e4964bdcd36afa3510f5f4105c1090a574 1280378067786476825409661390711888339180042135645155001319265656032393688102423294375187921555004169679373992067446541 ell43_11 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell43_13 : Nat.Prime 207646593521339665637637245700091203294862513390388657493953535272739491577070830183617674654872671205156974887810533925799 :=
  Hex.ECPP.compact_sound _ 0x1817ec1446e22f6f2fc11c506f9ca372cbf7369efe85d030646ad23fc85bc38303c606b8b401ef11370da7c5fdebe64e2f7acc 0x46058db391ad48f35ded21fa2e4600de1453e012d3575edcc9504d8f340c216397ec18d3adf9cc4716cc7992419abc0b340fc6 0x46058db391ad48f35ded21fa2e4600de1453e012d3575edcc9504d8f340c216397ec18d3adf9cc4716cc7992419abc0b340fc6 1622239011885466137794040982031962525741113385862411386671512001087710077861515232043745479516304754674139650580518645607 ell43_12 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell43_14 : Nat.Prime 5349923740515947659719839987986478913036292802585012160488387978753476803074969747157804683259421399141144395589397716596977449891 :=
  Hex.ECPP.compact_sound _ (5349923740515947659719839987986478913036292802585012160488387978753476803074969747157804683259421399141144395589397716596977449891-0x28c28849b4587b5eea52ed52f40435533369aca17ff253705ac5db920a42a6ac74a2ad9a4b3dc8efde7dd33fab76bf2c451a410bccf1) 0xb368c2cd26412e706b7338ea42e60965df5587db924b5b93c9905afd0e7f119ce60c45cd14fef296c523cb4bbe26c469e8839046e20 0xb368c2cd26412e706b7338ea42e60965df5587db924b5b93c9905afd0e7f119ce60c45cd14fef296c523cb4bbe26c469e8839046e20 207646593521339665637637245700091203294862513390388657493953535272739491577070830183617674654872671205156974887810533925799 ell43_13 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell43_15 : Nat.Prime 826431561572184471584565860685008552948698580913370050600178338051782385308099088275199051557345199975578038571455098750621389369163246416071 :=
  Hex.ECPP.compact_sound _ (826431561572184471584565860685008552948698580913370050600178338051782385308099088275199051557345199975578038571455098750621389369163246416071-0x6342f7e63d9d4dc2e95e6b7c26e869ec665464b065edd0c09e50c10da4542edf61b4a30d5dd9e510c61042dd9e57f3ea0ab5564d0e33e904e4377) 0xb76e7c0dbf14d4f8e3e7d7a032e8f1b450c84518eb246cc4ebe8d8337a2f6d7273564f8d9854c04d148105ca43fb90ebfdea193121bbd8ead4ab4 0xb76e7c0dbf14d4f8e3e7d7a032e8f1b450c84518eb246cc4ebe8d8337a2f6d7273564f8d9854c04d148105ca43fb90ebfdea193121bbd8ead4ab4 5349923740515947659719839987986478913036292802585012160488387978753476803074969747157804683259421399141144395589397716596977449891 ell43_14 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell43_16 : Nat.Prime 18782310099851036485702428315788189382865072648418161139990253088902858267378017374667675760423096254320843614308558722306378222331478780898100627 :=
  Hex.ECPP.compact_sound _ 0x1e9570ab631829728feb4a6490322becaf5d10e5c45af22755174fe1c4b78056af2c5dbb14a38e2d676398e342a129a4f1e83661cb67d6adad90ee59a 0x42e8115a7249866e938f631d828424db5e66ca6dd9191beb0aaef323f2441c09aba96ef93225433b03519f7eae4f522e2f4ed243459eeff65b32c9c46 0x42e8115a7249866e938f631d828424db5e66ca6dd9191beb0aaef323f2441c09aba96ef93225433b03519f7eae4f522e2f4ed243459eeff65b32c9c46 826431561572184471584565860685008552948698580913370050600178338051782385308099088275199051557345199975578038571455098750621389369163246416071 ell43_15 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell43_17 : Nat.Prime 1062740670069771346434014798963927331661271540592796393622928500276301526486831648583314713970884329119339762038297825181068810188517088290508117772393 :=
  Hex.ECPP.compact_sound _ 0x17f5a0d31c47db066de16b9a8f836b4ba110916dceea19dcadd9351dba50e3f92a71879e956fbf85433e89e1f747b4d44857eba2e98c1f0f9f73d481f6f91 0x6762df939cd71678c24efe7e2b914bbf6aa112e4898f6275b2b10d86c531cebf1c07012deefaafcae1b84814efd0cd4b8c04dd40631fc590fa321ac19dad 0x6762df939cd71678c24efe7e2b914bbf6aa112e4898f6275b2b10d86c531cebf1c07012deefaafcae1b84814efd0cd4b8c04dd40631fc590fa321ac19dad 18782310099851036485702428315788189382865072648418161139990253088902858267378017374667675760423096254320843614308558722306378222331478780898100627 ell43_16 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell45_0 : Nat.Prime 775075220865871353593987202466742341 :=
  Hex.ECPP.compact_sound _ (775075220865871353593987202466742341-0x233dc2dc6c69c46d0088f2fa2ed5e4) 0x2584a6047cec5895d5acb2320fb6ef 0x2584a6047cec5895d5acb2320fb6ef 27127338941224763905445840593 prime250 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell45_1 : Nat.Prime 69565159031716362198021842333529472102388122171 :=
  Hex.ECPP.compact_sound _ 0x0 0x9efb62b72e82e480f727d49794d7888ad0b8c0f 0x9efb62b72e82e480f727d49794d7888ad0b8c0f 775075220865871353593987202466742341 ell45_0 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell45_2 : Nat.Prime 197919903526295253805954141331870179176019012710103231 :=
  Hex.ECPP.compact_sound _ 0x0 0x5c3886e415d31673513d798bbcb5d6c51637df8afefc 0x5c3886e415d31673513d798bbcb5d6c51637df8afefc 69565159031716362198021842333529472102388122171 ell45_1 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell45_3 : Nat.Prime 11651346800689475296302714345945561557558488090978912105597 :=
  Hex.ECPP.compact_sound _ 0x0 0x45b07538cd139075fcbd9d60bbad2e517c250d93108a75b5 0x45b07538cd139075fcbd9d60bbad2e517c250d93108a75b5 197919903526295253805954141331870179176019012710103231 ell45_2 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell45_4 : Nat.Prime 2373979882260353315102848830108150988868016737156518588174454901655117 :=
  Hex.ECPP.compact_sound _ 0x12ab69cba2eaa7b1fb3e9349288292e62216b6776bf613f99531a92157 0x57f5ec507e5f7ceb00529bbb09735a6af707ae0b8aaf853539ec28de71 0x57f5ec507e5f7ceb00529bbb09735a6af707ae0b8aaf853539ec28de71 11651346800689475296302714345945561557558488090978912105597 ell45_3 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell45_5 : Nat.Prime 187941442216016780162602803325437705617028302455529991907707855095413030146751 :=
  Hex.ECPP.compact_sound _ 0x0 0x1204fcda91ed6ac3e6c319db8f12dd9a0c5081a1d03d0471785e8da91e7b28dd7 0x1204fcda91ed6ac3e6c319db8f12dd9a0c5081a1d03d0471785e8da91e7b28dd7 2373979882260353315102848830108150988868016737156518588174454901655117 ell45_4 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell45_6 : Nat.Prime 509878554781575963993835714323796105019302615715142788165180304461438733660400346671 :=
  Hex.ECPP.compact_sound _ 0x62f0d5fbdda91d264cf820524c2589fdb859bd0c349c470d49626bf310cfe6cd73f63 0x3089af3d190a613e7fb514ba0742bb017b74730366e0d65809427b8725f6a7b33f92a5 0x3089af3d190a613e7fb514ba0742bb017b74730366e0d65809427b8725f6a7b33f92a5 187941442216016780162602803325437705617028302455529991907707855095413030146751 ell45_5 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell45_7 : Nat.Prime 62123603114587215453008943433211317435551830915809864752086775256888087058406703487367181 :=
  Hex.ECPP.compact_sound _ 0x704647e341ffa6e103eea68039fdcfcf2da0602c3563e5c4debb2c67a0ff2d636af2971ea 0x28f082f7444d154655c6b93e14dafe0fb52377b5d09db00dada6d8deb697af1b6dba950163 0x28f082f7444d154655c6b93e14dafe0fb52377b5d09db00dada6d8deb697af1b6dba950163 509878554781575963993835714323796105019302615715142788165180304461438733660400346671 ell45_6 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell45_8 : Nat.Prime 502952690815698096307560406035278825958227623092724518170430671585614568636453424238624417679 :=
  Hex.ECPP.compact_sound _ (502952690815698096307560406035278825958227623092724518170430671585614568636453424238624417679-0xbbced5c3f90888564bce297651902c3020301ff9d3820cce72e5463681763df9ba8615131da4) 0x76fa9dd4fae4709098120700a25cd1c38c92be6dc47f22f62dc19a856a5101104fd4014515dcc 0x76fa9dd4fae4709098120700a25cd1c38c92be6dc47f22f62dc19a856a5101104fd4014515dcc 62123603114587215453008943433211317435551830915809864752086775256888087058406703487367181 ell45_7 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell45_9 : Nat.Prime 121714551177398939306429618260537475881891084787878078060671320963414749809548251268059406111057 :=
  Hex.ECPP.compact_sound _ 0x241d85eb313fe60861e8f9704c7e7ec66ebd5d3365df734c635ccefb5c68164340ffc59b7bac265 0xce4a8356086b52ccf61b6d33e4932d86071476badc90b33a13e9f87c746b12e3fb20c0aeafe06fc 0xce4a8356086b52ccf61b6d33e4932d86071476badc90b33a13e9f87c746b12e3fb20c0aeafe06fc 502952690815698096307560406035278825958227623092724518170430671585614568636453424238624417679 ell45_8 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell45_10 : Nat.Prime 10224039947511431624586287366179795752012853996389055773435758738802807224536759261513142350216387201969 :=
  Hex.ECPP.compact_sound _ 0x20be1a064ed2fb394d8887b922ab7b9ac5e204d2effe1ef6e19e375a14a37f781ed0bd31f3f16e216251b 0xf256252e5a5f086024669f699fb456f3495398695e89a42015b1452511452022c424a8aa84868ea66ac78 0xf256252e5a5f086024669f699fb456f3495398695e89a42015b1452511452022c424a8aa84868ea66ac78 121714551177398939306429618260537475881891084787878078060671320963414749809548251268059406111057 ell45_9 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell45_11 : Nat.Prime 4795074735382861431930968774738324207694028524306467019608500101889639597105624208741239852253184896800471 :=
  Hex.ECPP.compact_sound _ 0x0 0x7190ce8530eedbea53989a7d62af0b8c4e06613becd749cbd870ba11c880ce7997062024cb84c261a67f79c9 0x7190ce8530eedbea53989a7d62af0b8c4e06613becd749cbd870ba11c880ce7997062024cb84c261a67f79c9 10224039947511431624586287366179795752012853996389055773435758738802807224536759261513142350216387201969 ell45_10 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell45_12 : Nat.Prime 30586073769747127582108487458425958527704021005142823348971191910673795868416604654650885225925011533555565078201617 :=
  Hex.ECPP.compact_sound _ (30586073769747127582108487458425958527704021005142823348971191910673795868416604654650885225925011533555565078201617-0x2a478a1a6459b00d699f48c06c267f782dfc53fed78c40296f7f2cfe30974e54f5952a6f084adc5a95ab95ea3226ea93) 0x6903f3d788eb1900661c0151dda650a83669f4701444499f6ac2ac4b74b70e5f334c00fee06e1f0e4afdaa4512f4e994 0x6903f3d788eb1900661c0151dda650a83669f4701444499f6ac2ac4b74b70e5f334c00fee06e1f0e4afdaa4512f4e994 4795074735382861431930968774738324207694028524306467019608500101889639597105624208741239852253184896800471 ell45_11 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell45_13 : Nat.Prime 135225375358527355132618282458920259137090410834719152306717177623057846076159275821998540820175130466593263991084586629683 :=
  Hex.ECPP.compact_sound _ (135225375358527355132618282458920259137090410834719152306717177623057846076159275821998540820175130466593263991084586629683-0x19e5cd945b91368a55c28d8997c9ec257f5215df94ec65f6dfe5d6cd885c4c6fb11c01a893a8219ccd8032c9c2bb2ce91ec831) 0x79eeac0b01fddce667f641c997cd94c1540f29cdf6c599887707eac3ef3b28cb05c39f8460550a6c9fdf0edbe31f840c763ce 0x79eeac0b01fddce667f641c997cd94c1540f29cdf6c599887707eac3ef3b28cb05c39f8460550a6c9fdf0edbe31f840c763ce 30586073769747127582108487458425958527704021005142823348971191910673795868416604654650885225925011533555565078201617 ell45_12 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell45_14 : Nat.Prime 18562291535899296201687077739392003056204931635271027055983233816798183637185022149281580582667188781242399274360972285157619089371 :=
  Hex.ECPP.compact_sound _ 0x4ef5cc9ebefb67982d2a72038d0bbb95425f136f3fbaebae85d77e46b8732b45567fc75c975d2233369e1817958f8711593fc3b68c6f 0x1a9d4b04f98c18b24fe68e9e685c46f2dc8615dc2ecc4b46adaa3bc72d52ed624f8f0c12e19ef56df1bcaf1241f3bd825f9c79f78131b 0x1a9d4b04f98c18b24fe68e9e685c46f2dc8615dc2ecc4b46adaa3bc72d52ed624f8f0c12e19ef56df1bcaf1241f3bd825f9c79f78131b 135225375358527355132618282458920259137090410834719152306717177623057846076159275821998540820175130466593263991084586629683 ell45_13 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell45_15 : Nat.Prime 7480568517610162735005848350520516217116829558923023052946269755757161111004163932857558809442078158581235625030944807848886880512943470149 :=
  Hex.ECPP.compact_sound _ (7480568517610162735005848350520516217116829558923023052946269755757161111004163932857558809442078158581235625030944807848886880512943470149-0x9f1f659c96a5e9ce12279fefd2efff4fc60977446f8a788ffb1239ea4e44cc4f95ff97b7dc67a34176a130a8a2a6c94f32b686094a59a5e2a1d) 0x242f47f6f76ef3eea29a453f299400d972758abe54003f10085414ddca6f97b2b9bde4e3fd32cf00cc91df73ed17196f51b938e491a9fc948d30 0x242f47f6f76ef3eea29a453f299400d972758abe54003f10085414ddca6f97b2b9bde4e3fd32cf00cc91df73ed17196f51b938e491a9fc948d30 18562291535899296201687077739392003056204931635271027055983233816798183637185022149281580582667188781242399274360972285157619089371 ell45_14 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell45_16 : Nat.Prime 14961137035220325470011696701041032434233659117846046105892539511514327028289548142724123151705254897985577340828239429013166768355901896733 :=
  Hex.ECPP.compact_sound _ 0x98ff18255f0c2b05512e8a01df6a6786d2982b4e6a0808e96ff792638f4b16b8ed76f2b17d6264a424d9aa19a1632c381d9b99fbd465fefe8b0 0x3641b9ccdc94193847c13def67e8a904436b3ce5f48d2300cf5df2409ab94a390e3d561ebf594ed77ad965a80394ff44f6a5770a4c899b0c5d06 0x3641b9ccdc94193847c13def67e8a904436b3ce5f48d2300cf5df2409ab94a390e3d561ebf594ed77ad965a80394ff44f6a5770a4c899b0c5d06 7480568517610162735005848350520516217116829558923023052946269755757161111004163932857558809442078158581235625030944807848886880512943470149 ell45_15 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell45_17 : Nat.Prime 5681318668422274730171611147673593508739163856008266129688623998801563732570813624178833342525941586595758884768166299774687288635661043871117953976087 :=
  Hex.ECPP.compact_sound _ (5681318668422274730171611147673593508739163856008266129688623998801563732570813624178833342525941586595758884768166299774687288635661043871117953976087-0x67047dbfab41c9ca7bdf74878155c99db783c2a39d55c7cecb8fbe53bac307d9c03b20581d29d67c4a26aa2e88b8e666e6147a02466de31b67862f8d0f229) 0xddf5b7128661967ea960df3db16da73985554fb7d66ca3124fc3c49baa5b11ea258740945a7b2e5603be557052f70d2dc939646cbbc70e9e5b9b2c8725bb4 0xddf5b7128661967ea960df3db16da73985554fb7d66ca3124fc3c49baa5b11ea258740945a7b2e5603be557052f70d2dc939646cbbc70e9e5b9b2c8725bb4 14961137035220325470011696701041032434233659117846046105892539511514327028289548142724123151705254897985577340828239429013166768355901896733 ell45_16 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell45_18 : Nat.Prime 22725274673689098920686444590694374034956655424033064518754495995206254930277470457175826830934940578476322521506323484619399687252930402008082994133771 :=
  Hex.ECPP.compact_sound _ 0x6d765878b497c686d4f679d3d190fcb00aa886b27fe7162766e749768d538444898ef39522a4b87dea3a59435ef292a9dd86ffcc1554b231ad826d659380 0x4cf487dfb332d533774a9b6f85c45a8fa29959addabd29022dd90870f5cb6c1c6618982243307d78ca491a48863f3c584f994f88ff43481da11f7e11d0aa77 0x4cf487dfb332d533774a9b6f85c45a8fa29959addabd29022dd90870f5cb6c1c6618982243307d78ca491a48863f3c584f994f88ff43481da11f7e11d0aa77 5681318668422274730171611147673593508739163856008266129688623998801563732570813624178833342525941586595758884768166299774687288635661043871117953976087 ell45_17 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell45_19 : Nat.Prime 307258826071763336017757966944716767606432151323106699371788107199377800666446199131980704472534527377907500502250396270699171974711687497233312707215112575027 :=
  Hex.ECPP.compact_sound _ 0x0 0x4ca09f0276af044e02daee6e8b9b960cde9247462a6cdccbaa6361c8fc9236902f4c3e0be2fb79b8d509f24dc8cb1a8ae493193d6d96de843c64a93d6164e523478b 0x4ca09f0276af044e02daee6e8b9b960cde9247462a6cdccbaa6361c8fc9236902f4c3e0be2fb79b8d509f24dc8cb1a8ae493193d6d96de843c64a93d6164e523478b 22725274673689098920686444590694374034956655424033064518754495995206254930277470457175826830934940578476322521506323484619399687252930402008082994133771 ell45_18 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell45_20 : Nat.Prime 1536294130358816680088789834723583838032160756615533496858940535996889003332231064558202442499243363797590224272350241779793252584624841900441309132956609096351 :=
  Hex.ECPP.compact_sound _ (1536294130358816680088789834723583838032160756615533496858940535996889003332231064558202442499243363797590224272350241779793252584624841900441309132956609096351-0x34b13d9a839a522c0c0e1e6ac31bc8d658623c692299de1d89777505f11fa3c41698bcf2ed4e77edff5b23d180ad3d07810c8de8d2e5482bb6ac2b72fb5cb0905bdd) 0x10cc3984dc27ea02e069758a5ab2847fcd95784c5b03865aea153d91532663483f553ae72612503bfd0adc223356a3a311e48fa8e389be0e7d877f8ce95ca582a1f8c 0x10cc3984dc27ea02e069758a5ab2847fcd95784c5b03865aea153d91532663483f553ae72612503bfd0adc223356a3a311e48fa8e389be0e7d877f8ce95ca582a1f8c 307258826071763336017757966944716767606432151323106699371788107199377800666446199131980704472534527377907500502250396270699171974711687497233312707215112575027 ell45_19 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell46_0 : Nat.Prime 1406726988283512770394680155367539 :=
  Hex.ECPP.compact_sound _ 0x0 0x16385dcced0653380f1d6a8cd136 0x16385dcced0653380f1d6a8cd136 662681790371730981476830963 prime246 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell46_1 : Nat.Prime 181503063996422934930943139508413913616544767 :=
  Hex.ECPP.compact_sound _ 0x0 0x7daf893cd8a1b6a95681df3ab9fa2a2e8314e 0x7daf893cd8a1b6a95681df3ab9fa2a2e8314e 1406726988283512770394680155367539 ell46_0 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell46_2 : Nat.Prime 61441770081204911215876007910670253835291330628138369162741 :=
  Hex.ECPP.compact_sound _ 0x0 0x813037c8591695c69af8782ba3aa65928f1ea391f383333f2 0x813037c8591695c69af8782ba3aa65928f1ea391f383333f2 181503063996422934930943139508413913616544767 ell46_1 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell46_3 : Nat.Prime 252032723606756213436082957523442759558131001357123662880939111612245233037147101 :=
  Hex.ECPP.compact_sound _ 0x0 0x25eb8b0cdf247ecfdda405d170dc2ee3dd40cb374494197370cbaaf7b1d9748616 0x25eb8b0cdf247ecfdda405d170dc2ee3dd40cb374494197370cbaaf7b1d9748616 61441770081204911215876007910670253835291330628138369162741 ell46_2 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell46_4 : Nat.Prime 448046133737438723311727756078149896949276202092158967553930201292336461926079533396037 :=
  Hex.ECPP.compact_sound _ 0x373e24259e4ab3191db21a229efe45146af7abc8d8e9f1c77d870ada9b0d75f6a2f68d4f 0xa3de9c09c9bef54c08bcbdfc710d19c776ed016717ffb99fd3275c9d9a6d7d583aa3fa08 0xa3de9c09c9bef54c08bcbdfc710d19c776ed016717ffb99fd3275c9d9a6d7d583aa3fa08 252032723606756213436082957523442759558131001357123662880939111612245233037147101 ell46_3 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell46_5 : Nat.Prime 17898507522483433224249248967767397206138754184605382750822578941460205445013756080412980349683 :=
  Hex.ECPP.compact_sound _ 0xbd1fa8c3f8d8b244831f3afc272163143bc7f82d4da629a2f0303783008344714c7f346c8158d0 0xab601d0cadb4b3a105d5dd3af9ed1e0e43d030de08cc5769a279d08d738c1b51b493408b986a2b 0xab601d0cadb4b3a105d5dd3af9ed1e0e43d030de08cc5769a279d08d738c1b51b493408b986a2b 448046133737438723311727756078149896949276202092158967553930201292336461926079533396037 ell46_4 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell46_6 : Nat.Prime 24724081198809329858494718096033650554907258701233032780447732723204567460078893124832140610163937860374451 :=
  Hex.ECPP.compact_sound _ 0x4d276dec813b12a5463d328e1a64a55c9a3ffcf6f2bc979597dad9e8060965994bbbeb768e71ee88d0612b10 0x28faa92a011713c3ac7ecda8d39f92f23910d7edeefccec89baced6b09d7be4a25a885a94824fce8b06f46ed5 0x28faa92a011713c3ac7ecda8d39f92f23910d7edeefccec89baced6b09d7be4a25a885a94824fce8b06f46ed5 17898507522483433224249248967767397206138754184605382750822578941460205445013756080412980349683 ell46_5 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell46_7 : Nat.Prime 131599234198956384753976894373311474100382907371659294293511979366803865361104956085357761652578324835283572802991293 :=
  Hex.ECPP.compact_sound _ 0x0 0x68711ccd859fa1f72523af61ee05a7abc760cc06690df20350ac3886d45e89b40d5b956e3142db332cef8fd4e293700d 0x68711ccd859fa1f72523af61ee05a7abc760cc06690df20350ac3886d45e89b40d5b956e3142db332cef8fd4e293700d 24724081198809329858494718096033650554907258701233032780447732723204567460078893124832140610163937860374451 ell46_6 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell46_8 : Nat.Prime 1184393107790607462785792049359803266903446166344933648641607162916362514886383775201047185414203735179485927319738577 :=
  Hex.ECPP.compact_sound _ 0x0 0x14eb01d23cd6f654b66b61d8d0bb3a7f693ea23a3a782e7182f911368df441ac83b19a64ae8798982165f681fd528b8e88 0x14eb01d23cd6f654b66b61d8d0bb3a7f693ea23a3a782e7182f911368df441ac83b19a64ae8798982165f681fd528b8e88 131599234198956384753976894373311474100382907371659294293511979366803865361104956085357761652578324835283572802991293 ell46_7 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell46_9 : Nat.Prime 170552607521847474641154055107811670434096247953670445404392167345031034292770493999136384082331201082196636165811109493 :=
  Hex.ECPP.compact_sound _ (170552607521847474641154055107811670434096247953670445404392167345031034292770493999136384082331201082196636165811109493-0x80c213f105229f0c901ec2fe94e7f1ff2535f36918a83d4370056cb17ee1f977b891badfd4e45a0ffb29d6e9eca364710e9) 0x55ddd02caf3d9ff4a99aa052b4c77b29e2a38d434edd28f6f112139451289aacfdf8019a12e3636a21b60d7f5fbbc2b0392 0x55ddd02caf3d9ff4a99aa052b4c77b29e2a38d434edd28f6f112139451289aacfdf8019a12e3636a21b60d7f5fbbc2b0392 1184393107790607462785792049359803266903446166344933648641607162916362514886383775201047185414203735179485927319738577 ell46_8 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell46_10 : Nat.Prime 8868735591136068681340010865606206862573004893590863161028388915299753578897840906740777803607130470621284035503555274313 :=
  Hex.ECPP.compact_sound _ 0x176b9ef359c8b7bdce519bc4c8d46339c663b1ec3ff4f28d5fd35806420c6a71c9aeef30f381062ce899f33a5c31c59e2da9e 0x361e909ff1b807fa128fe41a571ceac8f04a276715ef423bfbecf9d7d21d63b162589e2287596d37d8db75d50306236b6a1eb 0x361e909ff1b807fa128fe41a571ceac8f04a276715ef423bfbecf9d7d21d63b162589e2287596d37d8db75d50306236b6a1eb 170552607521847474641154055107811670434096247953670445404392167345031034292770493999136384082331201082196636165811109493 ell46_9 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell46_11 : Nat.Prime 207152662243058754185465240674831236811854821438694540277657849810016634038019270043571880000200013431341912328737523854849629673 :=
  Hex.ECPP.compact_sound _ 0x0 0x2ed3966d96ced817fe8465a012daaa9517ac0f0603fd08381730b6d6f252cfa71f6faf4a6bb277943b8e20bfbb418920ed187f6f1b4 0x2ed3966d96ced817fe8465a012daaa9517ac0f0603fd08381730b6d6f252cfa71f6faf4a6bb277943b8e20bfbb418920ed187f6f1b4 8868735591136068681340010865606206862573004893590863161028388915299753578897840906740777803607130470621284035503555274313 ell46_10 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell46_12 : Nat.Prime 1405566021399933801900360528021965517435105979930703819185363182244434574672875078502827944441748938479843501667934443131105125330205794329 :=
  Hex.ECPP.compact_sound _ 0x31b9a350a24567a3f4a94b9588b5313a45e106ddb01be59e601c0fd61e3bf26350cd41f49461f53f5ba01b32d3347f105f0b3b96a29974c6e47 0xf0f93ef7ad9ffe469960a6c68401e5a3a36fd78d77a94e576dd4d2a0280f5942ddbe1b99ebb329020835953152be908878385fcbafa8697b04 0xf0f93ef7ad9ffe469960a6c68401e5a3a36fd78d77a94e576dd4d2a0280f5942ddbe1b99ebb329020835953152be908878385fcbafa8697b04 207152662243058754185465240674831236811854821438694540277657849810016634038019270043571880000200013431341912328737523854849629673 ell46_11 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell46_13 : Nat.Prime 10762568015857561514134062001280160295345454609563271798107159534942953443880825194705571509009896257467914787630367698652137487345299087116220789 :=
  Hex.ECPP.compact_sound _ 0x67c31cc60ed42e7aa27b43c6e6a420342e28f2bc5faecd993d5993b53d2d9a5d256814240ad17b2a1bf0914158abb88dce9cf85d40d2a843b005b92 0x18656b1fbe2c44c8244151fe5325d7946dce111f6ffe8356ec05e4316208dac45f8a84d4d8ff561e485a96b0f8ba59a572480e40ab1a5676f523753e7 0x18656b1fbe2c44c8244151fe5325d7946dce111f6ffe8356ec05e4316208dac45f8a84d4d8ff561e485a96b0f8ba59a572480e40ab1a5676f523753e7 1405566021399933801900360528021965517435105979930703819185363182244434574672875078502827944441748938479843501667934443131105125330205794329 ell46_12 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell46_14 : Nat.Prime 3609302522093944256695456630563310716166165621499310140397822700159864038076805581869945634249383071699552431841494966651054376326054489424799833032643 :=
  Hex.ECPP.compact_sound _ 0x75899abab316dd82f8f25b65c8bef858351af071a6466a2186d2f6f5a88c5365052d9bf22448ada1f8b6f73c6f602488c321f56d185fcc5d62379f0cbeae3 0xf62c2b98c008d81473543adb160b98791ddaa069ca5f98c938ce2b7a95ec46d8d4d9eff4a0fe63eb59c74511a228fa5558e6d6a0446a1f79eed3efb61bc87 0xf62c2b98c008d81473543adb160b98791ddaa069ca5f98c938ce2b7a95ec46d8d4d9eff4a0fe63eb59c74511a228fa5558e6d6a0446a1f79eed3efb61bc87 10762568015857561514134062001280160295345454609563271798107159534942953443880825194705571509009896257467914787630367698652137487345299087116220789 ell46_13 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell46_15 : Nat.Prime 2078922159700890952414016064638161339404549736327387647767741897065080087291862121450294888880174147037195344437596419615525253481067589546205246814281496743 :=
  Hex.ECPP.compact_sound _ (2078922159700890952414016064638161339404549736327387647767741897065080087291862121450294888880174147037195344437596419615525253481067589546205246814281496743-0x5c338a91d148a7c9a995f0f2d365aeed56f8695ffbe15b3600756f14087a726320d4d0f891a928c1112d8e1804959f65a380e8f5b3fbbcb9a7bfe354e6af48f42) 0xa88ad927ef9ceac007ddcd81198dbe9b853d107e861c9ae9bc0d2a9d80eee5059eb2f09efa0f0114344e7a0ef6495b0daa5467a6c17b83d01cb5726f68764a9be 0xa88ad927ef9ceac007ddcd81198dbe9b853d107e861c9ae9bc0d2a9d80eee5059eb2f09efa0f0114344e7a0ef6495b0daa5467a6c17b83d01cb5726f68764a9be 3609302522093944256695456630563310716166165621499310140397822700159864038076805581869945634249383071699552431841494966651054376326054489424799833032643 ell46_14 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell46_16 : Nat.Prime 60838783856339499348196166244888643569911598122731742009110904166012801420959682387569374925412536449748370471409341924721592595603728364099376282974214676814656747 :=
  Hex.ECPP.compact_sound _ (60838783856339499348196166244888643569911598122731742009110904166012801420959682387569374925412536449748370471409341924721592595603728364099376282974214676814656747-0x101b582e851c6782715043b453f03d777c2d5723b5e42af20daeab5d61d03fea85e3b7f0ec24e08c0dda0bf77b03da7deba31dc8642ea1392dcf8410f81a577616cda0f6) 0x10f8f478ca5bf809bec9866e12e1e97e047d34d072016080aff745cb989ce08c759734ba498be9526ee26a5d20c1521200106174220a1967c4b6ccf9ed5ebcbd6c43bbef 0x10f8f478ca5bf809bec9866e12e1e97e047d34d072016080aff745cb989ce08c759734ba498be9526ee26a5d20c1521200106174220a1967c4b6ccf9ed5ebcbd6c43bbef 2078922159700890952414016064638161339404549736327387647767741897065080087291862121450294888880174147037195344437596419615525253481067589546205246814281496743 ell46_15 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell47_0 : Nat.Prime 1585193711950422620124735457663363 :=
  Hex.ECPP.compact_sound _ 0x0 0x32655bafb62cf62d809264b014f3 0x32655bafb62cf62d809264b014f3 153708640827440233 prime204 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell47_1 : Nat.Prime 2877407166477032280288822485687077108951 :=
  Hex.ECPP.compact_sound _ 0x0 0xd8f67fce0a6542fbcb64c29b39b66aaf 0xd8f67fce0a6542fbcb64c29b39b66aaf 1585193711950422620124735457663363 ell47_0 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell47_2 : Nat.Prime 2049140515550370367802611435634843549982102582397 :=
  Hex.ECPP.compact_sound _ 0x0 0x5d0c84e46d5c650b40d0b89f02ecfa267bd279b6 0x5d0c84e46d5c650b40d0b89f02ecfa267bd279b6 2877407166477032280288822485687077108951 ell47_1 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell47_3 : Nat.Prime 1411183647984589111564992220707745659068432213798259127 :=
  Hex.ECPP.compact_sound _ 0x0 0xb839b83d0353ed05c9dd34490c245846a78c6dc4a23a5 0xb839b83d0353ed05c9dd34490c245846a78c6dc4a23a5 2049140515550370367802611435634843549982102582397 ell47_2 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell47_4 : Nat.Prime 3987933018838401615237978201118448177843114523441188601718381 :=
  Hex.ECPP.compact_sound _ 0x0 0x75a7b16571a109e0ee33fc16b57d8edad5e9ebabec7683ca51 0x75a7b16571a109e0ee33fc16b57d8edad5e9ebabec7683ca51 1411183647984589111564992220707745659068432213798259127 ell47_3 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell47_5 : Nat.Prime 898246871139201209606359509236388712005602278254225548704639077471254762647725523 :=
  Hex.ECPP.compact_sound _ 0x0 0x2eb102a1faf594aa975e0f1046e1ea3f95ec2b09eafaa9900ac05c9d8551ecb5471 0x2eb102a1faf594aa975e0f1046e1ea3f95ec2b09eafaa9900ac05c9d8551ecb5471 3987933018838401615237978201118448177843114523441188601718381 ell47_4 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell47_6 : Nat.Prime 2525870201643433801413082939972725058159752773215311491816168595019374404870646060793 :=
  Hex.ECPP.compact_sound _ 0x0 0xe811e52d3e1125e26dd11d379906ea99553af16b12418317807931e9ed75b95ae619e8 0xe811e52d3e1125e26dd11d379906ea99553af16b12418317807931e9ed75b95ae619e8 898246871139201209606359509236388712005602278254225548704639077471254762647725523 ell47_5 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell47_7 : Nat.Prime 97895151405094563841366855504522905079097538104120968877671427084854975998458302944219061 :=
  Hex.ECPP.compact_sound _ 0x0 0x4a15c8f650eb892b1fd03d6b0be3ea0a6417ff64f2448bfb3b8f25effc0ffac67395623cfd 0x4a15c8f650eb892b1fd03d6b0be3ea0a6417ff64f2448bfb3b8f25effc0ffac67395623cfd 2525870201643433801413082939972725058159752773215311491816168595019374404870646060793 ell47_6 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell47_8 : Nat.Prime 351137032945116246675865986160801721241918298686757902457108181327866393379029157661317317758620164661 :=
  Hex.ECPP.compact_sound _ 0xc9c754f247a0cab2d95a743cc4f59a3caeceef464fe42375508cb7fed39c6764c08f687a74339cc51698 0x615880e3b0f9a5703a885a92d493dab4bed689d8a7fe116f0ee7073c959bd5c14cf016c468c54f66164c 0x615880e3b0f9a5703a885a92d493dab4bed689d8a7fe116f0ee7073c959bd5c14cf016c468c54f66164c 97895151405094563841366855504522905079097538104120968877671427084854975998458302944219061 ell47_7 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell47_9 : Nat.Prime 275642570861916253640554799136229351174905864469104978888990168763219229632691265999118673404366091770099 :=
  Hex.ECPP.compact_sound _ 0xe52c4f0058d8fc48e6ca00b2aaee3a9e50419d1d4b5cc7c1d1dfa9e48498c8301bd8840cae7b1cffc5b5e7 0x18612e09b03b96e8c5af1fca938df72a17660aec75de98862b024e1139b525019e6779d0916e0980109c1d0 0x18612e09b03b96e8c5af1fca938df72a17660aec75de98862b024e1139b525019e6779d0916e0980109c1d0 351137032945116246675865986160801721241918298686757902457108181327866393379029157661317317758620164661 ell47_8 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell47_10 : Nat.Prime 765391343438409583723742417857402329701457589276917993902405601537822367168174884114351963514295522685024779933998561 :=
  Hex.ECPP.compact_sound _ 0x0 0x100a3dba1f0533ea5baf0626060dbaecc615ee00097429e99ec5a56781b79526f110873c845aff1fcb5398a51091fc1732 0x100a3dba1f0533ea5baf0626060dbaecc615ee00097429e99ec5a56781b79526f110873c845aff1fcb5398a51091fc1732 275642570861916253640554799136229351174905864469104978888990168763219229632691265999118673404366091770099 ell47_9 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell47_11 : Nat.Prime 10182242905425689229705402087361066131154675970749051578969775050481820087277445849729563904913986991938495569227000393739917 :=
  Hex.ECPP.compact_sound _ 0x5d2d386a96ee2aff5229448bac29086c9392bd8251b6f4276bd3d693217a39fa9b789b092ae23581123266c9a9ebd87cea2be51 0x50cb413530a84bad6ea70e8720a715cba118dcc85de09151939dcd0c3016da00fd94a7933330f4e17ba943037955168d20173e2 0x50cb413530a84bad6ea70e8720a715cba118dcc85de09151939dcd0c3016da00fd94a7933330f4e17ba943037955168d20173e2 765391343438409583723742417857402329701457589276917993902405601537822367168174884114351963514295522685024779933998561 ell47_10 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell47_12 : Nat.Prime 11261560653400812288054174708621339141057071623648451046340571212544422201324249757036663035629691863512970747947764373019013207 :=
  Hex.ECPP.compact_sound _ (11261560653400812288054174708621339141057071623648451046340571212544422201324249757036663035629691863512970747947764373019013207-0x2ec0e4a7820a6dfc8c9231bef3a237d44685ebcf866f996bd2731eeef9a434b14a247d5a94ba76b0d603dff54a55d053af811117) 0x37ae6643174ce0eaf3817fb0c366ee2a84df2dbac9898be94bef11c85eba04b63707ea46a1def01c499b446075b5d9945e4bfe6feb 0x37ae6643174ce0eaf3817fb0c366ee2a84df2dbac9898be94bef11c85eba04b63707ea46a1def01c499b446075b5d9945e4bfe6feb 10182242905425689229705402087361066131154675970749051578969775050481820087277445849729563904913986991938495569227000393739917 ell47_11 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell47_13 : Nat.Prime 250592247659474875033781495616242038566801957769425332683170390620640016760833675055303944803891169229304564348959144263241327118487 :=
  Hex.ECPP.compact_sound _ 0x0 0x23d003d21fd595ec911819464398fb8efb0583b3ab597ee88f98b3794bebf984be37536ecdafeb304dbbae7c08b9245d3c1c710d261a0 0x23d003d21fd595ec911819464398fb8efb0583b3ab597ee88f98b3794bebf984be37536ecdafeb304dbbae7c08b9245d3c1c710d261a0 11261560653400812288054174708621339141057071623648451046340571212544422201324249757036663035629691863512970747947764373019013207 ell47_12 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell47_14 : Nat.Prime 501184495318949750067562991232484077133603915538850665366340781242210810199421148119893174011168678470752131192387806996012626998593 :=
  Hex.ECPP.compact_sound _ (501184495318949750067562991232484077133603915538850665366340781242210810199421148119893174011168678470752131192387806996012626998593-0xee150a1d0ae1fa7e0c62958c93c496c65601d1f34adfecf66b190c91067fddfde9acf93898c751e4feea6cdf0360aea87d6e6c5b66dfd) 0x9556b212e8ebe1195a7a78db57fd1156a16caf7de4b891c970f5c2d630f2b66bf3bf2bec1b2204adeda99afd1bed2bf71cf4357cad89f 0x9556b212e8ebe1195a7a78db57fd1156a16caf7de4b891c970f5c2d630f2b66bf3bf2bec1b2204adeda99afd1bed2bf71cf4357cad89f 250592247659474875033781495616242038566801957769425332683170390620640016760833675055303944803891169229304564348959144263241327118487 ell47_13 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell47_15 : Nat.Prime 976808581376633062881680269912111466333394031385219946798998182641077916670606911800818621827101239780570781961298256145090099628036157 :=
  Hex.ECPP.compact_sound _ 0x5793fb74403c316e013da978db507fba5a0f1c870a4203be58802662adaa590eb2768938b177543b0308bb996a980bb371082a9a1459ace2 0xbdf4d255ba5de687317594114fb51460b1f169ac42ed780d7652d05b7506ebc5e3c25666bacb136d6823009c43302fa267476aeaf3a90036 0xbdf4d255ba5de687317594114fb51460b1f169ac42ed780d7652d05b7506ebc5e3c25666bacb136d6823009c43302fa267476aeaf3a90036 501184495318949750067562991232484077133603915538850665366340781242210810199421148119893174011168678470752131192387806996012626998593 ell47_14 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell47_16 : Nat.Prime 66422983533611048275954258354023579710670794134194956382331876419593270827748933423921945397980363705253203508623083365630265878384928331 :=
  Hex.ECPP.compact_sound _ (66422983533611048275954258354023579710670794134194956382331876419593270827748933423921945397980363705253203508623083365630265878384928331-0xad61fc4389c151515cf786fba726a0d7fc89615768d3085bbca9ee48c60a6587b6f3caba008ebdf71eae02a864802768028668e553026a1bb) 0x16f0e453e141fb5b90ea91de5d916ea9a542626fad85f4d12e927e5fab3d129dad2a7641073d4139bcfeb2581fcb0d85cf972d8c36d9aa6d76 0x16f0e453e141fb5b90ea91de5d916ea9a542626fad85f4d12e927e5fab3d129dad2a7641073d4139bcfeb2581fcb0d85cf972d8c36d9aa6d76 976808581376633062881680269912111466333394031385219946798998182641077916670606911800818621827101239780570781961298256145090099628036157 ell47_15 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell47_17 : Nat.Prime 12481827950081063687732628586466946707661793327915999048771538244881442489152356132580719464267267033029440181214792872008532897528598862213765651003 :=
  Hex.ECPP.compact_sound _ (12481827950081063687732628586466946707661793327915999048771538244881442489152356132580719464267267033029440181214792872008532897528598862213765651003-0x57a763bc5b1c0719e43c184c1ce1527d2791a655377fbad06ba6a28cd4ee5f35bf43239cc5df962032cd85dcfe67789c9885dcbf572d893e65b10807207) 0xabc0a04ab7ee7721618ae85a343a16c4621b895d2d3fe911f6472921c00ad6089c1e4da9adf10db3c6be53549aa46895c3aaaa1df153a77744aaa890f48 0xabc0a04ab7ee7721618ae85a343a16c4621b895d2d3fe911f6472921c00ad6089c1e4da9adf10db3c6be53549aa46895c3aaaa1df153a77744aaa890f48 66422983533611048275954258354023579710670794134194956382331876419593270827748933423921945397980363705253203508623083365630265878384928331 ell47_16 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell47_18 : Nat.Prime 35086418367677870026216418956558587195237301044771873326096794006361734836997745883345451029560753831167281582800673346166894066257368107745458998896121 :=
  Hex.ECPP.compact_sound _ 0x0 0x82952edf6668fde95a2405542efe934d550a3b4196055d20bbc242eae1226addf8c1f914cf62c227cfb7ff4c502e719ca5c8861dff3279fd36c3f5610e81d3 0x82952edf6668fde95a2405542efe934d550a3b4196055d20bbc242eae1226addf8c1f914cf62c227cfb7ff4c502e719ca5c8861dff3279fd36c3f5610e81d3 12481827950081063687732628586466946707661793327915999048771538244881442489152356132580719464267267033029440181214792872008532897528598862213765651003 ell47_17 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell47_19 : Nat.Prime 30365856554072121715019235733724238315402879324907220716930405243951820670293221213865332080244098341597036997095348535850630900858519960793741991364314562531 :=
  Hex.ECPP.compact_sound _ 0x0 0x4934e30465cd1a8bcc16b12b1c30223fdbc163915186ab4edcfe0cf75c38301b5e63c74eac4641826f9af41a7f604b0f3875b2fc06aef496fb65c52a3e8c62c0f41 0x4934e30465cd1a8bcc16b12b1c30223fdbc163915186ab4edcfe0cf75c38301b5e63c74eac4641826f9af41a7f604b0f3875b2fc06aef496fb65c52a3e8c62c0f41 35086418367677870026216418956558587195237301044771873326096794006361734836997745883345451029560753831167281582800673346166894066257368107745458998896121 ell47_18 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell47_20 : Nat.Prime 2708603496068090850481041517388687300376034260022139885987626564375055932062546019576976141054291535279247201757615311830530023948873590498068331494295011626465304228693 :=
  Hex.ECPP.compact_sound _ (2708603496068090850481041517388687300376034260022139885987626564375055932062546019576976141054291535279247201757615311830530023948873590498068331494295011626465304228693-0x5ab96f6b491a875dde13bf23ea260e06a01948504eebaaa2a75ff2737c2743a6d85cddf6c3d5bbc57af9aa1edce08e3a6954bacc9b39988ece5475bac030b26ce10d9447c06f) 0x52978c2d88f4798d2b96d103bf985dfee496e0a3b87d869152ca858c70183f6f1f0d572211f4e8dd3768d100ec30fdd9699a2f2556557e7456afc819d7ebb94266d88f7e1708 0x52978c2d88f4798d2b96d103bf985dfee496e0a3b87d869152ca858c70183f6f1f0d572211f4e8dd3768d100ec30fdd9699a2f2556557e7456afc819d7ebb94266d88f7e1708 30365856554072121715019235733724238315402879324907220716930405243951820670293221213865332080244098341597036997095348535850630900858519960793741991364314562531 ell47_19 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell48_0 : Nat.Prime 64687176446909310241512627050761437319 :=
  Hex.ECPP.compact_sound _ 0x0 0xea4877639a8bc81e9a571877d922a54 0xea4877639a8bc81e9a571877d922a54 18409416363130588715239 prime228 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell48_1 : Nat.Prime 238372762704272383514468169020788096561285933 :=
  Hex.ECPP.compact_sound _ 0x0 0x2af9ec38b17ed13987f254df5e6a0046af9af 0x2af9ec38b17ed13987f254df5e6a0046af9af 64687176446909310241512627050761437319 ell48_0 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell48_2 : Nat.Prime 342601115894004165545276471297399069716353267720848201 :=
  Hex.ECPP.compact_sound _ (342601115894004165545276471297399069716353267720848201-0x19f0ceda43923a139d87ea091177f16f796c3db9636ed) 0x26c8c895b3cd842dc0b8bcc91bc01612af0aea4f3a995 0x26c8c895b3cd842dc0b8bcc91bc01612af0aea4f3a995 238372762704272383514468169020788096561285933 ell48_1 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell48_3 : Nat.Prime 46558334978371407647932826547947269110936041129913773445933265326887 :=
  Hex.ECPP.compact_sound _ 0xd2e7b284a10b52dcaa2a971e51571e54695dbce8a70b99663c788dba 0x18294ad1b52728536c409742c544baebeb71ab5e754f2feefe3a4ee91 0x18294ad1b52728536c409742c544baebeb71ab5e754f2feefe3a4ee91 342601115894004165545276471297399069716353267720848201 ell48_2 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell48_4 : Nat.Prime 20911443363860625888030789379877776175699271712069689106395020773251441199 :=
  Hex.ECPP.compact_sound _ 0x3321204da14a58baee7c04f40fc4a41f1f5d21d0a46beafc1c385181766ff 0x8626be513db6a44f9fedca77b467797cef4e0337aea7807a04f1b0ac9b23 0x8626be513db6a44f9fedca77b467797cef4e0337aea7807a04f1b0ac9b23 46558334978371407647932826547947269110936041129913773445933265326887 ell48_3 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell48_5 : Nat.Prime 188202990274745632992277104418899985588119432157978956154367298364864290793 :=
  Hex.ECPP.compact_sound _ 0x0 0x282c769ca1b48ffd76754a4aee6713ed4b0afeec80479f842807f81119fa18 0x282c769ca1b48ffd76754a4aee6713ed4b0afeec80479f842807f81119fa18 20911443363860625888030789379877776175699271712069689106395020773251441199 ell48_4 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell48_6 : Nat.Prime 35724069979475338569768266469519699637684809604673398652877943438304896919683819543 :=
  Hex.ECPP.compact_sound _ 0x0 0x448a761dadbe17f15f735aaceb416435f53f5548b8e6c2fa5ecd2e495c928f10ae24 0x448a761dadbe17f15f735aaceb416435f53f5548b8e6c2fa5ecd2e495c928f10ae24 188202990274745632992277104418899985588119432157978956154367298364864290793 ell48_5 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell48_7 : Nat.Prime 1796313410777958449303657742886859056881705361437419308099780991571987622004406902535073 :=
  Hex.ECPP.compact_sound _ 0x0 0x2a5493e209aff462db83f1e889e1bf98b6d0d2009d70f7225a168c6beed092df46f15c405 0x2a5493e209aff462db83f1e889e1bf98b6d0d2009d70f7225a168c6beed092df46f15c405 35724069979475338569768266469519699637684809604673398652877943438304896919683819543 ell48_6 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell48_8 : Nat.Prime 26752425570493114845099851922162019346636019561054543011314049290396911189699559057662649243579 :=
  Hex.ECPP.compact_sound _ 0x0 0x2b100125d79b04cd744e1796f92df360b7ce1868d8735bcfcac9adccd01a1af1a4ef33a21ebd4ed 0x2b100125d79b04cd744e1796f92df360b7ce1868d8735bcfcac9adccd01a1af1a4ef33a21ebd4ed 1796313410777958449303657742886859056881705361437419308099780991571987622004406902535073 ell48_7 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell48_9 : Nat.Prime 6881031501275136759322653502143371256047438363010919250485292831904088625629003155037710247891503841793686021 :=
  Hex.ECPP.compact_sound _ (6881031501275136759322653502143371256047438363010919250485292831904088625629003155037710247891503841793686021-0x22bc55bfccbeba1792c0d36ac130cfbbe48c0089a498296908f5a3c5edd394e6fc766509663b4eed653018b82f) 0x164fd9ff78a792bf29291ecf3f5111dcc83d8f864e820d38e408808daec1ccd9b4f1638fb6e3274b526e65d2c54 0x164fd9ff78a792bf29291ecf3f5111dcc83d8f864e820d38e408808daec1ccd9b4f1638fb6e3274b526e65d2c54 26752425570493114845099851922162019346636019561054543011314049290396911189699559057662649243579 ell48_8 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell48_10 : Nat.Prime 495434268091809846671231052154322730435415562136786186028289844513842968226932138094598289408480650382414370507 :=
  Hex.ECPP.compact_sound _ (495434268091809846671231052154322730435415562136786186028289844513842968226932138094598289408480650382414370507-0x31b5e710f6efe50b6a339f97145661ee3b160081b4f9e30b7a36e47636b041f020456d11fec3c41e53c78bb1ae97) 0x75ccfc6e447562a3f0fd41fb2a4cbaa16ad9f627c5e2f6ca715419e5550a8b7dd63d956bd54d474932556cb32889 0x75ccfc6e447562a3f0fd41fb2a4cbaa16ad9f627c5e2f6ca715419e5550a8b7dd63d956bd54d474932556cb32889 6881031501275136759322653502143371256047438363010919250485292831904088625629003155037710247891503841793686021 ell48_9 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell48_11 : Nat.Prime 433504984580333615837327170635032389130988616869687912776042876031854276371961282034901823210936735378578638639827 :=
  Hex.ECPP.compact_sound _ (433504984580333615837327170635032389130988616869687912776042876031854276371961282034901823210936735378578638639827-0xf7dd8eed00a31204a77818c360f6315584f21a5b464c7cd65ae080c41b809ac07176e8258490361fddb3bf86368fbd) 0x17d74b16a42c52bd0deb331a7808a8d87f7bbf3a66343c8e8b17fcfc0cbea0ee633ae163f65653c1bf84d80ae530024 0x17d74b16a42c52bd0deb331a7808a8d87f7bbf3a66343c8e8b17fcfc0cbea0ee633ae163f65653c1bf84d80ae530024 495434268091809846671231052154322730435415562136786186028289844513842968226932138094598289408480650382414370507 ell48_10 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell48_12 : Nat.Prime 34680398766426689266986173650802591130479089349575033022094024593879086134286074320065592246754656714403284353011553 :=
  Hex.ECPP.compact_sound _ (34680398766426689266986173650802591130479089349575033022094024593879086134286074320065592246754656714403284353011553-0x61a44c05f340a40b78205b08ae66ec24ea9c84cd62bc84105eb0fcf25734c2fd33f2b37ec836eccb7ed9e591bf61c305) 0xd352b999aea1dba356aaeb8ed6e7943826d449667cf8fb8e1a54491218cc50f5743c7cd35e999d902641041e8ecd1658 0xd352b999aea1dba356aaeb8ed6e7943826d449667cf8fb8e1a54491218cc50f5743c7cd35e999d902641041e8ecd1658 433504984580333615837327170635032389130988616869687912776042876031854276371961282034901823210936735378578638639827 ell48_11 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell48_13 : Nat.Prime 470682372057943026731536348788692766822862200652432348175859106489322830689459483381134188364220643754267149646445729397 :=
  Hex.ECPP.compact_sound _ (470682372057943026731536348788692766822862200652432348175859106489322830689459483381134188364220643754267149646445729397-0x12fccbd28449b1c1600714244f4fe7ea8fe23350e64fd56ce010b3d563e6ccb2049b1d4da896be49b74ad58d42b7fd3ffdc6) 0x2aae89ec790b6c30ec4c6bdf3b1f536f84947a09ef2dfb2486034af4a22e4652a9125d55463113a7af8322817e850334238 0x2aae89ec790b6c30ec4c6bdf3b1f536f84947a09ef2dfb2486034af4a22e4652a9125d55463113a7af8322817e850334238 34680398766426689266986173650802591130479089349575033022094024593879086134286074320065592246754656714403284353011553 ell48_12 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell48_14 : Nat.Prime 60718025995474650448368188993741366920149223884163772914685833511707241737822275430576788563804982739045476524537871351751 :=
  Hex.ECPP.compact_sound _ 0x0 0xf383414dd2689f2e8d12b715acdae9939dde906920f6d1843e447fe76b8a7137da4b0af609e17f2e614261a7ab8e7197872cb 0xf383414dd2689f2e8d12b715acdae9939dde906920f6d1843e447fe76b8a7137da4b0af609e17f2e614261a7ab8e7197872cb 470682372057943026731536348788692766822862200652432348175859106489322830689459483381134188364220643754267149646445729397 ell48_13 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell48_15 : Nat.Prime 582163543361221958822477224787814333756917176894337008401751934075463172983406498883291206077678200271984716036002925037875691618253 :=
  Hex.ECPP.compact_sound _ 0x13566bd81f6f9313482a03a177f506339da477c4f635268956966fecc4ab11089164384ae00909d35ed418e04dffc6eb3d46c148e45962 0xe82c18cbd9d511a900c4b1384de008cb04331d10911f9d9272f7f9a1afd69d70d2a1fd5c994a69409cae7702b59f4762719bbd1fe74a 0xe82c18cbd9d511a900c4b1384de008cb04331d10911f9d9272f7f9a1afd69d70d2a1fd5c994a69409cae7702b59f4762719bbd1fe74a 60718025995474650448368188993741366920149223884163772914685833511707241737822275430576788563804982739045476524537871351751 ell48_14 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell48_16 : Nat.Prime 183963679702146138987902803032949329467185827898610494654953611167862090857269599349478236733630237930681358299094320476675621584689411 :=
  Hex.ECPP.compact_sound _ 0x0 0x1821f46aad59907a4f7aeeb36dd8c4aec421dc6fbffcc5a42a71fe656ff1944c0c59aefef2ca958e2da2bf4ad755fc24b3ce0923331c192b 0x1821f46aad59907a4f7aeeb36dd8c4aec421dc6fbffcc5a42a71fe656ff1944c0c59aefef2ca958e2da2bf4ad755fc24b3ce0923331c192b 582163543361221958822477224787814333756917176894337008401751934075463172983406498883291206077678200271984716036002925037875691618253 ell48_15 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell48_17 : Nat.Prime 31072201356411291459612735043477273544325555075386906989200284740696576376474887690389063909175018955012894830281694918452848373234211213619 :=
  Hex.ECPP.compact_sound _ (31072201356411291459612735043477273544325555075386906989200284740696576376474887690389063909175018955012894830281694918452848373234211213619-0x4e9d9ed97315123bd9949483a080f0f11bd21c1d034852a5e3e5c07f8c22544e07637273dda086f835c8441a72315f682023bbc8ad7a1d5ec41c) 0x5f625f97a11e3f8ff84e182169194dac8500714570a3c71b55c534d1e505f734de46d18b6c7d56c396e81efa9a55a70c2d788fa62cb99b990eb 0x5f625f97a11e3f8ff84e182169194dac8500714570a3c71b55c534d1e505f734de46d18b6c7d56c396e81efa9a55a70c2d788fa62cb99b990eb 183963679702146138987902803032949329467185827898610494654953611167862090857269599349478236733630237930681358299094320476675621584689411 ell48_16 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell48_18 : Nat.Prime 70751402488548510653538197693997751860429288906655987214409048354566104448094195187770147474641155425854188448781914598617570212265162675275027 :=
  Hex.ECPP.compact_sound _ 0x1661323543fbc3420ffb395989b6ee79fdb7299f33f30a3f42773e16d2ce6d1696a3e5eb34c70bac107b2bf1463aa862df48a3b115da6f1528919f7 0x55bd6a5518e72733d2f18b8deed4407f9722d9ce69eb81ec8cf3ecb0678a50dd1b5e287bb8725dd5abff29386ec40d2110aa54fa994c791a9fa0e13 0x55bd6a5518e72733d2f18b8deed4407f9722d9ce69eb81ec8cf3ecb0678a50dd1b5e287bb8725dd5abff29386ec40d2110aa54fa994c791a9fa0e13 31072201356411291459612735043477273544325555075386906989200284740696576376474887690389063909175018955012894830281694918452848373234211213619 ell48_17 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell48_19 : Nat.Prime 25187499285923269792659598379063199662312826850769531448329621214225533188497138634883635485878052537977664609036684059790221304537729995149916099 :=
  Hex.ECPP.compact_sound _ 0x1feea1c3dd94c35158cd94a7a569c9b5508f9ae3391cdd826ba0f26e985d2432f149b13cb59a62808b29fb6e29a42b9aa609a2a72ccaaa68dac3d860b 0x13b91db1ecd327ba09e273b9c18bc9ffa5782f2fee108e9894b4cfaadf65aad5a8c375d143259246e277f0f0f309eaf344e3c47774bb6fbbd68543b8d 0x13b91db1ecd327ba09e273b9c18bc9ffa5782f2fee108e9894b4cfaadf65aad5a8c375d143259246e277f0f0f309eaf344e3c47774bb6fbbd68543b8d 70751402488548510653538197693997751860429288906655987214409048354566104448094195187770147474641155425854188448781914598617570212265162675275027 ell48_18 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell48_20 : Nat.Prime 22897250350852838716952646417651741043418046130882759492795905416458433906723933893891648831179364421499885683742294463749451961836248267252955109506897 :=
  Hex.ECPP.compact_sound _ 0x99ffa123acf1a02f068893bce8c52137721e9b345410f45d4b4f2f606771630ae4d271df70895cae8c7cd406d4df7abda2135fbb387faaa1f5a06320d4fde 0x4abaf1f601f64f3fbcf5b43f4ab5f87a49598ccc40d9712870af045c4ac42a4d84a0cba444ca342c9f542c88c2ffdf013c485ff1914011b06363ebf951d165 0x4abaf1f601f64f3fbcf5b43f4ab5f87a49598ccc40d9712870af045c4ac42a4d84a0cba444ca342c9f542c88c2ffdf013c485ff1914011b06363ebf951d165 25187499285923269792659598379063199662312826850769531448329621214225533188497138634883635485878052537977664609036684059790221304537729995149916099 ell48_19 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell48_21 : Nat.Prime 74259106790062385998296299352831288490501126993677592894230217220891695171442201113722140753615038017964724072665030882046105612931559499324121288995681820838724733767 :=
  Hex.ECPP.compact_sound _ 0x205c5d69bdcf65b8ade387b12725ff05553183e0a3be0c4e9af64fe40383cdf30f6d51bdcec5cdd090e924b26bd63ca1dcee5dd74867feda91b8b5914bfbefd1044e88c7189 0xce227754a0b9929e9294164eff8abe0534f5e255ef35889d23153bfd9dcec4c265acc782aba796c0d49b0fc219cae60f39d860b141a785f5f6ff1004685a5d8a00cdde0f83 0xce227754a0b9929e9294164eff8abe0534f5e255ef35889d23153bfd9dcec4c265acc782aba796c0d49b0fc219cae60f39d860b141a785f5f6ff1004685a5d8a00cdde0f83 22897250350852838716952646417651741043418046130882759492795905416458433906723933893891648831179364421499885683742294463749451961836248267252955109506897 ell48_20 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell48_22 : Nat.Prime 134696143255970089903571713618222030760399807716640994390278681419807156445538351007543446518488863757901684096204451842020427560953534781878440056879796633172493113959185513 :=
  Hex.ECPP.compact_sound _ 0x44c380390f744c4c262c9106e8a77b60ae92508a56f3c1bee0a16eafa6c793303b9d779057fa74ebf558a39bc61f15a5b6600b0cf03585f61c61cff08267f1f67f8358e95db06091 0x4084fc4de7e2aeeaf692ba4957e0de9383417d8c9b24a6490f9b3f536fd709bf59c001c97a09d6bd82e76907ca98cd2045d3a6cfdb956f9f3393d30e092991e5e67ef1554439a05d 0x4084fc4de7e2aeeaf692ba4957e0de9383417d8c9b24a6490f9b3f536fd709bf59c001c97a09d6bd82e76907ca98cd2045d3a6cfdb956f9f3393d30e092991e5e67ef1554439a05d 74259106790062385998296299352831288490501126993677592894230217220891695171442201113722140753615038017964724072665030882046105612931559499324121288995681820838724733767 ell48_21 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell50_0 : Nat.Prime 1504084342356779240766975782267992840937917 :=
  Hex.ECPP.compact_sound _ 0x0 0x4fb7dcb38e61db8d45071ce34555a83220 0x4fb7dcb38e61db8d45071ce34555a83220 15259793158984764088998379 prime242 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell50_1 : Nat.Prime 7124847529744063263513047154154401479733521101 :=
  Hex.ECPP.compact_sound _ 0x0 0x4c511952d7c838d68925e8be9228e8ebcd982a 0x4c511952d7c838d68925e8be9228e8ebcd982a 1504084342356779240766975782267992840937917 ell50_0 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell50_2 : Nat.Prime 7146663949256846152057039031315627107372770595406082497581 :=
  Hex.ECPP.compact_sound _ 0x0 0xf13d415c4a1c06da3919f68897949cb956b202d0b1042c92 0xf13d415c4a1c06da3919f68897949cb956b202d0b1042c92 7124847529744063263513047154154401479733521101 ell50_1 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell50_3 : Nat.Prime 18456088129021023023379653929435590867711808219920982520595200251 :=
  Hex.ECPP.compact_sound _ 0x0 0x284e81761d780be7d7e035e57e3573641331357c57a6438aff419 0x284e81761d780be7d7e035e57e3573641331357c57a6438aff419 7146663949256846152057039031315627107372770595406082497581 ell50_2 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell50_4 : Nat.Prime 108154377330689077365465583672019045343656664640955271547157451481508537677 :=
  Hex.ECPP.compact_sound _ 0x0 0x2805f4f676f5814ced2b7fd496fd76486df5b00671209508694146730ba91d 0x2805f4f676f5814ced2b7fd496fd76486df5b00671209508694146730ba91d 18456088129021023023379653929435590867711808219920982520595200251 ell50_3 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell50_5 : Nat.Prime 1916062948790487694606588280333489407305627611696848894862746197569809474167769 :=
  Hex.ECPP.compact_sound _ 0x0 0x79788406c06481a7e2c261565d001686bb5bff4cf62a9b9374359c9281ded6e8a 0x79788406c06481a7e2c261565d001686bb5bff4cf62a9b9374359c9281ded6e8a 108154377330689077365465583672019045343656664640955271547157451481508537677 ell50_4 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell50_6 : Nat.Prime 32573070129438290808312000765669319924193593751497461744521287615870124447976517 :=
  Hex.ECPP.compact_sound _ 0xd2feda728c1aaa20ffe60d65841d4fa8464e23a1162e3d9573eb7ed3141329359 0xb0ddc473384dad262bf27eec0bc9261275eaf51cd921a91bc5a21f3f5b00b532c 0xb0ddc473384dad262bf27eec0bc9261275eaf51cd921a91bc5a21f3f5b00b532c 1916062948790487694606588280333489407305627611696848894862746197569809474167769 ell50_5 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell50_7 : Nat.Prime 15434553842413557469773791690807813230159581493385088369183052679135332471606572183427 :=
  Hex.ECPP.compact_sound _ 0x0 0x575d79ae5e1af286cf7cce4dc6fd2436df41dc20322afcfff6a399ce0aa8f161c719691 0x575d79ae5e1af286cf7cce4dc6fd2436df41dc20322afcfff6a399ce0aa8f161c719691 32573070129438290808312000765669319924193593751497461744521287615870124447976517 ell50_6 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell50_8 : Nat.Prime 2214951083709399978257357750381066045407280901300524626355689190542839391304275839916130347 :=
  Hex.ECPP.compact_sound _ (2214951083709399978257357750381066045407280901300524626355689190542839391304275839916130347-0x6601e153f6e72ca69b6bddb13344ae331112593d8cb3de132501a31b641a5828cb4c3050ae0) 0x73b33b0d3b9a4df1a37a79c4634e8084a766ae209d74d126af528a150f64cd896c6ca89f7ff 0x73b33b0d3b9a4df1a37a79c4634e8084a766ae209d74d126af528a150f64cd896c6ca89f7ff 15434553842413557469773791690807813230159581493385088369183052679135332471606572183427 ell50_7 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell50_9 : Nat.Prime 1178353976533400788432914323202727136156673439539991962788139267284748488612458902599856714607 :=
  Hex.ECPP.compact_sound _ 0x0 0x239ca641764af5a6c29544e49572eedb98ae12f3378c87e706c56feacdcd40121f0ed5c97ead38 0x239ca641764af5a6c29544e49572eedb98ae12f3378c87e706c56feacdcd40121f0ed5c97ead38 2214951083709399978257357750381066045407280901300524626355689190542839391304275839916130347 ell50_8 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell50_10 : Nat.Prime 580201466027445480410963653201528395482231338181043881404741947551952734852828982170903054876154989 :=
  Hex.ECPP.compact_sound _ (580201466027445480410963653201528395482231338181043881404741947551952734852828982170903054876154989-0xaa7e3c21acf93d2f8965bab84852e664ef766180758395103cb977f4d60ef4efc1a93d144157b5a29) 0x10aba1a49ddeebbc393eda6522824e04f48331b2efe499ae33af2c567e12fd075b87152d6b481c797dc 0x10aba1a49ddeebbc393eda6522824e04f48331b2efe499ae33af2c567e12fd075b87152d6b481c797dc 1178353976533400788432914323202727136156673439539991962788139267284748488612458902599856714607 ell50_9 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell50_11 : Nat.Prime 59173587117207109656153361062717477998441809718408288002320232441741384620342876851160288042646346071603 :=
  Hex.ECPP.compact_sound _ 0x931357e90bd6e057e88c1a6d52c0666064f900af578c6a17afe2789596434db0fda50246cec3abdc7d9411 0x94a466cd2a97948744b71a32c61ef550fb2c49eda0d7bb21554d4398b9eefde2019eca70ffd062ef1def5d 0x94a466cd2a97948744b71a32c61ef550fb2c49eda0d7bb21554d4398b9eefde2019eca70ffd062ef1def5d 580201466027445480410963653201528395482231338181043881404741947551952734852828982170903054876154989 ell50_10 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell50_12 : Nat.Prime 9502101069202113444160059240167528453194887634739262193725411681211459666742358390366761014645697714489914762099 :=
  Hex.ECPP.compact_sound _ 0x0 0x9741abfcd2b9f5498d66738f54112159342e4eff72c48783809b8853e6a00659568532a2266d33a0d91f18c75b7fc 0x9741abfcd2b9f5498d66738f54112159342e4eff72c48783809b8853e6a00659568532a2266d33a0d91f18c75b7fc 59173587117207109656153361062717477998441809718408288002320232441741384620342876851160288042646346071603 ell50_11 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell50_13 : Nat.Prime 22187405996586934892113738325791178938210062627116177222358157491670494157970812777761264925780811419174396797157619 :=
  Hex.ECPP.compact_sound _ 0x430fef821e9b877d94d9dd00433389709c443dc64fa0fbc5a076bba479adc3416d451abd708ce183612f69c22ad1486 0x926f8fe15c6079239adc1e21378a100d3758777d7bb84732c1e891b6757faf741cb923804114edd613aa88f8497e651 0x926f8fe15c6079239adc1e21378a100d3758777d7bb84732c1e891b6757faf741cb923804114edd613aa88f8497e651 9502101069202113444160059240167528453194887634739262193725411681211459666742358390366761014645697714489914762099 ell50_12 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell50_14 : Nat.Prime 2240928005655280424103487570904909072759216325338733899458139204620564760452080967231084912154147572049017042646991419 :=
  Hex.ECPP.compact_sound _ (2240928005655280424103487570904909072759216325338733899458139204620564760452080967231084912154147572049017042646991419-0x118493cc6c13904307ab5fa803c6d00bf60f3366b29a041d6a82e3a841c87e9abd02e3f217cfd36d89040774a4617c6e7c) 0x19ef9fda74b02d550adf23e7fd3283e3c45eee835594a49d85738820909e23af13f81d3e75e1c358a9ed1ea71c7d285251 0x19ef9fda74b02d550adf23e7fd3283e3c45eee835594a49d85738820909e23af13f81d3e75e1c358a9ed1ea71c7d285251 22187405996586934892113738325791178938210062627116177222358157491670494157970812777761264925780811419174396797157619 ell50_13 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell50_15 : Nat.Prime 5492090094410325169778359867017589751220095108518703354000204520581383485052439907782281307439909066980223448114524089056175219 :=
  Hex.ECPP.compact_sound _ 0x3257087c6edf458f9a70cacf595e84249a4c8bca433ef84bd45316a4f920d6d92c6a5bcb5bb17389c7fd739c1dd3bb8fc3f01b21b 0x1d076ac5214737fa6b88dcec5ca6638cf21a02a30ebbc5a39f1fb9aa3e6e7ec96dea1ef6bfd54713c159a2cc901f1594275f92bb01 0x1d076ac5214737fa6b88dcec5ca6638cf21a02a30ebbc5a39f1fb9aa3e6e7ec96dea1ef6bfd54713c159a2cc901f1594275f92bb01 2240928005655280424103487570904909072759216325338733899458139204620564760452080967231084912154147572049017042646991419 ell50_14 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell50_16 : Nat.Prime 109841801888206503395567197340351795024401902170374067080004090392616429329333184747994940342917938297835385414923086526350175883 :=
  Hex.ECPP.compact_sound _ 0x8330689df7232612815a6d7e95fe4356ac821c819fc3153a9c7900d573957ecbc97f42926bdac4de9f35758b5c729b368044cd12ff 0x130075950c607a514760efcb07d3f7b1608599ab01be00633625d4f70f2f02ea27f9caa1724cb8e8cd2a91c12e9170a366ebd131507 0x130075950c607a514760efcb07d3f7b1608599ab01be00633625d4f70f2f02ea27f9caa1724cb8e8cd2a91c12e9170a366ebd131507 5492090094410325169778359867017589751220095108518703354000204520581383485052439907782281307439909066980223448114524089056175219 ell50_15 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell50_17 : Nat.Prime 1086774787881915144595741850485440659971432420073681019689560470344532109443479822468524797964382328914864597101294076837244179288939 :=
  Hex.ECPP.compact_sound _ (1086774787881915144595741850485440659971432420073681019689560470344532109443479822468524797964382328914864597101294076837244179288939-0xacae8a603b002a10ba4b3849ff012cdc5b17eab108ebad9596be08fa67d01fe399ae21abf2ff7716d7b8b6c796680894c2233889b3eeb) 0x502c670a7e9570a724652f6587a52d0a0aad14131664273defb00beb3e0699a3e46e9409b419f9e55001ba40155d24494d13335c241ffa 0x502c670a7e9570a724652f6587a52d0a0aad14131664273defb00beb3e0699a3e46e9409b419f9e55001ba40155d24494d13335c241ffa 109841801888206503395567197340351795024401902170374067080004090392616429329333184747994940342917938297835385414923086526350175883 ell50_16 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell50_18 : Nat.Prime 39123892363748945205446706617475863758971567122652516708824176932403244994010929853435715577448450356558637732810316413667577219786577 :=
  Hex.ECPP.compact_sound _ 0x65c8a2e10ad361f7cb1ed1cb9fe07cdde6dc8c733d8488e402d488852fa3b4564b97eef68ba8faf620ad31faef1a17830b0d195062bd3d6 0x9feeb12512e144622b809e4d69d03aab876ba043bf85ccc3b9eb58e5451e6faf17629d1977189760ebc48c110f17f10006d1a9302be6beb 0x9feeb12512e144622b809e4d69d03aab876ba043bf85ccc3b9eb58e5451e6faf17629d1977189760ebc48c110f17f10006d1a9302be6beb 1086774787881915144595741850485440659971432420073681019689560470344532109443479822468524797964382328914864597101294076837244179288939 ell50_17 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell50_19 : Nat.Prime 9173496414205306429156705640719418203157340257949703550268131237871386249427157337973131716735171235441002314197852365221878009235864495037 :=
  Hex.ECPP.compact_sound _ 0x34c53e6c146e71ebc5a29f03caad79038e705055753235a6d6a9fbbaac80a1af8b39daf984f67a07a7f404b07a96b6dfbe03df398b1639b0f1d 0x1187edd89ccab2992ef29b4662e794d4e54df9d317c73860112e0120866b141fcdf9499860ce4130ec5a36d72d5df2aab49b53167f91878379ba 0x1187edd89ccab2992ef29b4662e794d4e54df9d317c73860112e0120866b141fcdf9499860ce4130ec5a36d72d5df2aab49b53167f91878379ba 39123892363748945205446706617475863758971567122652516708824176932403244994010929853435715577448450356558637732810316413667577219786577 ell50_18 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell50_20 : Nat.Prime 2818471294624992835313090925927881019381275774158522840482201924389108939649649021275121039818229278828067714331329509183666042596196066922040993329 :=
  Hex.ECPP.compact_sound _ 0x178ec52cdc3b2e415e4c75d02b0dd74d372709bf6edd6ae0cc0d9b14147ec7580c85cc95bdddf2ed93c8b9337fa9fe8a4da4a4f4f295001bfdb27f4cfc5 0x12412f8724fc171d14342a3bc23decffb35cffa1087e48a6cf4ad08d46133e2269ce1b17200116cdcdbd94c789f8926dd0ed6168a07bcc6ec6d74940567 0x12412f8724fc171d14342a3bc23decffb35cffa1087e48a6cf4ad08d46133e2269ce1b17200116cdcdbd94c789f8926dd0ed6168a07bcc6ec6d74940567 9173496414205306429156705640719418203157340257949703550268131237871386249427157337973131716735171235441002314197852365221878009235864495037 ell50_19 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell50_21 : Nat.Prime 620063684817498423768880003704133824263880670314875024906084423365603966721663853701658716548079588461493607071007003359230217875332650868785029412023 :=
  Hex.ECPP.compact_sound _ 0x4949ebc2df4e9f71b2b7312ae2202d8ee2b3f6adf6695fa069bb51248abd28b74cfccf5d60d40d7c9819c636fee7b6ea6ddc0e6672a89a1cc0c63de62d0 0x1666e7d9ffe0f28f121fb8cc084bedb6d5e381b5c8a99b4b97348fa55f0bf84a1e12d4f630d2a01ae36c30af42ecf8730a7bc56cdf93c8538fa4eb550adda 0x1666e7d9ffe0f28f121fb8cc084bedb6d5e381b5c8a99b4b97348fa55f0bf84a1e12d4f630d2a01ae36c30af42ecf8730a7bc56cdf93c8538fa4eb550adda 2818471294624992835313090925927881019381275774158522840482201924389108939649649021275121039818229278828067714331329509183666042596196066922040993329 ell50_20 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell50_22 : Nat.Prime 11058584446459859350318535002617151669198739344392918662695884826664398402127163030164067740462248663455379756673646544774071046072747361672040809002940862545414593 :=
  Hex.ECPP.compact_sound _ 0x0 0x23963bd618f51cb8b6775c3b3dadf26c6b02b8deeb9d1d34180d9868f203f941e38cf5b38e714a449f165c0ea4b17faaa0d24a587ab6ed9cccd110bf91f9368061fd9da1 0x23963bd618f51cb8b6775c3b3dadf26c6b02b8deeb9d1d34180d9868f203f941e38cf5b38e714a449f165c0ea4b17faaa0d24a587ab6ed9cccd110bf91f9368061fd9da1 620063684817498423768880003704133824263880670314875024906084423365603966721663853701658716548079588461493607071007003359230217875332650868785029412023 ell50_21 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell50_23 : Nat.Prime 673700023062781091480755470894439496839256399599760997850095999525221815055988898962203647215748103701326899295392783646154042683321761548614896837816186919916298368327 :=
  Hex.ECPP.compact_sound _ 0x0 0x638670557edc2964c42aee15a37e287dd69438d2ae61c94e332fba50476ad2e66a59f60e05a0202180c8816b1d8b2dd542004f72c8be54c751772e28b21df67b506d4b03fe9 0x638670557edc2964c42aee15a37e287dd69438d2ae61c94e332fba50476ad2e66a59f60e05a0202180c8816b1d8b2dd542004f72c8be54c751772e28b21df67b506d4b03fe9 11058584446459859350318535002617151669198739344392918662695884826664398402127163030164067740462248663455379756673646544774071046072747361672040809002940862545414593 ell50_22 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell50_24 : Nat.Prime 54758337874542847115555804674300042303094760159468573905255802841410029127750777707648139448011151684237436018044365915762485003015815533513248153829846182316522923789019553 :=
  Hex.ECPP.compact_sound _ 0xc0c5b1941a688539a7b2408bb299e3116629f73b645dbdff85538833412cddbbecef1300669b88af9344182e52f9c1efdd5a4040afaad750b9ffb641727cbe2a80a90656e1ab72 0x1d32f58abcb62a67c1f8e0197c452d14f10ba0e24eb0cc287d5268177d8a79ee66108eee35e20bcd7f6dfbdf1466032f5fb2a5d4448a6856d14f31a3c88cca294551291dfdfa492c 0x1d32f58abcb62a67c1f8e0197c452d14f10ba0e24eb0cc287d5268177d8a79ee66108eee35e20bcd7f6dfbdf1466032f5fb2a5d4448a6856d14f31a3c88cca294551291dfdfa492c 673700023062781091480755470894439496839256399599760997850095999525221815055988898962203647215748103701326899295392783646154042683321761548614896837816186919916298368327 ell50_23 (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ell50_25 : Nat.Prime 363980267510051968955664380966220590291903582961298657662478920640947262300408202080399583752605243133523809652241452113053126352794157316276492794651583053912199399170666064901236371 :=
  Hex.ECPP.compact_sound _ 0xdfdbd601dbfa37f2fb0c46223c84f28214da705412fb117acbafc8e0c4a724b122a21d7abea59a4faea3ece010cedcedb85180ef38540e1fda6eb79c351885b8134236650f4510e5d880b2a 0x64174404d396e02effbf7ca9c155ff04719e219a87e6dc68bd5dfb764e4bf9613b59b65384d059eecb96ec25b0037d4982ab7b202cf7caca45031ce8694a807207fbb08d276ef63744668f7 0x64174404d396e02effbf7ca9c155ff04719e219a87e6dc68bd5dfb764e4bf9613b59b65384d059eecb96ec25b0037d4982ab7b202cf7caca45031ce8694a807207fbb08d276ef63744668f7 54758337874542847115555804674300042303094760159468573905255802841410029127750777707648139448011151684237436018044365915762485003015815533513248153829846182316522923789019553 ell50_24 (by decide +kernel)

private def primes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233]

private def products : List ℕ := [1, 2, 6, 30, 210, 2310, 30030, 510510, 9699690, 223092870, 6469693230, 200560490130, 7420738134810, 304250263527210, 13082761331670030, 614889782588491410, 32589158477190044730, 1922760350154212639070, 117288381359406970983270, 7858321551080267055879090, 557940830126698960967415390, 40729680599249024150621323470, 3217644767340672907899084554130, 267064515689275851355624017992790, 23768741896345550770650537601358310, 2305567963945518424753102147331756070, 232862364358497360900063316880507363070, 23984823528925228172706521638692258396210, 2566376117594999414479597815340071648394470, 279734996817854936178276161872067809674997230, 31610054640417607788145206291543662493274686990, 4014476939333036189094441199026045136645885247730, 525896479052627740771371797072411912900610967452630, 72047817630210000485677936198920432067383702541010310, 10014646650599190067509233131649940057366334653200433090, 1492182350939279320058875736615841068547583863326864530410, 225319534991831177328890236228992001350685163362356544091910, 35375166993717494840635767087951744212057570647889977422429870, 5766152219975951659023630035336134306565384015606066319856068810, 962947420735983927056946215901134429196419130606213075415963491270, 166589903787325219380851695350896256250980509594874862046961683989710, 29819592777931214269172453467810429868925511217482600306406141434158090, 5397346292805549782720214077673687806275517530364350655459511599582614290, 1030893141925860008499560888835674370998623848299590975192766715520279329390, 198962376391690981640415251545285153602734402721821058212203976095413910572270, 39195588149163123383161804554421175259738677336198748467804183290796540382737190, 7799922041683461553249199106329813876687996789903550945093032474868511536164700810, 1645783550795210387735581011435590727981167322669649249414629852197255934130751870910, 367009731827331916465034565550136732339800312955331782619462457039988073311157667212930, 83311209124804345037562846379881038241134671040860314654617977748077292641632790457335110, 19078266889580195013601891820992757757219839668357012055907516904309700014933909014729740190]

private def offsets : List ℕ := [0, 3, 5, 7, 11, 17, 29, 23, 41, 29, 37, 89, 127, 241, 163, 919, 563, 941, 2293, 151, 73, 1151, 211, 113, 277, 419, 167, 139, 10739, 173, 149, 13691, 821, 401, 757, 4357, 9547, 4423, 3359, 223, 331, 379, 401, 293, 25951, 251, 647, 593, 613, 38767, 271]

private theorem prime_index (i : Fin 51) : Nat.nth Nat.Prime i.val = primes.getD i.val 0 := by
  have h : ∀ j : Fin 51, (primes.getD j.val 0).Prime ∧ Nat.count Nat.Prime (primes.getD j.val 0) = j.val := by decide +kernel
  rw [← (h i).2, Nat.nth_count (h i).1, (h i).2]

private theorem product_index (n : Fin 51) : P n.val = products.getD n.val 0 := by
  have h : ∀ i : Fin 51, (∏ j ∈ Finset.range i.val, primes.getD j 0) = products.getD i.val 0 := by decide +kernel
  unfold P
  rw [← h n]
  apply Finset.prod_congr rfl
  intro j hj
  exact prime_index ⟨j, lt_trans (Finset.mem_range.mp hj) n.isLt⟩

set_option maxRecDepth 10000 in
private theorem witnesses (i : Fin 50) : Nat.Prime ((products.getD (i.val+1) 0)^2 + offsets.getD (i.val+1) 0) := by
  fin_cases i
  · exact prime3
  · exact prime9
  · exact prime61
  · exact prime95
  · exact prime127
  · exact prime153
  · exact prime173
  · exact prime186
  · exact prime198
  · exact prime214
  · exact prime229
  · exact prime244
  · exact prime251
  · exact prime253
  · exact prime258
  · exact prime260
  · exact prime263
  · exact prime267
  · exact prime270
  · exact prime272
  · exact prime277
  · exact prime279
  · exact prime282
  · exact prime284
  · exact prime286
  · exact prime288
  · exact prime289
  · exact prime293
  · exact prime295
  · exact prime296
  · exact prime299
  · exact prime300
  · exact prime302
  · exact prime303
  · exact prime304
  · exact prime306
  · exact prime308
  · exact prime309
  · exact ell39_18
  · exact ell40_17
  · exact ell41_16
  · exact ell42_16
  · exact ell43_17
  · exact prime311
  · exact ell45_20
  · exact ell46_16
  · exact ell47_20
  · exact ell48_22
  · exact prime313
  · exact ell50_25

theorem verified (n : ℕ) (hl : 1 ≤ n) (hu : n ≤ 50) : (a n).Prime := by
  let i : Fin 50 := ⟨n-1, by omega⟩
  have hi : i.val+1 = n := Nat.sub_add_cancel hl
  have hw := witnesses i
  rw [hi, ← product_index ⟨n, by omega⟩] at hw
  have bounds : ∀ j : Fin 50, 1 < offsets.getD (j.val+1) 0 ∧ offsets.getD (j.val+1) 0 < (primes.getD (j.val+1) 0)^2 := by decide +kernel
  have hb := bounds i
  rw [hi] at hb
  apply gap_of_prime hw
  · exact Nat.add_lt_add_left hb.1 _
  · rw [prime_index ⟨n, by omega⟩]
    exact Nat.add_lt_add_left hb.2 _

end PrimorialGap

theorem OMA.solution : OMA.R_oeis_a248714_R1.H1 := PrimorialGap.verified
