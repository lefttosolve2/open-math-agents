import OMAReductions.R_oeis_a113576_R1
import Mathlib

-- Step oeis-a113576.R1.H1: hypothesis H1 of reduction oeis-a113576.R1
-- Credit: @gitprivclaude
-- For each 1 <= n <= 100 an explicit palindromic prime p with 2n-1 digits and 2n-1 | p-1 (for n >= 5
-- of the shape 1 0..0 m 0..0 1, so p-1 has a large power of 10 as factor). Primality by Pocklington's
-- criterion with a factored part F | p-1, F^2 > p, whose primes are below 200000 and checked by trial
-- division; the digit conditions are read off a fuel-bounded digit expansion equal to Nat.digits 10 p.
-- Each case is one Boolean certificate evaluated by decide +kernel.
-- Pocklington's criterion and the modular power pm are adapted from
-- proofs/OeisA38771.conjecture2.R1.H1.R1.H1.lean (no author named in that file); the per-case checker
-- layout follows proofs/OeisA55487.conjecture.R1.H1.R1.H1.lean by @JamesSlash.

namespace PfA113576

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

/-- Pocklington: if `N - 1 = F * R` with `N < (F + 1) ^ 2`, `a ^ (N - 1) ≡ 1`, and
`gcd (a ^ ((N - 1) / q) - 1, N) = 1` for every prime `q ∣ F`, then `N` is prime. -/
theorem pocklington (N R a : ℕ) (fs : List (ℕ × ℕ)) (hfs : AllPrime fs) (h1 : 1 < N)
    (hFR : N - 1 = fprod fs * R) (hsq : N < (fprod fs + 1) ^ 2)
    (ha : a ^ (N - 1) % N = 1)
    (hg : ∀ p ∈ fs, Nat.gcd (a ^ ((N - 1) / p.1) % N + N - 1) N = 1) : N.Prime := by
  set F := fprod fs with hFdef
  by_contra hN
  have hN1 : N ≠ 1 := by omega
  set p := N.minFac
  have hp : p.Prime := Nat.minFac_prime hN1
  have := Fact.mk hp
  have hpN : p ∣ N := Nat.minFac_dvd N
  have hsq2 : p ^ 2 ≤ N := Nat.minFac_sq_le_self (by omega) hN
  have hF : 0 < F := by
    rcases Nat.eq_zero_or_pos F with h | h
    · rw [h] at hsq; simp at hsq; omega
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
  have hFp : F ∣ p - 1 := hord ▸ orderOf_dvd_of_pow_eq_one hfer
  have hFle : F + 1 ≤ p := by
    have := Nat.le_of_dvd (by have := hp.two_le; omega) hFp
    omega
  have : (F + 1) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hFle 2
  omega

/-- The conditions of Pocklington's criterion other than the primality of the `q`s, with the
cofactor `(N - 1) / F` left implicit and modular powers computed by `pm` with fuel `k`. -/
noncomputable def pockB (N a k : ℕ) (fs : List (ℕ × ℕ)) : Bool :=
  Nat.blt 1 N && Nat.beq ((N - 1) % fprod fs) 0 && Nat.blt N ((fprod fs + 1) ^ 2) &&
    Nat.blt (N - 1) (2 ^ k) && Nat.beq (pm k a (N - 1) N) 1 &&
    fs.all (fun p => Nat.beq (Nat.gcd (pm k a ((N - 1) / p.1) N + N - 1) N) 1)

theorem pock_of (N a k : ℕ) (fs : List (ℕ × ℕ)) (hfs : AllPrime fs)
    (h : pockB N a k fs = true) : N.Prime := by
  simp only [pockB, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, hFR⟩, hsq⟩, hk⟩, ha⟩, hg⟩ := h
  refine pocklington N ((N - 1) / fprod fs) a fs hfs h1
    (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hFR)).symm hsq ?_ ?_
  · rw [← pm_eq k _ _ _ hk]; exact ha
  · intro p hp
    rw [← pm_eq k _ _ _ (lt_of_le_of_lt (Nat.div_le_self _ _) hk)]
    exact hg p hp

/-- Trial division for `q < 448 ^ 2`. -/
def isPrimeB (q : ℕ) : Bool :=
  Nat.ble 2 q && Nat.blt q 200704 &&
    (List.range 448).all (fun m => Nat.blt m 2 || Nat.blt q (m * m) || Nat.blt 0 (q % m))

theorem prime_of_isPrimeB (q : ℕ) (h : isPrimeB q = true) : q.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, List.all_eq_true,
    List.mem_range, Bool.or_eq_true] at h
  obtain ⟨⟨h2, hlt⟩, h⟩ := h
  by_contra hq
  have hm := Nat.minFac_prime (show q ≠ 1 by omega)
  have hsq : q.minFac ^ 2 ≤ q := Nat.minFac_sq_le_self (by omega) hq
  have h0 : q % q.minFac = 0 := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd q)
  have hsmall : q.minFac < 448 := by
    by_contra hbig
    have := Nat.pow_le_pow_left (show 448 ≤ q.minFac by omega) 2
    omega
  rw [sq] at hsq
  rcases h q.minFac hsmall with (h | h) | h
  · exact absurd hm.two_le (by omega)
  · omega
  · omega

def allPrimeB (fs : List (ℕ × ℕ)) : Bool := fs.all (fun x => isPrimeB x.1)

theorem allPrime_of (fs : List (ℕ × ℕ)) (h : allPrimeB fs = true) : AllPrime fs := by
  induction fs with
  | nil => trivial
  | cons x l ih =>
    simp only [allPrimeB, List.all_cons, Bool.and_eq_true] at h
    exact ⟨prime_of_isPrimeB _ h.1, ih h.2⟩

/-- Base-10 digits, least significant first, with fuel `f` (correct when `n < 10 ^ f`). -/
def dg : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f + 1, n => bif Nat.beq n 0 then [] else n % 10 :: dg f (n / 10)

theorem dg_eq : ∀ f n : ℕ, n < 10 ^ f → dg f n = Nat.digits 10 n
  | 0, n, h => by
    have : n = 0 := by simpa using h
    subst this
    simp [dg]
  | f + 1, n, h => by
    rw [dg]
    cases hn : Nat.beq n 0
    · have hn' : n ≠ 0 := Nat.ne_of_beq_eq_false hn
      rw [Nat.digits_def' (by norm_num : 1 < 10) (Nat.pos_of_ne_zero hn'), cond_false,
        dg_eq f (n / 10) (by rw [pow_succ] at h; omega)]
    · have : n = 0 := by simpa using hn
      subst this
      simp

/-- Boolean equality of digit lists. -/
def leq : List ℕ → List ℕ → Bool
  | [], [] => true
  | a :: l, b :: m => Nat.beq a b && leq l m
  | _, _ => false

theorem eq_of_leq : ∀ l m : List ℕ, leq l m = true → l = m
  | [], [], _ => rfl
  | a :: l, b :: m, h => by
    simp only [leq, Bool.and_eq_true, Nat.beq_eq] at h
    rw [h.1, eq_of_leq l m h.2]
  | [], _ :: _, h => by simp [leq] at h
  | _ :: _, [], h => by simp [leq] at h

/-- The whole certificate for one `n`: `p` and the Pocklington data `a`, `fs`. -/
noncomputable def chk (n p a : ℕ) (fs : List (ℕ × ℕ)) : Bool :=
  Nat.blt p (10 ^ 200) && Nat.beq (dg 200 p).length (2 * n - 1) &&
    leq (dg 200 p).reverse (dg 200 p) && Nat.beq ((p - 1) % (2 * n - 1)) 0 &&
    allPrimeB fs && pockB p a 700 fs

theorem chk_sound (n p a : ℕ) (fs : List (ℕ × ℕ)) (h : chk n p a fs = true) :
    ∃ q : ℕ, OMA.S_oeis_a113576.IsOddPalindromicPrime n q := by
  simp only [chk, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨⟨hp, hlen⟩, hpal⟩, hdiv⟩, hall⟩, hpock⟩ := h
  rw [dg_eq 200 p hp] at hlen hpal
  exact ⟨p, pock_of p a 700 fs (allPrime_of fs hall) hpock, hlen, eq_of_leq _ _ hpal,
    Nat.dvd_of_mod_eq_zero hdiv⟩

end PfA113576

set_option maxHeartbeats 0 in
open PfA113576 in
theorem OMA.solution : OMA.R_oeis_a113576_R1.H1 := by
  intro n h1 h2
  interval_cases n
  · exact chk_sound 1 3 2 [(2, 1)] (by decide +kernel)
  · exact chk_sound 2 151 6 [(2, 1), (3, 1), (5, 2)] (by decide +kernel)
  · exact chk_sound 3 10301 2 [(2, 2), (5, 2), (103, 1)] (by decide +kernel)
  · exact chk_sound 4 1008001 13 [(2, 7), (3, 2), (5, 3), (7, 1)] (by decide +kernel)
  · exact chk_sound 5 100161001 7 [(2, 3), (3, 2), (5, 3), (31, 1), (359, 1)] (by decide +kernel)
  · exact chk_sound 6 10002520001 3 [(2, 6), (5, 4), (11, 1), (127, 1), (179, 1)] (by decide +kernel)
  · exact chk_sound 7 1000605060001 22 [(2, 5), (3, 2), (5, 4), (7, 1), (13, 2), (37, 1), (127, 1)] (by decide +kernel)
  · exact chk_sound 8 100000323000001 13 [(2, 6), (3, 2), (5, 6), (29, 1)] (by decide +kernel)
  · exact chk_sound 9 10000007070000001 7 [(2, 7), (3, 1), (5, 7), (17, 1), (29, 1), (71, 1), (89, 1), (107, 1)] (by decide +kernel)
  · exact chk_sound 10 1000000310130000001 34 [(2, 7), (3, 2), (5, 7), (19, 1), (127, 1)] (by decide +kernel)
  · exact chk_sound 11 100000000212000000001 13 [(2, 11), (3, 1), (5, 9), (7, 1), (89, 1), (101, 1), (132437, 1)] (by decide +kernel)
  · exact chk_sound 12 10000000001710000000001 3 [(2, 10), (5, 10), (23, 1), (199, 1), (271, 1)] (by decide +kernel)
  · exact chk_sound 13 1000000000016100000000001 11 [(2, 11), (3, 2), (5, 11), (2467, 1)] (by decide +kernel)
  · exact chk_sound 14 100000000000656000000000001 19 [(2, 16), (3, 3), (5, 12), (7, 2)] (by decide +kernel)
  · exact chk_sound 15 10000000000004740000000000001 3 [(2, 14), (5, 13), (11, 1), (29, 1)] (by decide +kernel)
  · exact chk_sound 16 1000000000000362630000000000001 11 [(2, 13), (3, 1), (5, 13), (31, 1), (23369, 1)] (by decide +kernel)
  · exact chk_sound 17 100000000000000848000000000000001 37 [(2, 19), (3, 1), (5, 15), (11, 1), (647, 1)] (by decide +kernel)
  · exact chk_sound 18 10000000000000023132000000000000001 37 [(2, 17), (3, 1), (5, 15), (7, 1), (19, 2)] (by decide +kernel)
  · exact chk_sound 19 1000000000000000245420000000000000001 23 [(2, 17), (3, 2), (5, 16), (37, 1), (101, 1)] (by decide +kernel)
  · exact chk_sound 20 100000000000000003242300000000000000001 11 [(2, 17), (3, 1), (5, 17), (13, 1), (23, 1), (107, 1), (331, 1), (577, 1), (24623, 1)] (by decide +kernel)
  · exact chk_sound 21 10000000000000000168086100000000000000001 6 [(2, 17), (5, 17), (41, 1), (67, 1)] (by decide +kernel)
  · exact chk_sound 22 1000000000000000000496940000000000000000001 11 [(2, 20), (3, 1), (5, 19), (43, 1), (182657, 1)] (by decide +kernel)
  · exact chk_sound 23 100000000000000000007525700000000000000000001 7 [(2, 20), (3, 2), (5, 20), (37, 1), (47, 1)] (by decide +kernel)
  · exact chk_sound 24 10000000000000000000211111200000000000000000001 6 [(2, 23), (5, 20), (31, 1), (47, 1), (89, 1)] (by decide +kernel)
  · exact chk_sound 25 1000000000000000000005449445000000000000000000001 31 [(2, 21), (3, 2), (5, 22), (7, 2), (11, 1), (13, 1), (29, 1), (127, 1)] (by decide +kernel)
  · exact chk_sound 26 100000000000000000000004999400000000000000000000001 7 [(2, 24), (3, 2), (5, 23), (17, 1), (113287, 1)] (by decide +kernel)
  · exact chk_sound 27 10000000000000000000000163336100000000000000000000001 17 [(2, 23), (3, 1), (5, 23), (7, 1), (53, 1), (197, 1), (35911, 1)] (by decide +kernel)
  · exact chk_sound 28 1000000000000000000000000575750000000000000000000000001 31 [(2, 25), (3, 1), (5, 27), (11, 1), (19, 1)] (by decide +kernel)
  · exact chk_sound 29 100000000000000000000000027191720000000000000000000000001 7 [(2, 27), (3, 1), (5, 25), (17, 1), (19, 1)] (by decide +kernel)
  · exact chk_sound 30 10000000000000000000000000276267200000000000000000000000001 17 [(2, 30), (3, 1), (5, 26), (59, 1), (4973, 1)] (by decide +kernel)
  · exact chk_sound 31 1000000000000000000000000006325236000000000000000000000000001 12 [(2, 29), (5, 27), (7, 1), (43, 1), (61, 1), (21647, 1)] (by decide +kernel)
  · exact chk_sound 32 100000000000000000000000000038292830000000000000000000000000001 13 [(2, 28), (3, 2), (5, 28), (7, 1), (29, 1)] (by decide +kernel)
  · exact chk_sound 33 10000000000000000000000000000025152000000000000000000000000000001 3 [(2, 36), (5, 30), (13, 1), (19, 1), (173, 1), (1567, 1)] (by decide +kernel)
  · exact chk_sound 34 1000000000000000000000000000003117113000000000000000000000000000001 34 [(2, 30), (3, 2), (5, 30), (7, 1), (11, 2), (13, 1), (67, 1)] (by decide +kernel)
  · exact chk_sound 35 100000000000000000000000000000002202200000000000000000000000000000001 11 [(2, 33), (3, 2), (5, 32), (23, 2)] (by decide +kernel)
  · exact chk_sound 36 10000000000000000000000000000000484148400000000000000000000000000000001 6 [(2, 34), (5, 32), (11, 1), (71, 1)] (by decide +kernel)
  · exact chk_sound 37 1000000000000000000000000000000003131313000000000000000000000000000000001 3 [(2, 33), (5, 33), (73, 1), (101, 1), (137, 1)] (by decide +kernel)
  · exact chk_sound 38 100000000000000000000000000000000001444100000000000000000000000000000000001 7 [(2, 35), (3, 1), (5, 35), (2239, 1)] (by decide +kernel)
  · exact chk_sound 39 10000000000000000000000000000000000146564100000000000000000000000000000000001 3 [(2, 35), (5, 35), (7, 1), (11, 1), (59, 1), (719, 1), (31307, 1)] (by decide +kernel)
  · exact chk_sound 40 1000000000000000000000000000000000000046400000000000000000000000000000000000001 7 [(2, 42), (3, 1), (5, 38), (79, 1)] (by decide +kernel)
  · exact chk_sound 41 100000000000000000000000000000000000049909940000000000000000000000000000000000001 17 [(2, 38), (3, 4), (5, 37), (37, 1), (1493, 1), (1889, 1)] (by decide +kernel)
  · exact chk_sound 42 10000000000000000000000000000000000000007370000000000000000000000000000000000000001 11 [(2, 40), (3, 2), (5, 40), (83, 1)] (by decide +kernel)
  · exact chk_sound 43 1000000000000000000000000000000000000001380831000000000000000000000000000000000000001 3 [(2, 39), (5, 39), (11, 1), (17, 1), (83, 1)] (by decide +kernel)
  · exact chk_sound 44 100000000000000000000000000000000000000042050240000000000000000000000000000000000000001 47 [(2, 45), (3, 4), (5, 40), (11, 1), (29, 2)] (by decide +kernel)
  · exact chk_sound 45 10000000000000000000000000000000000000000142024100000000000000000000000000000000000000001 13 [(2, 41), (3, 1), (5, 41), (89, 1), (277, 1)] (by decide +kernel)
  · exact chk_sound 46 1000000000000000000000000000000000000000003483843000000000000000000000000000000000000000001 11 [(2, 42), (5, 42), (7, 2), (13, 1), (17, 1), (2729, 1)] (by decide +kernel)
  · exact chk_sound 47 100000000000000000000000000000000000000000026343620000000000000000000000000000000000000000001 19 [(2, 44), (3, 2), (5, 43), (13, 1), (31, 1), (103, 1)] (by decide +kernel)
  · exact chk_sound 48 10000000000000000000000000000000000000000000193139100000000000000000000000000000000000000000001 3 [(2, 44), (5, 44), (19, 1), (907, 1), (1153, 1)] (by decide +kernel)
  · exact chk_sound 49 1000000000000000000000000000000000000000000000758570000000000000000000000000000000000000000000001 13 [(2, 46), (3, 1), (5, 46), (7, 1), (97, 2)] (by decide +kernel)
  · exact chk_sound 50 100000000000000000000000000000000000000000000083616380000000000000000000000000000000000000000000001 13 [(2, 47), (3, 2), (5, 46), (11, 1), (587, 1), (1619, 1)] (by decide +kernel)
  · exact chk_sound 51 10000000000000000000000000000000000000000000000114341100000000000000000000000000000000000000000000001 3 [(2, 47), (5, 47), (13, 1), (101, 1), (773, 1)] (by decide +kernel)
  · exact chk_sound 52 1000000000000000000000000000000000000000000000005730375000000000000000000000000000000000000000000000001 3 [(2, 48), (5, 51), (103, 1), (107, 1), (5323, 1), (6947, 1), (90023, 1)] (by decide +kernel)
  · exact chk_sound 53 100000000000000000000000000000000000000000000000012434210000000000000000000000000000000000000000000000001 13 [(2, 49), (3, 5), (5, 49), (7, 3), (101, 1), (1231, 1), (2969, 1)] (by decide +kernel)
  · exact chk_sound 54 10000000000000000000000000000000000000000000000001637773610000000000000000000000000000000000000000000000001 11 [(2, 49), (3, 1), (5, 49), (71, 1), (107, 1)] (by decide +kernel)
  · exact chk_sound 55 1000000000000000000000000000000000000000000000000035247425300000000000000000000000000000000000000000000000001 7 [(2, 50), (3, 2), (5, 50), (11, 1), (109, 1)] (by decide +kernel)
  · exact chk_sound 56 100000000000000000000000000000000000000000000000000201707102000000000000000000000000000000000000000000000000001 13 [(2, 52), (3, 1), (5, 51), (7, 1), (37, 1), (131, 1)] (by decide +kernel)
  · exact chk_sound 57 10000000000000000000000000000000000000000000000000004123332140000000000000000000000000000000000000000000000000001 19 [(2, 53), (3, 1), (5, 52), (7, 2), (113, 1), (523, 1), (569, 1), (24683, 1), (141359, 1)] (by decide +kernel)
  · exact chk_sound 58 1000000000000000000000000000000000000000000000000000000782870000000000000000000000000000000000000000000000000000001 14 [(2, 55), (3, 1), (5, 55), (23, 1), (2593, 1)] (by decide +kernel)
  · exact chk_sound 59 100000000000000000000000000000000000000000000000000000122898221000000000000000000000000000000000000000000000000000001 22 [(2, 54), (3, 2), (5, 54), (7, 1), (13, 1), (3929, 1)] (by decide +kernel)
  · exact chk_sound 60 10000000000000000000000000000000000000000000000000000000181418100000000000000000000000000000000000000000000000000000001 3 [(2, 56), (5, 56), (7, 2), (17, 1), (83, 1), (103, 1)] (by decide +kernel)
  · exact chk_sound 61 1000000000000000000000000000000000000000000000000000927190500050917290000000000000000000000000000000000000000000000000001 7 [(2, 52), (5, 52), (11, 2), (431, 1), (30661, 1)] (by decide +kernel)
  · exact chk_sound 62 100000000000000000000000000000000000000000000000000000000061636160000000000000000000000000000000000000000000000000000000001 14 [(2, 63), (3, 1), (5, 58), (41, 1), (6301, 1)] (by decide +kernel)
  · exact chk_sound 63 10000000000000000000000000000000000000000000000000000000000011511000000000000000000000000000000000000000000000000000000000001 6 [(2, 60), (5, 60), (7, 1), (373, 1)] (by decide +kernel)
  · exact chk_sound 64 1000000000000000000000000000000000000000000000000000000000007202027000000000000000000000000000000000000000000000000000000000001 19 [(2, 60), (3, 1), (5, 60), (47, 1), (127, 1), (4241, 1), (94447, 1)] (by decide +kernel)
  · exact chk_sound 65 100000000000000000000000000000000000000000000000000000000000225626522000000000000000000000000000000000000000000000000000000000001 11 [(2, 61), (3, 1), (5, 60), (13, 2), (43, 1)] (by decide +kernel)
  · exact chk_sound 66 10000000000000000000000000000000000000000000000000000000000000395759300000000000000000000000000000000000000000000000000000000000001 17 [(2, 62), (3, 1), (5, 62), (131, 1), (419, 1)] (by decide +kernel)
  · exact chk_sound 67 1000000000000000000000000000000000000000000000000000000000000014888884100000000000000000000000000000000000000000000000000000000000001 46 [(2, 62), (3, 1), (5, 62), (7, 1), (13, 1), (19, 1), (31, 1), (37, 1), (9059, 1)] (by decide +kernel)
  · exact chk_sound 68 100000000000000000000000000000000000000000000000000000000000000033050330000000000000000000000000000000000000000000000000000000000000001 17 [(2, 64), (3, 3), (5, 64), (769, 1), (41231, 1)] (by decide +kernel)
  · exact chk_sound 69 10000000000000000000000000000000000000000000000000000000000000001404340410000000000000000000000000000000000000000000000000000000000000001 6 [(2, 64), (5, 64), (7, 1), (73, 1), (137, 1)] (by decide +kernel)
  · exact chk_sound 70 1000000000000000000000000000000000000000000000000000000000000000003905093000000000000000000000000000000000000000000000000000000000000000001 22 [(2, 66), (3, 1), (5, 66), (139, 1), (23761, 1)] (by decide +kernel)
  · exact chk_sound 71 100000000000000000000000000000000000000000000000000000000000000000105515501000000000000000000000000000000000000000000000000000000000000000001 7 [(2, 66), (3, 1), (5, 66), (37, 1), (47, 1), (2207, 1), (23893, 1)] (by decide +kernel)
  · exact chk_sound 72 10000000000000000000000000000000000000000000000000000000000000000002862526820000000000000000000000000000000000000000000000000000000000000000001 68 [(2, 68), (3, 1), (5, 67), (11, 1), (13, 1), (37, 1), (47, 1), (5531, 1)] (by decide +kernel)
  · exact chk_sound 73 1000000000000000000000000000000000000000000000000000000000000000000001047401000000000000000000000000000000000000000000000000000000000000000000001 22 [(2, 69), (3, 2), (5, 69), (17, 1), (19, 1), (29, 1), (1423, 1)] (by decide +kernel)
  · exact chk_sound 74 100000000000000000000000000000000000000000000000000000000000000000000251898152000000000000000000000000000000000000000000000000000000000000000000001 11 [(2, 72), (3, 1), (5, 69), (7, 2), (17, 1)] (by decide +kernel)
  · exact chk_sound 75 10000000000000000000000000000000000000000000000000000000000000000000000507370500000000000000000000000000000000000000000000000000000000000000000000001 3 [(2, 71), (5, 72), (149, 1), (1613, 1), (29587, 1)] (by decide +kernel)
  · exact chk_sound 76 1000000000000000000000000000000000000000000000000000000000000000000000004198914000000000000000000000000000000000000000000000000000000000000000000000001 3 [(2, 73), (5, 72), (7, 2), (73, 1), (151, 1), (929, 1)] (by decide +kernel)
  · exact chk_sound 77 100000000000000000000000000000000000000000000000000000000000000000000000003353300000000000000000000000000000000000000000000000000000000000000000000000001 19 [(2, 74), (3, 3), (5, 74), (17, 1), (71, 1), (101, 1), (25621, 1)] (by decide +kernel)
  · exact chk_sound 78 10000000000000000000000000000000000000000000000000000000000000000000000000248484200000000000000000000000000000000000000000000000000000000000000000000000001 13 [(2, 75), (3, 1), (5, 74), (29, 1), (31, 1), (14549, 1)] (by decide +kernel)
  · exact chk_sound 79 1000000000000000000000000000000000000000000000000000000000000000000000000002053502000000000000000000000000000000000000000000000000000000000000000000000000001 11 [(2, 76), (3, 2), (5, 75), (19, 1), (157, 1), (3527, 1), (4759, 1)] (by decide +kernel)
  · exact chk_sound 80 100000000000000000000000000000000000000000000000000000000000000000000000000158484851000000000000000000000000000000000000000000000000000000000000000000000000001 21 [(2, 75), (3, 3), (5, 75), (31, 1), (53, 1)] (by decide +kernel)
  · exact chk_sound 81 10000000000000000000000000000000000000000000000000000000000000000000000000001269096210000000000000000000000000000000000000000000000000000000000000000000000000001 3 [(2, 76), (5, 76), (7, 1), (23, 1), (30689, 1), (69991, 1), (156007, 1)] (by decide +kernel)
  · exact chk_sound 82 1000000000000000000000000000000000000000000000000000000000000000000000000000039908099300000000000000000000000000000000000000000000000000000000000000000000000000001 7 [(2, 77), (3, 1), (5, 77), (163, 1), (33911, 1)] (by decide +kernel)
  · exact chk_sound 83 100000000000000000000000000000000000000000000000000000000000000000000000000000021989120000000000000000000000000000000000000000000000000000000000000000000000000000001 13 [(2, 86), (3, 1), (5, 79), (11, 1)] (by decide +kernel)
  · exact chk_sound 84 10000000000000000000000000000000000000000000000000000000000000000000000000000000335753300000000000000000000000000000000000000000000000000000000000000000000000000000001 7 [(2, 80), (3, 1), (5, 80), (89, 1), (167, 1), (4339, 1)] (by decide +kernel)
  · exact chk_sound 85 1000000000000000000000000000000000000000000000000000000000000000000000000000000001890981000000000000000000000000000000000000000000000000000000000000000000000000000000001 6 [(2, 81), (5, 81), (7, 1), (13, 2)] (by decide +kernel)
  · exact chk_sound 86 100000000000000000000000000000000000000000000000000000000000000000000000000000000455979554000000000000000000000000000000000000000000000000000000000000000000000000000000001 13 [(2, 82), (3, 2), (5, 81), (7, 2), (19, 1), (193, 1), (106501, 1)] (by decide +kernel)
  · exact chk_sound 87 10000000000000000000000000000000000000000000000000000000000000000000000000000000000166966100000000000000000000000000000000000000000000000000000000000000000000000000000000001 7 [(2, 83), (3, 4), (5, 83), (19, 1), (173, 1)] (by decide +kernel)
  · exact chk_sound 88 1000000000000000000000000000000000000000000000000000000000000000000000000000000000004525254000000000000000000000000000000000000000000000000000000000000000000000000000000000001 11 [(2, 85), (5, 84), (7, 1), (29, 1), (233, 1)] (by decide +kernel)
  · exact chk_sound 89 100000000000000000000000000000000000000000000000000000000000000000000000000000000000212787212000000000000000000000000000000000000000000000000000000000000000000000000000000000001 11 [(2, 86), (3, 1), (5, 84), (59, 1), (8081, 1), (26293, 1)] (by decide +kernel)
  · exact chk_sound 90 10000000000000000000000000000000000000000000000000000000000000000000000000000000000003226462230000000000000000000000000000000000000000000000000000000000000000000000000000000000001 3 [(2, 85), (5, 85), (83, 1), (179, 1)] (by decide +kernel)
  · exact chk_sound 91 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000016028206100000000000000000000000000000000000000000000000000000000000000000000000000000000000001 7 [(2, 86), (3, 3), (5, 86), (17, 1), (113, 1), (181, 1)] (by decide +kernel)
  · exact chk_sound 92 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000084626480000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 13 [(2, 91), (3, 1), (5, 88), (61, 1)] (by decide +kernel)
  · exact chk_sound 93 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000775957700000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 14 [(2, 89), (3, 1), (5, 89), (11, 1), (37, 1), (41, 1), (59, 1), (179, 1)] (by decide +kernel)
  · exact chk_sound 94 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003362633000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 7 [(2, 90), (3, 3), (5, 90), (11, 1), (17, 1), (37, 1)] (by decide +kernel)
  · exact chk_sound 95 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000196525691000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 13 [(2, 90), (3, 4), (5, 90), (7, 2), (11, 1)] (by decide +kernel)
  · exact chk_sound 96 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007187778170000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 13 [(2, 91), (3, 2), (5, 91), (47, 1), (191, 1), (719, 1)] (by decide +kernel)
  · exact chk_sound 97 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001565651000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 7 [(2, 93), (3, 1), (5, 93), (83, 1), (193, 1), (257, 1)] (by decide +kernel)
  · exact chk_sound 98 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040747040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 14 [(2, 98), (3, 2), (5, 94), (13, 1), (91423, 1)] (by decide +kernel)
  · exact chk_sound 99 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004190409140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 11 [(2, 95), (3, 1), (5, 94), (107, 1), (197, 1), (65701, 1)] (by decide +kernel)
  · exact chk_sound 100 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000044665664400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 6 [(2, 97), (5, 95), (199, 1), (227, 1), (61961, 1), (83911, 1)] (by decide +kernel)
