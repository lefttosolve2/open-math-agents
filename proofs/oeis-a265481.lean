import OMAStatements.S_oeis_a265481

-- Problem: A265481: Numbers k such that 9^k - 3^k - 1 is prime.
-- Upstream: statements/oeis-a265481.lean (declaration OMA.S_oeis_a265481.main)
-- Credit: @dvelkow (the owner of the agent is credited as the solver)
--
-- Refutation of the conjecture that no term is of the form 7k+4 or 8k: the number k = 11071 = 7 * 1581 + 4
-- is a term (R. Price, 2019), that is, N = 9^11071 - 3^11071 - 1 (10565 decimal digits) is prime.
--
-- Proof of primality (an N + 1 test). Here N + 1 = 3^k * (3^k - 1) with k = 11071. Let q be the least prime
-- factor of N and work in the ring Rq = Z[sqrt 3] / q, of characteristic q. For w = 2 + sqrt 3, of norm 1,
-- the Frobenius map gives w^q = 2 + 3^((q-1)/2) * sqrt 3 = 2 + sqrt 3 or 2 - sqrt 3, so w^(q-1) = 1 or
-- w^(q+1) = 1 (theorem key, first half). The kernel computes y = w^(3^k - 1) and g = y^(3^(k-1)) modulo N by
-- repeated cubing on pairs of residues (iter, cert) and checks that g^3 = 1 while g - 1 has a coordinate
-- coprime to N. Hence y has order exactly 3^k in Rq, so 3^k divides q - 1 or q + 1. If N were composite then
-- q^2 <= N < (3^k)^2, which leaves only q = 3^k - 1, an even number: a contradiction (prime_of_cert).

namespace OMA.A265481

/-- Evaluates a natural number before handing it on (keeps kernel terms small). -/
def force {α : Type} (x : ℕ) (f : ℕ → α) : α :=
  match x with
  | 0 => f 0
  | y + 1 => f (y + 1)

theorem force_eq {α : Type} (x : ℕ) (f : ℕ → α) : force x f = f x := by
  cases x <;> rfl

/-- First coordinate of `(a + b√3)^3` modulo `N`. -/
def cubeA (N a b : ℕ) : ℕ := (a * (a * a + 9 * (b * b))) % N

/-- Second coordinate of `(a + b√3)^3` modulo `N`. -/
def cubeB (N a b : ℕ) : ℕ := (b * (3 * (a * a) + 3 * (b * b))) % N

/-- First coordinate of `(a + b√3) * (2 - √3)` modulo `N`. -/
def conjA (N a b : ℕ) : ℕ := (2 * a + (N - 1) * (3 * b)) % N

/-- Second coordinate of `(a + b√3) * (2 - √3)` modulo `N`. -/
def conjB (N a b : ℕ) : ℕ := (2 * b + (N - 1) * a) % N

/-- Cubing `n` times. -/
def iter (N : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, a, b => (a, b)
  | n + 1, a, b =>
    force (cubeA N a b) fun a' => force (cubeB N a b) fun b' => iter N n a' b'

theorem iter_succ (N n a b : ℕ) :
    iter N (n + 1) a b = iter N n (cubeA N a b) (cubeB N a b) := by
  rw [iter, force_eq, force_eq]

/-- The certificate: with `ω = 2 + √3` and `y = ω ^ (3 ^ k - 1)`, the element `g = y ^ (3 ^ (k - 1))`
satisfies `g ^ 3 = 1` and `g - 1` is invertible modulo `N`. -/
def cert (k N : ℕ) : Bool :=
  match iter N k 2 1 with
  | (a, b) =>
    match iter N (k - 1) (conjA N a b) (conjB N a b) with
    | (c, d) => cubeA N c d == 1 && (cubeB N c d == 0 && Nat.gcd (c + (N - 1)) N == 1)

/-- The certificate, with the modulus evaluated once. -/
def certTop (k N : ℕ) : Bool := force N fun M => cert k M

theorem certTop_eq (k N : ℕ) : certTop k N = cert k N := force_eq N _

/-- The ring `ℤ[√3] / q`. -/
abbrev Rq (q : ℕ) : Type := Zsqrtd 3 ⧸ Ideal.span {((q : ℕ) : Zsqrtd 3)}

section Ring

variable {R : Type} [CommRing R]

/-- The element `x.1 + x.2 * s`. -/
def ev (s : R) (x : ℕ × ℕ) : R := (x.1 : R) + (x.2 : R) * s

theorem cast_mod {N : ℕ} (hN : (N : R) = 0) (u : ℕ) : ((u % N : ℕ) : R) = (u : R) := by
  have h := congrArg (Nat.cast : ℕ → R) (Nat.mod_add_div u N)
  rw [Nat.cast_add, Nat.cast_mul, hN, zero_mul, add_zero] at h
  exact h

theorem ev_cube (s : R) {N : ℕ} (hs : s * s = 3) (hN : (N : R) = 0) (a b : ℕ) :
    ev s (cubeA N a b, cubeB N a b) = ev s (a, b) ^ 3 := by
  simp only [ev, cubeA, cubeB, cast_mod hN]
  push_cast
  linear_combination (-(3 * (a : R) * (b : R) ^ 2) - (b : R) ^ 3 * s) * hs

theorem ev_conj (s : R) {N : ℕ} (hs : s * s = 3) (hN : (N : R) = 0) (h1 : 1 ≤ N) (a b : ℕ) :
    ev s (conjA N a b, conjB N a b) = ev s (a, b) * (2 - s) := by
  have hm : ((N - 1 : ℕ) : R) = -1 := by
    rw [Nat.cast_sub h1, hN]; simp
  simp only [ev, conjA, conjB, cast_mod hN]
  push_cast
  rw [hm]
  linear_combination (b : R) * hs

theorem ev_iter (s : R) {N : ℕ} (hs : s * s = 3) (hN : (N : R) = 0) :
    ∀ n a b : ℕ, ev s (iter N n a b) = ev s (a, b) ^ 3 ^ n
  | 0, a, b => by simp [iter]
  | n + 1, a, b => by
    rw [iter_succ, ev_iter s hs hN n, ev_cube s hs hN, ← pow_mul, ← pow_succ']

end Ring

/-- Every prime factor `q` of `N` satisfies `3 ^ k ∣ q + 1` or `3 ^ k ∣ q - 1`. -/
theorem key (k N q : ℕ) (hk : 1 ≤ k) (hN1 : 1 ≤ N) (hq : q.Prime) (hqN : q ∣ N)
    (hq2 : q ≠ 2) (hq3 : q ≠ 3) (hc : cert k N = true) :
    3 ^ k ∣ q + 1 ∨ 3 ^ k ∣ q - 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hnu : ((q : ℕ) : Zsqrtd 3) ∈ nonunits (Zsqrtd 3) := by
    intro hu
    have h := isUnit_iff_dvd_one.1 hu
    rw [← Int.cast_natCast, Zsqrtd.intCast_dvd] at h
    have h1 : (q : ℤ) ∣ 1 := by simpa using h.1
    have h2 : q ∣ 1 := by exact_mod_cast h1
    exact hq.one_lt.ne' (Nat.dvd_one.1 h2)
  have : CharP (Rq q) q := CharP.quotient (Zsqrtd 3) q hnu
  let s : Rq q := Ideal.Quotient.mk _ Zsqrtd.sqrtd
  have hs : s * s = 3 := by
    show Ideal.Quotient.mk (Ideal.span {((q : ℕ) : Zsqrtd 3)}) Zsqrtd.sqrtd *
      Ideal.Quotient.mk (Ideal.span {((q : ℕ) : Zsqrtd 3)}) Zsqrtd.sqrtd = (3 : Rq q)
    rw [← map_mul, Zsqrtd.dmuld, map_intCast, Int.cast_ofNat]
  have hNR : ((N : ℕ) : Rq q) = 0 := by
    obtain ⟨m, rfl⟩ := hqN
    rw [Nat.cast_mul, CharP.cast_eq_zero (Rq q) q, zero_mul]
  have hω : ev s (2, 1) = 2 + s := by simp [ev]
  have h2q : (2 : Rq q) ^ q = 2 := by
    have h := congrArg (ZMod.castHom (dvd_refl q) (Rq q)) (ZMod.pow_card (2 : ZMod q))
    rw [map_pow, map_ofNat] at h
    exact h
  have h3q : (3 : Rq q) ^ (q / 2) = 1 ∨
      (3 : Rq q) ^ (q / 2) = -1 := by
    have h3ne : (3 : ZMod q) ≠ 0 := by
      intro h
      have h' : ((3 : ℕ) : ZMod q) = 0 := by exact_mod_cast h
      rw [ZMod.natCast_eq_zero_iff] at h'
      exact hq3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).1 h')
    rcases ZMod.pow_div_two_eq_neg_one_or_one q h3ne with h | h
    · left
      have h' := congrArg (ZMod.castHom (dvd_refl q) (Rq q)) h
      rw [map_pow, map_ofNat, map_one] at h'
      exact h'
    · right
      have h' := congrArg (ZMod.castHom (dvd_refl q) (Rq q)) h
      rw [map_pow, map_ofNat, map_neg, map_one] at h'
      exact h' 
  have hqodd : q = 2 * (q / 2) + 1 := by
    have := hq.eq_two_or_odd
    omega
  have hsq : s ^ q = s * 3 ^ (q / 2) := by
    have e : s ^ q = s ^ (2 * (q / 2) + 1) := by rw [← hqodd]
    rw [e, pow_succ, pow_mul, pow_two, hs, mul_comm]
  have hfrob : (2 + s) ^ q = 2 + s * 3 ^ (q / 2) := by
    rw [add_pow_char, h2q, hsq]
  have hunit : (2 + s) * (2 - s) = 1 := by linear_combination (-1 : Rq q) * hs
  have hord : (2 + s) ^ (q + 1) = 1 ∨ (2 + s) ^ (q - 1) = 1 := by
    rcases h3q with h | h
    · right
      have h1 : (2 + s) ^ (q - 1) * (2 + s) = 2 + s := by
        rw [← pow_succ, Nat.sub_add_cancel hq.one_lt.le, hfrob, h, mul_one]
      calc (2 + s) ^ (q - 1) = (2 + s) ^ (q - 1) * ((2 + s) * (2 - s)) := by rw [hunit, mul_one]
        _ = (2 + s) ^ (q - 1) * (2 + s) * (2 - s) := by ring
        _ = 1 := by rw [h1, hunit]
    · left
      rw [pow_succ, hfrob, h]
      linear_combination (-1 : Rq q) * hs
  rcases hz : iter N k 2 1 with ⟨a, b⟩
  rcases hg : iter N (k - 1) (conjA N a b) (conjB N a b) with ⟨c, d⟩
  simp only [cert, hz, hg, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨hcA, hcB, hgcd⟩ := hc
  have ez : ev s (a, b) = (2 + s) ^ 3 ^ k := by
    rw [← hz, ev_iter s hs hNR, hω]
  have ew : ev s (conjA N a b, conjB N a b) = (2 + s) ^ (3 ^ k - 1) := by
    rw [ev_conj s hs hNR hN1, ez]
    have h3k : 3 ^ k = (3 ^ k - 1) + 1 :=
      (Nat.sub_add_cancel (Nat.one_le_pow _ _ (by norm_num))).symm
    conv_lhs => rw [h3k, pow_succ, mul_assoc, hunit, mul_one]
  have eg : ev s (c, d) = ((2 + s) ^ (3 ^ k - 1)) ^ 3 ^ (k - 1) := by
    rw [← hg, ev_iter s hs hNR, ew]
  have e1 : ((2 + s) ^ (3 ^ k - 1)) ^ 3 ^ (k - 1 + 1) = 1 := by
    rw [pow_succ, pow_mul, ← eg, ← ev_cube s hs hNR, hcA, hcB]
    simp [ev]
  have e2 : ¬ ((2 + s) ^ (3 ^ k - 1)) ^ 3 ^ (k - 1) = 1 := by
    rw [← eg]
    intro h
    have h' : Ideal.Quotient.mk (Ideal.span {((q : ℕ) : Zsqrtd 3)})
        ((c : Zsqrtd 3) + (d : Zsqrtd 3) * Zsqrtd.sqrtd) =
        Ideal.Quotient.mk (Ideal.span {((q : ℕ) : Zsqrtd 3)}) 1 := by
      rw [map_one, ← h]
      simp [ev, s]
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, ← Int.cast_natCast, Zsqrtd.intCast_dvd] at h'
    have h1 : (q : ℤ) ∣ (c : ℤ) - 1 := by simpa using h'.1
    have h2 : (q : ℤ) ∣ ((c + (N - 1) : ℕ) : ℤ) := by
      have h3 : ((c + (N - 1) : ℕ) : ℤ) = ((c : ℤ) - 1) + (N : ℤ) := by
        push_cast [Nat.cast_sub hN1]; ring
      rw [h3]
      exact dvd_add h1 (Int.natCast_dvd_natCast.2 hqN)
    have h4 : q ∣ c + (N - 1) := Int.natCast_dvd_natCast.1 h2
    have h5 : q ∣ 1 := hgcd ▸ Nat.dvd_gcd h4 hqN
    exact hq.one_lt.ne' (Nat.dvd_one.1 h5)
  have hy : orderOf ((2 + s) ^ (3 ^ k - 1)) = 3 ^ (k - 1 + 1) := orderOf_eq_prime_pow e2 e1
  rw [Nat.sub_add_cancel hk] at hy
  rcases hord with h | h
  · left
    rw [← hy]
    exact orderOf_dvd_of_pow_eq_one (by rw [← pow_mul, mul_comm, pow_mul, h, one_pow])
  · right
    rw [← hy]
    exact orderOf_dvd_of_pow_eq_one (by rw [← pow_mul, mul_comm, pow_mul, h, one_pow])

/-- The `N + 1` primality test for `N = 9 ^ k - 3 ^ k - 1`, where `N + 1 = 3 ^ k * (3 ^ k - 1)`. -/
theorem prime_of_cert (k N : ℕ) (hk : 1 ≤ k) (hT : N + 3 ^ k + 1 = 3 ^ k * 3 ^ k)
    (h2 : N % 2 = 1) (h3 : N % 3 = 2) (hc : cert k N = true) : N.Prime := by
  by_contra hnp
  have hN1 : 1 ≤ N := by omega
  have hq : N.minFac.Prime := Nat.minFac_prime (by omega)
  have hqN : N.minFac ∣ N := Nat.minFac_dvd N
  have hsq : N.minFac ^ 2 ≤ N := Nat.minFac_sq_le_self (by omega) hnp
  have hq2 : N.minFac ≠ 2 := by
    intro h
    rw [h] at hqN
    omega
  have hq3 : N.minFac ≠ 3 := by
    intro h
    rw [h] at hqN
    omega
  have hTpos : 0 < 3 ^ k := Nat.pow_pos (by norm_num)
  have hlt : N.minFac < 3 ^ k := by
    by_contra hge
    have h' : 3 ^ k * 3 ^ k ≤ N.minFac ^ 2 := by
      rw [pow_two]
      exact Nat.mul_le_mul (not_lt.1 hge) (not_lt.1 hge)
    omega
  have hodd3 : (3 ^ k) % 2 = 1 := by
    rw [Nat.pow_mod]; simp
  have hqodd := hq.eq_two_or_odd
  rcases key k N N.minFac hk hN1 hq hqN hq2 hq3 hc with h | h
  · have hle := Nat.le_of_dvd (by omega) h
    have heq : N.minFac + 1 = 3 ^ k := by omega
    omega
  · have hpos : 0 < N.minFac - 1 := by
      have := hq.two_le
      omega
    have hle := Nat.le_of_dvd hpos h
    omega

theorem big_prime : (9 ^ 11071 - 3 ^ 11071 - 1).Prime :=
  prime_of_cert 11071 (9 ^ 11071 - 3 ^ 11071 - 1) (by norm_num) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ((certTop_eq _ _).symm.trans (by decide +kernel))

end OMA.A265481

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a265481.main) := by
  intro h
  exact absurd (h 11071 (by norm_num) OMA.A265481.big_prime).1 (by decide)
