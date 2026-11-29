import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R7

/-!
# Necessary conditions on unitary perfect numbers with repeated odd part 19^k 181^h

The theorem `no_core_below_166` excludes the square 2 ≤ k,h ≤ 165.
`unitary_nineteen_classes` strengthens the exponent restriction on 19. The
uniform rational inequality `ImprovedCore19181Forest.forest_budget_closed`
controls primes whose terminal successors are supported on 2, 19 and 181.
The final section specializes it to the binary exponent in a completion.

The starting exponent lemmas through `no_core_below_82` are from @bxzymy,
https://github.com/bxzymy/open-math-agents/blob/de842c4466d41519fecf1feee036151e4d34e252/reductions/Erdos1052.erdos_1052.R2.H2.R7.H2.R1.lean .
The chain comparison `Graham1052.path_bound` comes from @adammcarter's merged proof at
https://github.com/lefttosolve2/open-math-agents/blob/919d9c2e8fe28191093c712074a5ec9414bda122/proofs/Erdos1052.erdos_1052.R1.H1.lean .
A previous reduction by @drdedge also
excludes the high binary branch via a different estimate. This file collects
partial results on Erdős #1052. The finiteness assertion is open.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R1

open Finset

private theorem odd_multiple_factor {z d h : ℕ} (residue : h % (2 * d) = d) :
    z ^ d + 1 ∣ z ^ h + 1 := by
  have exponent : d * (2 * (h / (2 * d)) + 1) = h := calc
    _ = d + (2 * d) * (h / (2 * d)) := by ring
    _ = h := by simpa only [residue] using Nat.mod_add_div h (2 * d)
  have odd : Odd (2 * (h / (2 * d)) + 1) := ⟨_, rfl⟩
  simpa only [one_pow, ← pow_mul, exponent] using
    odd.nat_add_dvd_pow_add_pow (z ^ d) 1

private theorem component_dvd {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hpq : p ≠ q)
    (a j e : ℕ) (he : 0 < e) :
    let b := 2^a * (q^j * p^e)
    p^e + 1 ∣ ∏ r ∈ b.primeFactors, (1 + r^b.factorization r) := by
  let b := 2^a * (q^j * p^e)
  have bn : b ≠ 0 := by dsimp [b]; positivity [hp.pos, hq.pos]
  have mem : p ∈ b.primeFactors := Nat.mem_primeFactors.mpr
    ⟨hp, ((dvd_pow_self p he.ne').mul_left (q^j)).mul_left (2^a), bn⟩
  have val : b.factorization p = e := by
    dsimp only [b]
    rw [Nat.factorization_mul (by positivity) (by positivity [hp.pos, hq.pos]),
      Nat.factorization_mul (by positivity [hq.pos]) (by positivity [hp.pos]),
      Nat.prime_two.factorization_pow, hq.factorization_pow, hp.factorization_pow]
    simp [hp2, hpq]
  simpa only [val, Nat.add_comm 1 (p ^ e)] using
    Finset.dvd_prod_of_mem (fun r : ℕ => 1 + r ^ b.factorization r) mem

/-- The product of distinct simple primes has only one copy of any prime
coprime to the fixed coefficient. -/
private theorem simple_multiplicity {S : Finset ℕ} {u v r : ℕ}
    (primes : ∀ p ∈ S, Nat.Prime p) (hr : r.Prime) (cop : r.Coprime v)
    (balance : u * (∏ p ∈ S, (1 + p)) = v * ∏ p ∈ S, p) :
    (r ∣ u * (∏ p ∈ S, (1 + p)) → r ∈ S) ∧
    ¬ r * r ∣ u * (∏ p ∈ S, (1 + p)) := by
  rw [balance]
  constructor
  · intro hd
    obtain ⟨p, hp, hdiv⟩ := (hr.prime.dvd_finsetProd_iff (fun p : ℕ => p)).mp
      (cop.dvd_of_dvd_mul_left hd)
    rwa [(Nat.prime_dvd_prime_iff_eq hr (primes p hp)).mp hdiv]
  · intro hd
    have squarefree : Squarefree (∏ p ∈ S, p) :=
      Finset.squarefree_prod_of_pairwise_isCoprime
        (fun p hp q hq ne => Nat.coprime_iff_isRelPrime.mp
          ((Nat.coprime_primes (primes p hp) (primes q hq)).mpr ne))
        (fun p hp => (primes p hp).squarefree)
    exact (Nat.squarefree_iff_prime_squarefree.mp squarefree r hr)
      (by simpa only [pow_two] using (cop.mul_left cop).dvd_of_dvd_mul_left hd)


private theorem capacity {a k h u : ℕ} {S : Finset ℕ}
    (primes : ∀ p ∈ S, Nat.Prime p)
    (balance : u * (∏ p ∈ S, (1 + p)) = (2 * (2^a * (19^k * 181^h))) * ∏ p ∈ S, p)
    (r : ℕ) (hr : r.Prime) (hc : r.Coprime (2 * (19 * 181))) :
    (r ∣ u * (∏ p ∈ S, (1 + p)) → r ∈ S) ∧ ¬ r * r ∣ u * (∏ p ∈ S, (1 + p)) := by
  obtain ⟨h2, hrest⟩ := Nat.coprime_mul_iff_right.mp hc
  obtain ⟨h19, h181⟩ := Nat.coprime_mul_iff_right.mp hrest
  exact simple_multiplicity primes hr
    (h2.mul_right ((h2.pow_right a).mul_right ((h19.pow_right k).mul_right (h181.pow_right h))))
    balance

private theorem two_shifts {S : Finset ℕ} {p q r : ℕ} (hp : p ∈ S) (hq : q ∈ S)
    (hne : p ≠ q) (hdp : r ∣ 1 + p) (hdq : r ∣ 1 + q) :
    r * r ∣ ∏ s ∈ S, (1 + s) := by
  have sub : ({p, q} : Finset ℕ) ⊆ S := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hp
    · rwa [Finset.mem_singleton.mp hx]
  have both := Finset.prod_dvd_prod_of_subset _ _ (fun s : ℕ => 1 + s) sub
  rw [Finset.prod_pair hne] at both
  exact (mul_dvd_mul hdp hdq).trans both

private theorem prime_two_mod_three (n : ℕ) (hn : n % 3 = 2) :
    ∃ p, p.Prime ∧ p ∣ n ∧ p % 3 = 2 := by
  induction n using induction_on_primes with
  | zero => omega
  | one => omega
  | prime_mul p m hp ih =>
    by_cases h2 : p % 3 = 2
    · exact ⟨p, hp, dvd_mul_right p m, h2⟩
    · rw [Nat.mul_mod] at hn
      have hm : m % 3 = 2 := by
        rcases (show p % 3 = 0 ∨ p % 3 = 1 by omega) with h | h <;> rw [h] at hn <;> omega
      obtain ⟨q, hq, hd, hr⟩ := ih hm
      exact ⟨q, hq, hd.mul_left p, hr⟩

private theorem outside_core_of_two_mod_three {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h3 : p % 3 = 2) :
    p.Coprime (2 * (19 * 181)) := by
  rw [Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right]
  exact ⟨(Nat.coprime_primes hp Nat.prime_two).mpr h2,
    (Nat.coprime_primes hp (by norm_num : Nat.Prime 19)).mpr (by omega),
    (Nat.coprime_primes hp (by norm_num : Nat.Prime 181)).mpr (by omega)⟩

/-- Two odd factors congruent to 2 modulo 3 yield either a repeated prime in the
balance itself or two distinct successors supplying 3. They may be composite. -/
theorem forbidden_odd_divisors {a k h u x y : ℕ} {S : Finset ℕ}
    (primes : ∀ p ∈ S, Nat.Prime p)
    (balance : u * (∏ p ∈ S, (1+p)) = (2*(2^a*(19^k*181^h))) * ∏ p ∈ S, p)
    (ox : Odd x) (oy : Odd y) (rx : x % 3 = 2) (ry : y % 3 = 2) :
    ¬ x*y ∣ u * (∏ p ∈ S, (1+p)) := by
  intro div
  obtain ⟨p, hp, px, pr⟩ := prime_two_mod_three x rx
  obtain ⟨q, hq, qy, qr⟩ := prime_two_mod_three y ry
  have odd_prime {n r : ℕ} (hn : Odd n) (hd : r ∣ n) : r ≠ 2 := by
    rintro rfl
    obtain ⟨t, ht⟩ := hn
    omega
  have cp := capacity primes balance p hp (outside_core_of_two_mod_three hp (odd_prime ox px) pr)
  have cq := capacity primes balance q hq (outside_core_of_two_mod_three hq (odd_prime oy qy) qr)
  have pq := (mul_dvd_mul px qy).trans div
  by_cases eq : p = q
  · subst q
    exact cp.2 pq
  · have pm := cp.1 ((dvd_mul_right p q).trans pq)
    have qm := cq.1 ((dvd_mul_left q p).trans pq)
    exact (capacity primes balance 3 Nat.prime_three (by decide)).2
      ((two_shifts pm qm eq (by omega : 3 ∣ 1+p) (by omega : 3 ∣ 1+q)).mul_left u)

private theorem successor_rules {a k h u : ℕ} {S : Finset ℕ} (primes : ∀ p ∈ S, Nat.Prime p)
    (balance : u * (∏ p ∈ S, (1+p)) = (2*(2^a*(19^k*181^h))) * ∏ p ∈ S, p) :
    (∀ {p : ℕ}, p.Prime → p.Coprime (2*(19*181)) → p ∣ u → p ∈ S) ∧
    (∀ {p q : ℕ}, p.Prime → p.Coprime (2*(19*181)) → q ∈ S → p ∣ 1+q → p ∈ S) ∧
    (∀ {r p : ℕ}, r.Prime → r.Coprime (2*(19*181)) → p ∈ S → r*r ∣ 1+p → False) ∧
    (∀ {r p q : ℕ}, r.Prime → r.Coprime (2*(19*181)) → p ∈ S → q ∈ S → p ≠ q →
      r ∣ 1+p → r ∣ 1+q → False) := by
  have cap := capacity primes balance
  have shift {p : ℕ} (hp : p ∈ S) : 1+p ∣ ∏ s ∈ S, (1+s) := Finset.dvd_prod_of_mem _ hp
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p pp cop fromU
    exact (cap p pp cop).1 (fromU.mul_right _)
  · intro p q pp cop hq hd
    exact (cap p pp cop).1 ((hd.trans (shift hq)).mul_left u)
  · intro r p pr cop hp hd
    exact (cap r pr cop).2 ((hd.trans (shift hp)).mul_left u)
  · intro r p q pr cop hp hq ne dp dq
    exact (cap r pr cop).2 ((two_shifts hp hq ne dp dq).mul_left u)

private theorem binary_component_dvd {a k h : ℕ} (ha : 0 < a) :
    let b := 2^a*(19^k*181^h)
    2^a+1 ∣ ∏ p ∈ b.primeFactors, (1+p^b.factorization p) := by
  have ho : Odd (19^k*181^h : ℕ) := ((by decide : Odd 19).pow).mul ((by decide : Odd 181).pow)
  dsimp only
  rw [Core19181.sigma_power_two_times ha ho (by positivity)]
  exact dvd_mul_right _ _

/-- For an odd binary exponent a, every divisor of a is congruent to 1 modulo 3.
An odd divisor congruent to 3 modulo 6 supplies 9. One congruent to 5 modulo 6
supplies 3 and an odd prime whose successor supplies another 3. -/
theorem binary_divisors_mod_three {a k h : ℕ} {S : Finset ℕ} (ha : Odd a)
    (primes : ∀ p ∈ S, Nat.Prime p)
    (balance : let b := 2^a * (19^k * 181^h)
               (∏ q ∈ b.primeFactors, (1+q^b.factorization q)) *
               (∏ p ∈ S, (1+p)) = (2*b) * ∏ p ∈ S, p) :
    ∀ d : ℕ, d ∣ a → d % 3 = 1 := by
  let b := 2^a*(19^k*181^h)
  let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
  let shifts := ∏ p ∈ S, (1+p)
  have ha0 : 0 < a := by obtain ⟨t, ht⟩ := ha; omega
  have seed : 2^a+1 ∣ u := binary_component_dvd ha0
  have cap := capacity primes balance
  intro d hd
  obtain ⟨t, ht⟩ := hd
  have parity := Nat.odd_mul.mp (ht ▸ ha : Odd (d*t))
  have sub : 2^d+1 ∣ u := by
    apply dvd_trans _ seed
    rw [ht, pow_mul]
    simpa only [one_pow] using parity.2.nat_add_dvd_pow_add_pow (2^d) 1
  have dodd := Nat.odd_iff.mp parity.1
  have step : 2 ^ d ≡ 2 ^ (d % 6) [MOD 9] := by
    calc
      2^d = (2^6)^(d/6) * 2^(d%6) := by rw [← pow_mul, ← pow_add]; congr 1; omega
      _ ≡ 1^(d/6) * 2^(d%6) [MOD 9] := ((by decide : 2^6 ≡ 1 [MOD 9]).pow _).mul_right _
      _ = 2^(d%6) := by simp
  by_contra hn
  have cases : d%6=3 ∨ d%6=5 := by omega
  rcases cases with r | r
  · rw [r] at step
    have nine : 9 ∣ 2^d+1 := by change 2^d % 9 = 8 at step; omega
    exact (cap 3 Nat.prime_three (by decide)).2 ((nine.trans sub).mul_right shifts)
  · rw [r] at step
    change 2^d % 9 = 5 at step
    let m := (2^d+1)/3
    have modm : m%3=2 := by dsimp [m]; omega
    have decomp : 3*m=2^d+1 := by dsimp [m]; omega
    obtain ⟨p, hp, hdpm, hp3⟩ := prime_two_mod_three m modm
    have pin : p ∣ u := hdpm.trans ((dvd_mul_left m 3).trans (decomp ▸ sub))
    have p2 : p ≠ 2 := by
      rintro rfl
      have evenpow := dvd_pow_self 2 (show d ≠ 0 by omega)
      omega
    have pm := (cap p hp (outside_core_of_two_mod_three hp p2 hp3)).1 (pin.mul_right shifts)
    have three : 3 ∣ u := (dvd_mul_right 3 m).trans (decomp ▸ sub)
    have again : 3 ∣ shifts := (show 3 ∣ 1+p by omega).trans
      (Finset.dvd_prod_of_mem (fun p : ℕ => 1+p) pm)
    exact (cap 3 Nat.prime_three (by decide)).2 (mul_dvd_mul three again)

private theorem all_prime_divisors_one_eight (m : ℕ) (hm : m ≠ 0)
    (good : ∀ p : ℕ, p.Prime → p ∣ m → p % 8 = 1) : m % 8 = 1 := by
  induction m using induction_on_primes with
  | zero => contradiction
  | one => decide
  | prime_mul p n hp ih =>
    have h1 := good p hp (dvd_mul_right p n)
    have h2 := ih (fun he => hm (by simp [he])) (fun q hq hd => good q hq (hd.mul_left p))
    rw [Nat.mul_mod, h1, h2]

private theorem odd_binary_prime_mod_eight {p a : ℕ} (hp : p.Prime) (pn2 : p ≠ 2)
    (odd : Odd a) (div : p ∣ 2^a+1) : p%8=1 ∨ p%8=3 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨t, ht⟩ := odd
  have zero : (2 : ZMod p)^a + 1 = 0 := by
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using
      (ZMod.natCast_eq_zero_iff (2^a+1) p).2 div
  have powneg : (2 : ZMod p)^a = -1 := by linear_combination zero
  apply (ZMod.exists_sq_eq_neg_two_iff pn2).mp
  refine ⟨(2 : ZMod p)^(t+1), ?_⟩
  calc
    (-2 : ZMod p) = 2^a*2 := by rw [powneg]; ring
    _ = 2^(t+1)*2^(t+1) := by rw [← pow_succ, ← pow_add]; congr 1; omega

private theorem nineteen_avoids_odd_binary {a : ℕ} (odd : Odd a) (res : a%3=1) :
    ¬ 19 ∣ 2^a+1 := by
  have step : 2^a ≡ 2^(a%18) [MOD 19] := by
    calc
      2^a = (2^18)^(a/18) * 2^(a%18) := by rw [← pow_mul, ← pow_add]; congr 1; omega
      _ ≡ 1^(a/18) * 2^(a%18) [MOD 19] := ((by decide : 2^18 ≡ 1 [MOD 19]).pow _).mul_right _
      _ = 2^(a%18) := by simp
  have parity := Nat.odd_iff.mp odd
  have cases : a%18=1 ∨ a%18=7 ∨ a%18=13 := by omega
  change 2^a % 19 = 2^(a%18) % 19 at step
  rcases cases with r | r | r <;> rw [r] at step <;> norm_num at step <;> omega

/-- An odd binary exponent a ≥ 3 is impossible. Every prime dividing
(2^a+1)/3 must be 1 modulo 8, whereas this quotient is 3 modulo 8. -/
theorem no_odd_binary {a k h : ℕ} {S : Finset ℕ} (ha : 3 ≤ a) (odd : Odd a)
    (primes : ∀ p ∈ S, Nat.Prime p)
    (balance : let b := 2^a * (19^k * 181^h)
               (∏ q ∈ b.primeFactors, (1+q^b.factorization q)) *
               (∏ p ∈ S, (1+p)) = (2*b) * ∏ p ∈ S, p) : False := by
  let b := 2^a*(19^k*181^h)
  let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
  let shifts := ∏ p ∈ S, (1+p)
  have seed : 2^a+1 ∣ u := binary_component_dvd (by omega)
  have three : 3 ∣ 2^a+1 := by simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow 2 1
  obtain ⟨m, hm⟩ := three
  have mul3 : 3 ∣ u := (show 3 ∣ 2^a+1 from ⟨m, hm⟩).trans seed
  have cap := capacity primes balance
  have no9 := (cap 3 Nat.prime_three (by decide)).2
  have only_one {q : ℕ} (inS : q ∈ S) : q%3 ≠ 2 := by
    intro eq
    have again : 3 ∣ shifts := (show 3 ∣ 1+q by omega).trans
      (Finset.dvd_prod_of_mem (fun p : ℕ => 1+p) inS)
    exact no9 (mul_dvd_mul mul3 again)
  have eight : 8 ∣ 2^a := pow_dvd_pow 2 ha
  have m8 : m%8=3 := by omega
  have m1 := all_prime_divisors_one_eight m (by omega) (by
    intro p hp pm
    have psource : p ∣ 2^a+1 := pm.trans (hm ▸ dvd_mul_left m 3)
    have pn2 : p ≠ 2 := by rintro rfl; omega
    rcases odd_binary_prime_mod_eight hp pn2 odd psource with first | bad
    · exact first
    exfalso
    have pn19 : p ≠ 19 := by
      rintro rfl
      exact nineteen_avoids_odd_binary odd (binary_divisors_mod_three odd primes balance a (dvd_refl a)) psource
    have pcop : p.Coprime (2*(19*181)) := by
      rw [Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right]
      exact ⟨(Nat.coprime_primes hp Nat.prime_two).mpr pn2,
        (Nat.coprime_primes hp (by norm_num : Nat.Prime 19)).mpr pn19,
        (Nat.coprime_primes hp (by norm_num : Nat.Prime 181)).mpr (by omega)⟩
    have ps := (cap p hp pcop).1 ((psource.trans seed).mul_right shifts)
    have pn3 : ¬ 3 ∣ p := by
      intro hd
      have dm := hd.trans pm
      have d9 : 9 ∣ 2^a+1 := hm ▸ mul_dvd_mul_left 3 dm
      exact no9 ((d9.trans seed).mul_right shifts)
    have p3 := only_one ps
    let w := (1+p)/4
    have w3 : w%3=2 := by dsimp [w]; omega
    have w2 : w%2=1 := by dsimp [w]; omega
    have pw : 1+p=4*w := by dsimp [w]; omega
    obtain ⟨q, hq, qw, q3⟩ := prime_two_mod_three w w3
    have q2 : q ≠ 2 := by rintro rfl; omega
    have qs : q ∣ shifts := (qw.trans (pw ▸ dvd_mul_left w 4)).trans
      (Finset.dvd_prod_of_mem (fun s : ℕ => 1+s) ps)
    exact only_one ((cap q hq (outside_core_of_two_mod_three hq q2 q3)).1 (qs.mul_left u)) q3)
  omega

/-- If a is twice an odd number, each divisor of its odd half is 1 or 3
modulo 8. For the other two residues, the two Aurifeuillean factors of
2^(2*d)+1 place 5 and another odd factor congruent to 2 modulo 3 on opposite sides. -/
theorem binary_half_divisors {a k h : ℕ} {S : Finset ℕ} (low : a % 4 = 2)
    (primes : ∀ p ∈ S, Nat.Prime p)
    (balance : let b := 2^a * (19^k * 181^h)
               (∏ q ∈ b.primeFactors, (1+q^b.factorization q)) *
               (∏ p ∈ S, (1+p)) = (2*b) * ∏ p ∈ S, p) :
    ∀ d : ℕ, d ∣ a/2 → d%8=1 ∨ d%8=3 := by
  let b := 2^a*(19^k*181^h)
  let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
  let shifts := ∏ p ∈ S, (1+p)
  have binary : 2^a+1 ∣ u := binary_component_dvd (by omega)
  have halfOdd : Odd (a/2) := Nat.odd_iff.mpr (by omega)
  intro d hd
  obtain ⟨s, hs⟩ := hd
  have odds := Nat.odd_mul.mp (hs ▸ halfOdd : Odd (d*s))
  have part : 2^(2*d)+1 ∣ u := by
    apply dvd_trans _ binary
    have aeq : a=2*d*s := calc
      a = 2*(a/2) := by omega
      _ = 2*d*s := by rw [hs]; ring
    rw [aeq, pow_mul 2 (2*d) s]
    simpa only [one_pow] using odds.2.nat_add_dvd_pow_add_pow (2^(2*d)) 1
  obtain ⟨t, ht⟩ := odds.1
  have positive : 0 < (2:ℕ)^t := by positivity
  obtain ⟨y, hy⟩ : ∃ y : ℕ, 2^t=y+1 := ⟨2^t-1, by omega⟩
  let L := 2*(y+1)*y+1
  let U := 2*(y+1)*(y+2)+1
  have split : L*U=2^(2*d)+1 := by
    rw [show 2*d=t*4+2 by omega, pow_add, pow_mul, hy]
    dsimp [L,U]
    ring
  have oddL : Odd L := ⟨(y+1)*y, by dsimp [L]; ring⟩
  have oddU : Odd U := ⟨(y+1)*(y+2), by dsimp [U]; ring⟩
  have pow15 : 2^t ≡ 2^(t%4) [MOD 15] := by
    calc
      2^t = (2^4)^(t/4)*2^(t%4) := by rw [← pow_mul, ← pow_add]; congr 1; omega
      _ ≡ 1^(t/4)*2^(t%4) [MOD 15] := ((by decide : 2^4 ≡ 1 [MOD 15]).pow _).mul_right _
      _ = 2^(t%4) := by simp
  have residues {r : ℕ} (yr : y ≡ r [MOD 15]) :
      L ≡ 2*(r+1)*r+1 [MOD 15] ∧ U ≡ 2*(r+1)*(r+2)+1 [MOD 15] :=
    ⟨((((yr.add_right 1).mul_left 2).mul yr).add_right 1),
     ((((yr.add_right 1).mul_left 2).mul (yr.add_right 2)).add_right 1)⟩
  have whole : L*U ∣ u*shifts := (split ▸ part).mul_right shifts
  by_contra neither
  have bad : t%4=2 ∨ t%4=3 := by omega
  change 2^t%15=2^(t%4)%15 at pow15
  rcases bad with r | r
  · rw [r] at pow15
    have yr : y ≡ 3 [MOD 15] := by change y%15=3; omega
    obtain ⟨l, v⟩ := residues yr
    change L%15=10 at l
    change U%15=11 at v
    have div5 : 5 ∣ L := by omega
    exact forbidden_odd_divisors primes balance (x := 5) (y := U) (by decide) oddU
      (by decide) (by omega) ((mul_dvd_mul div5 (dvd_refl U)).trans whole)
  · rw [r] at pow15
    have yr : y ≡ 7 [MOD 15] := by change y%15=7; omega
    obtain ⟨l, v⟩ := residues yr
    change L%15=8 at l
    change U%15=10 at v
    have div5 : 5 ∣ U := by omega
    exact forbidden_odd_divisors primes balance (x := L) (y := 5) oddL (by decide)
      (by omega) (by decide) ((mul_dvd_mul (dvd_refl L) div5).trans whole)

/-- An odd prime congruent to 2 modulo 3 cannot divide the unitary sum of the
odd core. The binary component would force a second copy of that prime or of 3. -/
private theorem odd_core_avoids_two_mod_three {a k h D : ℕ} {S : Finset ℕ} (ha : 0 < a)
    (primes : ∀ p ∈ S, Nat.Prime p)
    (balance : ((2^a + 1) * D) * (∏ p ∈ S, (1 + p)) =
      (2 * (2^a * (19^k * 181^h))) * ∏ p ∈ S, p)
    {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hq3 : q % 3 = 2) : ¬ q ∣ D := by
  let B := 2^a + 1
  let shifts := ∏ p ∈ S, (1 + p)
  have cap := capacity primes balance
  intro hd
  have cq := cap q hq (outside_core_of_two_mod_three hq hq2 hq3)
  have memq : q ∈ S := cq.1 ((hd.mul_left B).mul_right shifts)
  have fromq : 3 ∣ 1 + q := by omega
  have no9 := (cap 3 Nat.prime_three (by decide)).2
  by_cases hB : 3 ∣ B
  · exact no9 (mul_dvd_mul (hB.mul_right D)
      (fromq.trans (Finset.dvd_prod_of_mem (fun s : ℕ => 1+s) memq)))
  have rem : B % 3 = 2 := by
    have h := Nat.prime_three.coprime_iff_not_dvd.mp ((by decide : Nat.Coprime 3 2).pow_right a)
    dsimp [B] at hB ⊢
    omega
  obtain ⟨p, hp, hpB, hp3⟩ := prime_two_mod_three B rem
  have hn2 : ¬ 2 ∣ B := by
    have := dvd_pow_self 2 ha.ne'
    dsimp [B]
    omega
  have pn2 : p ≠ 2 := fun he => hn2 (he ▸ hpB)
  by_cases eq : p = q
  · subst p
    exact cq.2 ((mul_dvd_mul hpB hd).mul_right shifts)
  · have memp : p ∈ S := (cap p hp (outside_core_of_two_mod_three hp pn2 hp3)).1 ((hpB.mul_right D).mul_right shifts)
    exact no9 ((two_shifts memp memq eq (by omega : 3 ∣ 1+p) fromq).mul_left (B * D))

/-- With the repeated odd primes 19 and 181, the exponent of 19 must be even. -/
theorem even_exponent_nineteen {a k h : ℕ} {S : Finset ℕ}
    (ha : 0 < a) (hk : 0 < k) (primes : ∀ p ∈ S, Nat.Prime p)
    (balance : let b := 2^a * (19^k * 181^h)
               (∏ q ∈ b.primeFactors, (1+q^b.factorization q)) *
                 (∏ p ∈ S, (1+p)) = (2*b) * ∏ p ∈ S, p) : Even k := by
  let c := 19^k * 181^h
  let D := ∏ p ∈ c.primeFactors, (1+p^c.factorization p)
  have hc : Odd c := ((by decide : Odd 19).pow).mul ((by decide : Odd 181).pow)
  have eqn : ((2^a+1)*D)*(∏ p ∈ S, (1+p)) = (2*(2^a*c)) * ∏ p ∈ S, p := by
    rw [← Core19181.sigma_power_two_times ha hc (by dsimp [c]; positivity)]
    exact balance
  have no5 := odd_core_avoids_two_mod_three ha primes eqn (q := 5) (by norm_num) (by decide) (by decide)
  by_contra he
  have odd := Nat.not_even_iff_odd.mp he
  have five : 5 ∣ 19^k+1 := (show 5 ∣ 19+1 by decide).trans
    (by simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow 19 1)
  have p19 : Nat.Prime 19 := by norm_num
  have p181 : Nat.Prime 181 := by norm_num
  have mem : 19 ∈ c.primeFactors := Nat.mem_primeFactors.mpr
    ⟨p19, (dvd_pow_self 19 hk.ne').mul_right _, by dsimp [c]; positivity⟩
  have val : c.factorization 19 = k := by
    dsimp [c]
    rw [Nat.factorization_mul (by positivity) (by positivity), p19.factorization_pow, p181.factorization_pow]
    simp
  have from19 := Finset.dvd_prod_of_mem (fun p : ℕ => 1+p^c.factorization p) mem
  rw [val, Nat.add_comm 1] at from19
  exact no5 (five.trans from19)

/-- Repeated squaring lets the kernel check the modular powers in a Lucas certificate. -/
private theorem binary_pow {M : Type*} [Monoid M] (n : ℕ) (a : M) : npowBinRec n a = a ^ n := by
  induction n with
  | zero => simp [npowBinRec_zero]
  | succ n ih => rw [npowBinRec_succ, ih, pow_succ]

private theorem lucas_factors (p g : ℕ) (F : List (ℕ × ℕ))
    (primes : ∀ x ∈ F, Nat.Prime x.1)
    (certificate : (F.map (fun x => x.1 ^ x.2)).prod = p - 1 ∧
      npowBinRec (p - 1) (g : ZMod p) = 1 ∧
      ∀ x ∈ F, npowBinRec ((p - 1) / x.1) (g : ZMod p) ≠ 1) : p.Prime := by
  simp only [binary_pow] at certificate
  obtain ⟨factors, full, smaller⟩ := certificate
  apply lucas_primality p (g : ZMod p) full
  intro q hq hdiv
  rw [← factors] at hdiv
  obtain ⟨y, hy, hqy⟩ := (Prime.dvd_prod_iff hq.prime).mp hdiv
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
  rw [(Nat.prime_dvd_prime_iff_eq hq (primes x hx)).mp (hq.dvd_of_dvd_pow hqy)]
  exact smaller x hx

set_option maxRecDepth 16000 in
private theorem prime_nineteen_ten : Nat.Prime 16936647121 := by
  apply lucas_factors _ 29
    [(2, 4), (3, 2), (5, 1), (17, 1), (19, 2), (3833, 1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by simp⟩
  · decide +kernel

set_option maxRecDepth 16000 in
private theorem prime_ten : Nat.Prime 1151901497068423921 := by
  apply lucas_factors _ 22
    [(2, 4), (3, 2), (5, 1), (7, 1), (13, 1), (181, 2), (1777, 1), (301993, 1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by simp⟩
  · decide +kernel

set_option maxRecDepth 16000 in
private theorem prime_4320863 : Nat.Prime 4320863 := by
  apply lucas_factors _ 5
    [(2, 1), (7, 1), (13, 1), (23741, 1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
  · decide +kernel

set_option maxRecDepth 16000 in
private theorem prime_fourteen : Nat.Prime 241968329 := by
  apply lucas_factors _ 3
    [(2, 3), (7, 1), (4320863, 1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, prime_4320863, by simp⟩
  · decide +kernel

set_option maxRecDepth 16000 in
private theorem prime_3224731 : Nat.Prime 3224731 := by
  apply lucas_factors _ 3
    [(2, 1), (3, 1), (5, 1), (17, 1), (6323, 1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
  · decide +kernel

set_option maxRecDepth 16000 in
private theorem prime_19622651 : Nat.Prime 19622651 := by
  apply lucas_factors _ 2
    [(2, 1), (5, 2), (601, 1), (653, 1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
  · decide +kernel

set_option maxRecDepth 16000 in
private theorem prime_twenty_two : Nat.Prime 1424158220830849771382034107343816085949323801 := by
  apply lucas_factors _ 34
    [(2, 3), (3, 2), (5, 2), (7, 1), (11, 1), (13, 1), (181, 2), (331, 1), (3224731, 1),
     (19622651, 1), (1151901497068423921, 1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, prime_3224731, prime_19622651, prime_ten, by simp⟩
  · decide +kernel

set_option maxRecDepth 16000 in
private theorem prime_762597588331 : Nat.Prime 762597588331 := by
  apply lucas_factors _ 2
    [(2, 1), (3, 2), (5, 1), (9479, 1), (893903, 1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
  · decide +kernel

set_option maxRecDepth 16000 in
private theorem prime_7625975883311 : Nat.Prime 7625975883311 := by
  apply lucas_factors _ 7
    [(2, 1), (5, 1), (762597588331, 1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, prime_762597588331, by simp⟩
  · decide +kernel

set_option maxRecDepth 16000 in
private theorem prime_244031228265953 : Nat.Prime 244031228265953 := by
  apply lucas_factors _ 3
    [(2, 5), (7625975883311, 1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, prime_7625975883311, by simp⟩
  · decide +kernel

set_option maxRecDepth 16000 in
private theorem prime_171319649 : Nat.Prime 171319649 := by
  apply lucas_factors _ 3
    [(2, 5), (41, 1), (130579, 1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by simp⟩
  · decide +kernel

set_option maxRecDepth 16000 in
private theorem prime_342639299 : Nat.Prime 342639299 := by
  apply lucas_factors _ 2
    [(2, 1), (171319649, 1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, prime_171319649, by simp⟩
  · decide +kernel

set_option maxRecDepth 16000 in
private theorem prime_444761719529931169 : Nat.Prime 444761719529931169 := by
  apply lucas_factors _ 13
    [(2, 5), (3, 1), (37, 1), (365441, 1), (342639299, 1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime_342639299, by simp⟩
  · decide +kernel

set_option maxRecDepth 16000 in
private theorem prime_thirty_two : Nat.Prime 880408851326393660961478282810001260853002699219905164898770393898598081 := by
  apply lucas_factors _ 29
    [(2, 6), (3, 2), (5, 1), (7, 1), (13, 1), (17, 1), (1777, 1), (2801, 1), (4289, 1),
     (6113, 1), (16381, 1), (22817, 1), (123601, 1), (301993, 1), (244031228265953, 1),
     (444761719529931169, 1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, prime_244031228265953, prime_444761719529931169, by simp⟩
  · decide +kernel

set_option maxRecDepth 16000 in
private theorem prime_62060021 : Nat.Prime 62060021 := by
  apply lucas_factors _ 2
    [(2, 2), (5, 1), (11, 1), (282091, 1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
  · decide +kernel

set_option maxRecDepth 16000 in
private theorem prime_253239693257 : Nat.Prime 253239693257 := by
  apply lucas_factors _ 3
    [(2, 3), (11, 1), (43, 1), (547, 1), (122347, 1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
  · decide +kernel

set_option maxRecDepth 16000 in
private theorem prime_109172561 : Nat.Prime 109172561 := by
  apply lucas_factors _ 3
    [(2, 4), (5, 1), (7, 1), (137, 1), (1423, 1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
  · decide +kernel

set_option maxRecDepth 16000 in
private theorem prime_218345123 : Nat.Prime 218345123 := by
  apply lucas_factors _ 2
    [(2, 1), (109172561, 1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, prime_109172561, by simp⟩
  · decide +kernel

set_option maxRecDepth 16000 in
private theorem prime_5443343916391 : Nat.Prime 5443343916391 := by
  apply lucas_factors _ 3
    [(2, 1), (3, 2), (5, 1), (277, 1), (218345123, 1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime_218345123, by simp⟩
  · decide +kernel

set_option maxRecDepth 16000 in
private theorem prime_157084018739211479 : Nat.Prime 157084018739211479 := by
  apply lucas_factors _ 11
    [(2, 1), (47, 1), (307, 1), (5443343916391, 1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, prime_5443343916391, by simp⟩
  · decide +kernel

set_option maxRecDepth 16000 in
private theorem prime_48381877771677135533 : Nat.Prime 48381877771677135533 := by
  apply lucas_factors _ 2
    [(2, 2), (7, 1), (11, 1), (157084018739211479, 1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, prime_157084018739211479, by simp⟩
  · decide +kernel

set_option maxRecDepth 16000 in
private theorem prime_nineteen_forty_six : Nat.Prime 183635682448662451179177971992641803019682323350468485561 := by
  apply lucas_factors _ 33
    [(2, 3), (3, 2), (5, 1), (19, 2), (23, 1), (104281, 1), (774797, 1), (62060021, 1),
     (253239693257, 1), (48381877771677135533, 1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, prime_62060021, prime_253239693257, prime_48381877771677135533, by simp⟩
  · decide +kernel

set_option maxRecDepth 16000 in
private theorem prime_256177099 : Nat.Prime 256177099 := by
  apply lucas_factors _ 2
    [(2, 1), (3, 2), (14232061, 1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by simp⟩
  · decide +kernel

set_option maxRecDepth 16000 in
private theorem prime_35352439663 : Nat.Prime 35352439663 := by
  apply lucas_factors _ 5
    [(2, 1), (3, 1), (23, 1), (256177099, 1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, prime_256177099, by simp⟩
  · decide +kernel

set_option maxRecDepth 16000 in
private theorem prime_1812660991280663 : Nat.Prime 1812660991280663 := by
  apply lucas_factors _ 5
    [(2, 1), (31, 1), (827, 1), (35352439663, 1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, prime_35352439663, by simp⟩
  · decide +kernel

set_option maxRecDepth 16000 in
private theorem prime_58005151720981217 : Nat.Prime 58005151720981217 := by
  apply lucas_factors _ 3
    [(2, 5), (1812660991280663, 1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, prime_1812660991280663, by simp⟩
  · decide +kernel

set_option maxRecDepth 16000 in
private theorem prime_6262252885280827829910497 : Nat.Prime 6262252885280827829910497 := by
  apply lucas_factors _ 3
    [(2, 5), (241, 1), (13999, 1), (58005151720981217, 1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, prime_58005151720981217, by simp⟩
  · decide +kernel

set_option maxRecDepth 16000 in
private theorem prime_shift_forty_six : Nat.Prime 37573517311684966979462983 := by
  apply lucas_factors _ 21
    [(2, 1), (3, 1), (6262252885280827829910497, 1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, prime_6262252885280827829910497, by simp⟩
  · decide +kernel

set_option maxRecDepth 16000 in
private theorem prime_18533742247 : Nat.Prime 18533742247 := by
  apply lucas_factors _ 6
    [(2, 1), (3, 3), (181, 1), (1896229, 1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
  · decide +kernel

set_option maxRecDepth 16000 in
private theorem prime_116503103764643 : Nat.Prime 116503103764643 := by
  apply lucas_factors _ 2
    [(2, 1), (7, 1), (449, 1), (18533742247, 1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, prime_18533742247, by simp⟩
  · decide +kernel

set_option maxRecDepth 16000 in
private theorem prime_binary_128 : Nat.Prime 59649589127497217 := by
  apply lucas_factors _ 3
    [(2, 9), (116503103764643, 1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, prime_116503103764643, by simp⟩
  · decide +kernel

set_option maxRecDepth 16000 in
private theorem prime_3853149761 : Nat.Prime 3853149761 := by
  apply lucas_factors _ 6
    [(2, 6), (5, 1), (719, 1), (16747, 1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
  · decide +kernel

set_option maxRecDepth 16000 in
private theorem prime_binary_256 : Nat.Prime 1238926361552897 := by
  apply lucas_factors _ 3
    [(2, 11), (157, 1), (3853149761, 1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, prime_3853149761, by simp⟩
  · decide +kernel

set_option maxRecDepth 16000 in
private theorem prime_611065913 : Nat.Prime 611065913 := by
  apply lucas_factors _ 3
    [(2, 3), (1013, 1), (75403, 1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by simp⟩
  · decide +kernel

set_option maxRecDepth 16000 in
private theorem prime_binary_256_shift : Nat.Prime 206487726925483 := by
  apply lucas_factors _ 2
    [(2, 1), (3, 2), (18773, 1), (611065913, 1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, prime_611065913, by simp⟩
  · decide +kernel

set_option maxRecDepth 16000 in
private theorem prime_binary_1024 : Nat.Prime 45592577 := by
  apply lucas_factors _ 3
    [(2, 12), (11131, 1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by simp⟩
  · decide +kernel

set_option maxRecDepth 16000 in
private theorem prime_binary_4096 : Nat.Prime 26017793 := by
  apply lucas_factors _ 3
    [(2, 16), (397, 1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by simp⟩
  · decide +kernel

private theorem lift_two {h d : ℕ} (div : d ∣ h) (avoid : h % (2*d) ≠ d) : 2*d ∣ h := by
  obtain ⟨t, rfl⟩ := div
  rw [Nat.mul_comm 2 d, Nat.mul_mod_mul_left] at avoid
  have even : t % 2 = 0 := by
    by_contra hn
    have one : t % 2 = 1 := by omega
    simp [one] at avoid
  obtain ⟨s, hs⟩ := Nat.dvd_of_mod_eq_zero even
  exact ⟨s, by rw [hs]; ring⟩

set_option maxRecDepth 12000 in
/-- The binary exponent skips every 2-adic valuation from 2 through 12. Each
line uses an explicit factor of the corresponding Fermat number. -/
theorem binary_high {a k h : ℕ} {S : Finset ℕ} (ha : 0 < a) (four : 4 ∣ a)
    (primes : ∀ p ∈ S, Nat.Prime p)
    (balance : let b := 2^a * (19^k * 181^h)
               (∏ q ∈ b.primeFactors, (1+q^b.factorization q)) *
               (∏ p ∈ S, (1+p)) = (2*b) * ∏ p ∈ S, p) : 8192 ∣ a := by
  let b := 2^a*(19^k*181^h)
  let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
  have source : 2^a+1 ∣ u := binary_component_dvd ha
  obtain ⟨force, follow, no_square, no_pair⟩ := successor_rules primes balance
  have seed {p d : ℕ} (res : a%(2*d)=d) (hp : p ∣ 2^d+1) : p ∣ u :=
    hp.trans ((odd_multiple_factor res).trans source)
  have d8 : 8 ∣ a := lift_two four (by
    intro r
    have p : 17 ∈ S := force (by norm_num) (by decide) (seed (d := 4) r (by decide))
    exact no_square (r := 3) (by norm_num) (by decide) p (by decide))
  have d16 : 16 ∣ a := lift_two d8 (by
    intro r
    have p : 257 ∈ S := force (by norm_num) (by decide) (seed (d := 8) r (by decide))
    have q : 43 ∈ S := follow (by norm_num) (by decide) p (by decide)
    have t : 11 ∈ S := follow (by norm_num) (by decide) q (by decide)
    exact no_pair (r := 3) (by norm_num) (by decide) p t (by decide) (by decide) (by decide))
  have d32 : 32 ∣ a := lift_two d16 (by
    intro r
    have p : 65537 ∈ S := force (by norm_num) (by decide) (seed (d := 16) r (by decide))
    exact no_square (r := 3) (by norm_num) (by decide) p (by decide))
  have d64 : 64 ∣ a := lift_two d32 (by
    intro r
    have p : 641 ∈ S := force (by norm_num) (by decide) (seed (d := 32) r (by decide))
    have q : 107 ∈ S := follow (by norm_num) (by decide) p (by decide)
    exact no_square (r := 3) (by norm_num) (by decide) q (by decide))
  have d128 : 128 ∣ a := lift_two d64 (by
    intro r
    have p : 274177 ∈ S := force (by norm_num) (by decide) (seed (d := 64) r (by decide))
    have q : 137089 ∈ S := follow (by norm_num) (by decide) p (by decide)
    have t : 13709 ∈ S := follow (by norm_num) (by decide) q (by decide)
    exact no_pair (r := 5) (by norm_num) (by decide) q t (by decide) (by decide) (by decide))
  have d256 : 256 ∣ a := lift_two d128 (by
    intro r
    have p := force prime_binary_128 (by decide) (seed (d := 128) r (by decide))
    have q : 733 ∈ S := follow (by norm_num) (by decide) p (by decide)
    have t : 367 ∈ S := follow (by norm_num) (by decide) q (by decide)
    have s : 23 ∈ S := follow (by norm_num) (by decide) t (by decide)
    exact no_pair (r := 3) (by norm_num) (by decide) p s (by decide) (by decide) (by decide))
  have d512 : 512 ∣ a := lift_two d256 (by
    intro r
    have p := force prime_binary_256 (by decide) (seed (d := 256) r (by decide))
    have q := follow prime_binary_256_shift (by decide) p (by decide)
    have t : 11621 ∈ S := follow (by norm_num) (by decide) q (by decide)
    exact no_pair (r := 3) (by norm_num) (by decide) p t (by decide) (by decide) (by decide))
  have d1024 : 1024 ∣ a := lift_two d512 (by
    intro r
    have p : 2424833 ∈ S := force (by norm_num) (by decide) (seed (d := 512) r (by decide +kernel))
    exact no_square (r := 3) (by norm_num) (by decide) p (by decide))
  have d2048 : 2048 ∣ a := lift_two d1024 (by
    intro r
    have p := force prime_binary_1024 (by decide) (seed (d := 1024) r (by decide +kernel))
    exact no_square (r := 3) (by norm_num) (by decide) p (by decide))
  have d4096 : 4096 ∣ a := lift_two d2048 (by
    intro r
    have p : 974849 ∈ S := force (by norm_num) (by decide) (seed (d := 2048) r (by decide +kernel))
    exact no_square (r := 5) (by norm_num) (by decide) p (by decide))
  exact lift_two d4096 (by
    intro r
    have p := force prime_binary_4096 (by decide) (seed (d := 4096) r (by decide +kernel))
    exact no_square (r := 3) (by norm_num) (by decide) p (by decide))

/-- The possible binary exponents after the odd and even exclusions. -/
theorem binary_classes {a k h : ℕ} {S : Finset ℕ} (ha : 3 ≤ a) (primes : ∀ p ∈ S, Nat.Prime p)
    (balance : let b := 2^a * (19^k * 181^h)
               (∏ q ∈ b.primeFactors, (1+q^b.factorization q)) *
               (∏ p ∈ S, (1+p)) = (2*b) * ∏ p ∈ S, p) :
    (a % 4 = 2 ∧ ∀ d : ℕ, d ∣ a/2 → d%8=1 ∨ d%8=3) ∨ 8192 ∣ a := by
  rcases Nat.even_or_odd a with even | odd
  · by_cases four : 4 ∣ a
    · exact Or.inr (binary_high (by omega) four primes balance)
    · obtain ⟨t, ht⟩ := even
      have low : a%4=2 := by omega
      exact Or.inl ⟨low, binary_half_divisors low primes balance⟩
  · exact (no_odd_binary ha odd primes balance).elim

private theorem twice_odd_residue {h p : ℕ} (low : h % 4 = 2) (odd : Odd p) (div : p ∣ h) :
    h % (4*p) = 2*p := by
  obtain ⟨t, rfl⟩ := div
  have r : p % 4 = 1 ∨ p % 4 = 3 := by obtain ⟨v, hv⟩ := odd; omega
  rw [Nat.mul_mod] at low
  have ht : t % 4 = 2 := by rcases r with r | r <;> rw [r] at low <;> omega
  rw [Nat.mul_comm 4 p, Nat.mul_mod_mul_left, ht, Nat.mul_comm]

/-- The two odd core primes have the same surviving exponent classes. In each
case the explicit prime divisors and their successors give the obstruction. -/
private theorem component_classes {a k h z e u : ℕ} {S : Finset ℕ}
    (base : z = 19 ∨ z = 181) (even : 2 ∣ e) (source : z^e + 1 ∣ u)
    (primes : ∀ p ∈ S, Nat.Prime p)
    (balance : u * (∏ p ∈ S, (1+p)) = (2*(2^a*(19^k*181^h))) * ∏ p ∈ S, p) :
    (e % 4 = 2 ∧ Nat.Coprime 3710369067405 e) ∨ 256 ∣ e := by
  let shifts := ∏ p ∈ S, (1 + p)
  have seed {p d : ℕ} (residue : e % (2*d) = d) (hp : p ∣ z ^ d + 1) : p ∣ u :=
    hp.trans ((odd_multiple_factor residue).trans source)
  have cap := capacity primes balance
  obtain ⟨force, follow, no_square, no_pair⟩ := successor_rules primes balance

  by_cases low : e % 4 = 2
  · left
    refine ⟨low, ?_⟩
    have avoid (p : ℕ) (hp : p.Prime) (odd : Odd p) (ban : e % (4*p) ≠ 2*p) : p.Coprime e :=
      hp.coprime_iff_not_dvd.mpr (fun div => ban (twice_odd_residue low odd div))
    have excl3 : e % 12 ≠ 6 := by
      intro res
      rcases base with rfl | rfl
      · have twice : 13*13 ∣ u := seed (d := 6) res (by decide)
        exact (cap 13 (by norm_num) (by decide)).2 (twice.mul_right shifts)
      · have p : 241 ∈ S := force (by norm_num) (by decide) (seed (d := 6) res (by decide))
        exact no_square (r := 11) (by norm_num) (by decide) p (by decide)
    have excl5 : e % 20 ≠ 10 := by
      intro res
      rcases base with rfl | rfl
      · have p := force prime_nineteen_ten (by decide) (seed (d := 10) res (by decide))
        have q : 1096507 ∈ S := follow (by norm_num) (by decide) p (by decide)
        have s : 39161 ∈ S := follow (by norm_num) (by decide) q (by decide)
        have t : 107 ∈ S := follow (by norm_num) (by decide) s (by decide)
        exact no_square (r := 3) (by norm_num) (by decide) t (by decide)
      · have p := force prime_ten (by decide) (seed (d := 10) res (by decide))
        have p271 : 271 ∈ S := follow (by norm_num) (by decide) p (by decide)
        have p17 : 17 ∈ S := follow (by norm_num) (by decide) p271 (by decide)
        exact no_square (r := 3) (by norm_num) (by decide) p17 (by decide)
    have excl7 : e % 28 ≠ 14 := by
      intro res
      rcases base with rfl | rfl
      · have p : 5237 ∈ S := force (by norm_num) (by decide) (seed (d := 14) res (by decide))
        exact no_square (r := 3) (by norm_num) (by decide) p (by decide)
      · have p := force prime_fourteen (by decide) (seed (d := 14) res (by decide))
        exact no_square (r := 3) (by norm_num) (by decide) p (by decide)
    have excl11 : e % 44 ≠ 22 := by
      intro res
      rcases base with rfl | rfl
      · have p : 774797 ∈ S := force (by norm_num) (by decide) (seed (d := 22) res (by decide))
        have q : 263 ∈ S := follow (by norm_num) (by decide) p (by decide)
        exact no_pair (r := 3) (by norm_num) (by decide) p q (by decide) (by decide) (by decide)
      · have p := force prime_twenty_two (by decide) (seed (d := 22) res (by decide))
        have q : 4337 ∈ S := follow (by norm_num) (by decide) p (by decide)
        exact no_square (r := 3) (by norm_num) (by decide) q (by decide)
    have excl13 : e % 52 ≠ 26 := by
      intro res
      have p : 53 ∈ S := force (by norm_num) (by decide) (seed (d := 26) res (by rcases base with rfl | rfl <;> decide))
      exact no_square (r := 3) (by norm_num) (by decide) p (by decide)
    have excl17 : e % 68 ≠ 34 := by
      intro res
      rcases base with rfl | rfl
      · have twice : 137*137 ∣ u := seed (d := 34) res (by decide)
        exact (cap 137 (by norm_num) (by decide)).2 (twice.mul_right shifts)
      · have p : 137 ∈ S := force (by norm_num) (by decide) (seed (d := 34) res (by decide))
        have q : 23 ∈ S := follow (by norm_num) (by decide) p (by decide)
        exact no_pair (r := 3) (by norm_num) (by decide) p q (by decide) (by decide) (by decide)
    have excl19 : e % 76 ≠ 38 := by
      intro res
      rcases base with rfl | rfl
      · have p : 1217 ∈ S := force (by norm_num) (by decide) (seed (d := 38) res (by decide))
        have q : 29 ∈ S := follow (by norm_num) (by decide) p (by decide)
        exact no_pair (r := 3) (by norm_num) (by decide) p q (by decide) (by decide) (by decide)
      · have p : 509429 ∈ S := force (by norm_num) (by decide) (seed (d := 38) res (by decide))
        have q : 5 ∈ S := follow (by norm_num) (by decide) p (by decide)
        exact no_pair (r := 3) (by norm_num) (by decide) p q (by decide) (by decide) (by decide)
    have excl23 : e % 92 ≠ 46 := by
      intro res
      rcases base with rfl | rfl
      · have p := force prime_nineteen_forty_six (by decide) (seed (d := 46) res (by decide))
        have q := follow prime_shift_forty_six (by decide) p (by decide)
        have t : 149 ∈ S := follow (by norm_num) (by decide) q (by decide)
        exact no_square (r := 5) (by norm_num) (by decide) t (by decide)
      · have pair := seed (p := 16263573923945297 * 91309837062557189) (d := 46) res (by decide)
        exact forbidden_odd_divisors primes balance (x := 16263573923945297) (y := 91309837062557189)
          (by decide) (by decide) (by decide) (by decide) (pair.mul_right shifts)
    have excl29 : e % 116 ≠ 58 := by
      intro res
      rcases base with rfl | rfl
      · have p : 4409 ∈ S := force (by norm_num) (by decide) (seed (d := 58) res (by decide))
        exact no_square (r := 3) (by norm_num) (by decide) p (by decide)
      · have p : 233 ∈ S := force (by norm_num) (by decide) (seed (d := 58) res (by decide))
        exact no_square (r := 3) (by norm_num) (by decide) p (by decide)
    have excl31 : e % 124 ≠ 62 := by
      intro res
      rcases base with rfl | rfl
      · have p : 373 ∈ S := force (by norm_num) (by decide) (seed (d := 62) res (by decide))
        have q : 17 ∈ S := follow (by norm_num) (by decide) p (by decide)
        exact no_square (r := 3) (by norm_num) (by decide) q (by decide)
      · have p : 1861 ∈ S := force (by norm_num) (by decide) (seed (d := 62) res (by decide))
        exact no_square (r := 7) (by norm_num) (by decide) p (by decide)
    have excl37 : e % 148 ≠ 74 := by
      intro res
      rcases base with rfl | rfl
      · have p : 593 ∈ S := force (by norm_num) (by decide) (seed (d := 74) res (by decide))
        exact no_square (r := 3) (by norm_num) (by decide) p (by decide)
      · have p : 149 ∈ S := force (by norm_num) (by decide) (seed (d := 74) res (by decide))
        exact no_square (r := 5) (by norm_num) (by decide) p (by decide)
    change (3*5*7*11*13*17*19*23*29*31*37).Coprime e
    exact ((((((((((avoid 3 (by norm_num) (by decide) excl3).mul_left
      (avoid 5 (by norm_num) (by decide) excl5)).mul_left
      (avoid 7 (by norm_num) (by decide) excl7)).mul_left
      (avoid 11 (by norm_num) (by decide) excl11)).mul_left
      (avoid 13 (by norm_num) (by decide) excl13)).mul_left
      (avoid 17 (by norm_num) (by decide) excl17)).mul_left
      (avoid 19 (by norm_num) (by decide) excl19)).mul_left
      (avoid 23 (by norm_num) (by decide) excl23)).mul_left
      (avoid 29 (by norm_num) (by decide) excl29)).mul_left
      (avoid 31 (by norm_num) (by decide) excl31)).mul_left
      (avoid 37 (by norm_num) (by decide) excl37)
  · right
    have d4 : 4 ∣ e := lift_two even low
    have d8 : 8 ∣ e := lift_two d4 (by
      intro res
      rcases base with rfl | rfl
      · have p : 17 ∈ S := force (by norm_num) (by decide) (seed (d := 4) res (by decide))
        exact no_square (r := 3) (by norm_num) (by decide) p (by decide)
      · have p : 1777 ∈ S := force (by norm_num) (by decide) (seed (d := 4) res (by decide))
        have q : 301993 ∈ S := force (by norm_num) (by decide) (seed (d := 4) res (by decide))
        exact no_pair (r := 7) (by norm_num) (by decide) p q (by decide) (by decide) (by decide))
    have d16 : 16 ∣ e := lift_two d8 (by
      intro res
      rcases base with rfl | rfl
      · have p : 563377 ∈ S := force (by norm_num) (by decide) (seed (d := 8) res (by decide))
        have q : 2789 ∈ S := follow (by norm_num) (by decide) p (by decide)
        exact no_square (r := 3) (by norm_num) (by decide) q (by decide)
      · have p : 17 ∈ S := force (by norm_num) (by decide) (seed (d := 8) res (by decide))
        exact no_square (r := 3) (by norm_num) (by decide) p (by decide))
    have d32 : 32 ∣ e := lift_two d16 (by
      intro res
      rcases base with rfl | rfl
      · have p : 97 ∈ S := force (by norm_num) (by decide) (seed (d := 16) res (by decide))
        exact no_square (r := 7) (by norm_num) (by decide) p (by decide)
      · have p : 6113 ∈ S := force (by norm_num) (by decide) (seed (d := 16) res (by decide))
        have q : 1019 ∈ S := follow (by norm_num) (by decide) p (by decide)
        have s : 17 ∈ S := follow (by norm_num) (by decide) q (by decide)
        exact no_square (r := 3) (by norm_num) (by decide) s (by decide))
    have d64 : 64 ∣ e := lift_two d32 (by
      intro res
      rcases base with rfl | rfl
      · have p : 151681 ∈ S := force (by norm_num) (by decide) (seed (d := 32) res (by decide))
        have q : 149 ∈ S := follow (by norm_num) (by decide) p (by decide)
        exact no_square (r := 5) (by norm_num) (by decide) q (by decide)
      · have p := force prime_thirty_two (by decide) (seed (d := 32) res (by decide))
        have q : 937 ∈ S := follow (by norm_num) (by decide) p (by decide)
        have s : 67 ∈ S := follow (by norm_num) (by decide) q (by decide)
        have t : 17 ∈ S := follow (by norm_num) (by decide) s (by decide)
        exact no_square (r := 3) (by norm_num) (by decide) t (by decide))
    have d128 : 128 ∣ e := lift_two d64 (by
      intro res
      rcases base with rfl | rfl
      · have p : 36097 ∈ S := force (by norm_num) (by decide) (seed (d := 64) res (by decide))
        have q : 18049 ∈ S := follow (by norm_num) (by decide) p (by decide)
        exact no_square (r := 5) (by norm_num) (by decide) q (by decide)
      · have p : 769 ∈ S := force (by norm_num) (by decide) (seed (d := 64) res (by decide))
        have q : 5 ∈ S := follow (by norm_num) (by decide) p (by decide)
        have s : 11 ∈ S := follow (by norm_num) (by decide) p (by decide)
        exact no_pair (r := 3) (by norm_num) (by decide) q s (by decide) (by decide) (by decide))
    exact lift_two d128 (by
      intro res
      have p : 257 ∈ S := force (by norm_num) (by decide) (seed (d := 128) res (by rcases base with rfl | rfl <;> decide))
      have q : 43 ∈ S := follow (by norm_num) (by decide) p (by decide)
      have s : 11 ∈ S := follow (by norm_num) (by decide) q (by decide)
      exact no_pair (r := 3) (by norm_num) (by decide) p s (by decide) (by decide) (by decide))


/-- Necessary exponents for the component 181, including exponents for which
one of the other two components is absent. -/
theorem allowed_h_refined {a k h : ℕ} {S : Finset ℕ} (hh : 0 < h)
    (primes : ∀ p ∈ S, Nat.Prime p)
    (balance : let b := 2^a * (19^k * 181^h)
               (∏ q ∈ b.primeFactors, (1+q^b.factorization q)) *
               (∏ p ∈ S, (1+p)) = (2*b) * ∏ p ∈ S, p) :
    (h % 4 = 2 ∧ Nat.Coprime 3710369067405 h) ∨ 256 ∣ h := by
  let b := 2^a * (19^k * 181^h)
  let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
  let shifts := ∏ p ∈ S, (1+p)
  have source : 181^h + 1 ∣ u := component_dvd (by norm_num) (by norm_num) (by decide) (by decide) a k h hh
  apply component_classes (Or.inr rfl) _ source primes balance
  by_contra hn
  have res : h % 2 = 1 := by omega
  have both : 181^1 + 1 ∣ u := (odd_multiple_factor (d := 1) res).trans source
  have d7 : 7 ∣ u := (by decide : 7 ∣ 181^1+1).trans both
  have d13 : 13 ∣ u := (by decide : 13 ∣ 181^1+1).trans both
  have cap := capacity primes balance
  have p13 := (cap 13 (by norm_num) (by decide)).1 (d13.mul_right shifts)
  have again : 7 ∣ shifts := (by decide : 7 ∣ 1+13).trans
    (Finset.dvd_prod_of_mem (fun p : ℕ => 1+p) p13)
  exact (cap 7 (by norm_num) (by decide)).2 (mul_dvd_mul d7 again)

/-- Necessary exponents for the component 19. The binary component is present. -/
theorem allowed_k_refined {a k h : ℕ} {S : Finset ℕ} (ha : 0 < a) (hk : 0 < k)
    (primes : ∀ p ∈ S, Nat.Prime p)
    (balance : let b := 2^a * (19^k * 181^h)
               (∏ q ∈ b.primeFactors, (1+q^b.factorization q)) *
               (∏ p ∈ S, (1+p)) = (2*b) * ∏ p ∈ S, p) :
    (k % 4 = 2 ∧ Nat.Coprime 3710369067405 k) ∨ 256 ∣ k := by
  let b := 2^a * (19^k * 181^h)
  have source : 19^k + 1 ∣ ∏ q ∈ b.primeFactors, (1+q^b.factorization q) := by
    simpa only [Nat.mul_comm (181^h) (19^k), b] using
      component_dvd (p := 19) (q := 181) (by norm_num) (by norm_num) (by decide) (by decide) a h k hk
  exact component_classes (Or.inl rfl) (even_iff_two_dvd.mp (even_exponent_nineteen ha hk primes balance))
    source primes balance

private theorem coarser_classes {e : ℕ} :
    (e % 4 = 2 ∧ Nat.Coprime 3710369067405 e) ∨ 256 ∣ e →
    (e % 4 = 2 ∧ Nat.Coprime 4849845 e) ∨ 256 ∣ e := by
  rintro (⟨low, cop⟩ | high)
  · exact Or.inl ⟨low, cop.coprime_dvd_left (by decide)⟩
  · exact Or.inr high

theorem allowed_h {a k h : ℕ} {S : Finset ℕ} (hh : 0 < h)
    (primes : ∀ p ∈ S, Nat.Prime p)
    (balance : let b := 2^a * (19^k * 181^h)
               (∏ q ∈ b.primeFactors, (1+q^b.factorization q)) *
               (∏ p ∈ S, (1+p)) = (2*b) * ∏ p ∈ S, p) :
    (h % 4 = 2 ∧ Nat.Coprime 4849845 h) ∨ 256 ∣ h := by
  exact coarser_classes (allowed_h_refined hh primes balance)

theorem allowed_k {a k h : ℕ} {S : Finset ℕ} (ha : 0 < a) (hk : 0 < k)
    (primes : ∀ p ∈ S, Nat.Prime p)
    (balance : let b := 2^a * (19^k * 181^h)
               (∏ q ∈ b.primeFactors, (1+q^b.factorization q)) *
               (∏ p ∈ S, (1+p)) = (2*b) * ∏ p ∈ S, p) :
    (k % 4 = 2 ∧ Nat.Coprime 4849845 k) ∨ 256 ∣ k := by
  exact coarser_classes (allowed_k_refined ha hk primes balance)

private theorem small_allowed_eq_two {e : ℕ} (lo : 2 ≤ e) (hi : e < 46)
    (allowed : (e % 4 = 2 ∧ Nat.Coprime 4849845 e) ∨ 256 ∣ e) : e = 2 := by
  rcases allowed with ⟨low, cop⟩ | high
  · have possibilities : e = 2 ∨ e = 6 ∨ e = 10 ∨ e = 14 ∨ e = 18 ∨ e = 22 ∨
        e = 26 ∨ e = 30 ∨ e = 34 ∨ e = 38 ∨ e = 42 := by omega
    rcases possibilities with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    all_goals exact ((by decide : ¬ Nat.Coprime 4849845 _) cop).elim
  · omega

/-- The restrictions applied directly to the repeated odd part of a unitary perfect number. -/
theorem unitary_core_exponents_refined {n k h : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hk : 2 ≤ k) (hh : 2 ≤ h)
    (core : (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
      p^n.factorization p) = 19^k * 181^h) :
    ((k % 4 = 2 ∧ Nat.Coprime 3710369067405 k) ∨ 256 ∣ k) ∧
    ((h % 4 = 2 ∧ Nat.Coprime 3710369067405 h) ∨ 256 ∣ h) ∧
    ((n.factorization 2 % 4 = 2 ∧ ∀ d : ℕ, d ∣ n.factorization 2 / 2 → d%8=1 ∨ d%8=3) ∨
      8192 ∣ n.factorization 2) := by
  have split := OMA.R_Erdos1052_erdos_1052_R2.decompose hn
  dsimp only at split
  rw [core] at split
  obtain ⟨_, _, S, _, hp, eqn, repr, _⟩ := split
  have ha : 5 ≤ n.factorization 2 := by
    by_contra! hz
    have d19 : 19 ∣ n := by
      rw [repr]
      exact (((dvd_pow_self 19 (by omega : k ≠ 0)).mul_right (181^h)).mul_left (2^n.factorization 2)).mul_right _
    rcases OMA.R_Erdos1052_erdos_1052_R2.small_two_exponent hn (by omega) with he | he | he <;>
      rw [he] at d19 <;> norm_num at d19
  exact ⟨allowed_k_refined (by omega) (by omega) (fun p hs => (hp p hs).1) eqn,
    allowed_h_refined (by omega) (fun p hs => (hp p hs).1) eqn,
    binary_classes (by omega) (fun p hs => (hp p hs).1) eqn⟩

theorem unitary_core_exponents {n k h : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hk : 2 ≤ k) (hh : 2 ≤ h)
    (core : (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
      p^n.factorization p) = 19^k * 181^h) :
    ((k % 4 = 2 ∧ Nat.Coprime 4849845 k) ∨ 256 ∣ k) ∧
    ((h % 4 = 2 ∧ Nat.Coprime 4849845 h) ∨ 256 ∣ h) := by
  obtain ⟨ck, ch, _⟩ := unitary_core_exponents_refined hn hk hh core
  exact ⟨coarser_classes ck, coarser_classes ch⟩

private theorem small_refined_eq_two {e : ℕ} (lo : 2 ≤ e) (hi : e < 82)
    (allowed : (e % 4 = 2 ∧ Nat.Coprime 3710369067405 e) ∨ 256 ∣ e) : e = 2 := by
  rcases allowed with ⟨low, cop⟩ | high
  · have test : ∀ i ∈ List.range 82, 2 ≤ i → i % 4 = 2 → Nat.Coprime 3710369067405 i → i = 2 := by
      decide +kernel
    exact test e (List.mem_range.mpr hi) lo low cop
  · omega

/-- No unitary perfect number has this repeated odd part when both exponents
are between 2 and 81 inclusive. The previously proved square case covers (2, 2). -/
theorem no_core_below_82 {n k h : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hk : 2 ≤ k) (hku : k < 82) (hh : 2 ≤ h) (hhu : h < 82) :
    (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
      p^n.factorization p) ≠ 19^k * 181^h := by
  intro core
  obtain ⟨ck, ch, _⟩ := unitary_core_exponents_refined hn hk hh core
  rw [small_refined_eq_two hk hku ck, small_refined_eq_two hh hhu ch] at core
  exact Core19181Packed.excluded_unitary_core hn core

/-! ## Further restrictions on the two odd exponents -/

private def boxWitnesses (b : ℕ) : List ℕ :=
  if b = 19 then
    [8693,173,29174887913,1697,1181,12689,269,181193,293,317]
  else
    [409593026129272738456855246057517,173,355583989595372343341,
     256087072679327336388503658701418269,438017,269,3688877,293,947369]

private theorem box_table (b e : ℕ) (hb : b = 19 ∨ b = 181) (hl : 2 ≤ e) (hu : e < 166)
    (ac : (e % 4 = 2 ∧ Nat.Coprime 3710369067405 e) ∨ 256 ∣ e) :
    e = 2 ∨ (b = 181 ∧ e = 122) ∨ ∃ q ∈ boxWitnesses b, q%2=1 ∧ q%3=2 ∧ q ∣ b^e+1 := by
  have test : ∀ z ∈ [19,181], ∀ j ∈ List.range 166,
      2 ≤ j → ((j%4=2 ∧ Nat.Coprime 3710369067405 j) ∨ 256 ∣ j) →
      j=2 ∨ (z=181 ∧ j=122) ∨ ∃ q ∈ boxWitnesses z, q%2=1 ∧ q%3=2 ∧ q ∣ z^j+1 := by
    decide +kernel
  exact test b (by rcases hb with rfl | rfl <;> simp) e (List.mem_range.mpr hu) hl ac

theorem no_core_below_166 {n k h : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hk : 2 ≤ k) (ku : k < 166) (hh : 2 ≤ h) (hu : h < 166) :
    (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
      p^n.factorization p) ≠ 19^k * 181^h := by
  intro core
  obtain ⟨ck, ch, _⟩ := unitary_core_exponents_refined hn hk hh core
  have split := OMA.R_Erdos1052_erdos_1052_R2.decompose hn
  dsimp only at split
  rw [core] at split
  obtain ⟨_, _, S, _, hp, balance, repr, _⟩ := split
  let a := n.factorization 2
  let c := 19^k * 181^h
  let D := ∏ p ∈ c.primeFactors, (1+p^c.factorization p)
  have primes : ∀ p ∈ S, Nat.Prime p := fun p hs => (hp p hs).1
  have ha : 0 < a := by
    by_contra! hz
    have d19 : 19 ∣ n := by
      rw [repr]
      exact (((dvd_pow_self 19 (by omega : k ≠ 0)).mul_right (181^h)).mul_left (2^a)).mul_right _
    rcases OMA.R_Erdos1052_erdos_1052_R2.small_two_exponent hn (show n.factorization 2 < 5 by change a < 5; omega) with he | he | he <;> rw [he] at d19 <;> norm_num at d19
  have oc : Odd c := ((by decide : Odd 19).pow).mul ((by decide : Odd 181).pow)
  have E : ((2^a+1)*D)*(∏ p ∈ S, (1+p)) = (2*(2^a*c)) * ∏ p ∈ S, p := by
    rw [← Core19181.sigma_power_two_times ha oc (by dsimp [c]; positivity)]
    exact balance
  have ban {q : ℕ} (ho : q%2=1) (hr : q%3=2) : ¬ q ∣ D := by
    intro hd
    obtain ⟨p, pp, pq, pm⟩ := prime_two_mod_three q hr
    exact odd_core_avoids_two_mod_three ha primes E pp (by rintro rfl; omega) pm (pq.trans hd)
  have sk : 19^k+1 ∣ D := by
    simpa [D,c,Nat.mul_comm (181^h) (19^k)] using component_dvd (p:=19) (q:=181)
      (by norm_num) (by norm_num) (by decide) (by decide) 0 h k (by omega)
  have sh : 181^h+1 ∣ D := by
    simpa [D,c] using component_dvd (p:=181) (q:=19)
      (by norm_num) (by norm_num) (by decide) (by decide) 0 k h (by omega)
  have h122 : h ≠ 122 := by
    intro eq
    have div : 794221 ∣ D := (show 794221 ∣ 181^h+1 by rw [eq]; decide +kernel).trans sh
    obtain ⟨force, _, _, _⟩ := successor_rules primes E
    have mem := force (p:=794221) (by norm_num1) (by decide) (div.mul_left (2^a+1))
    have both := (show 11*2777 ∣ 1+794221 by decide).trans
      (Finset.dvd_prod_of_mem (fun p : ℕ => 1+p) mem)
    exact forbidden_odd_divisors primes E (x:=11) (y:=2777) (by decide) (by decide)
      (by decide) (by decide) (both.mul_left _)
  have k2 : k=2 := by
    rcases box_table 19 k (Or.inl rfl) hk ku ck with eq | bad | ⟨q, _, ho, hr, hd⟩
    · exact eq
    · omega
    · exact (ban ho hr (hd.trans sk)).elim
  have h2 : h=2 := by
    rcases box_table 181 h (Or.inr rfl) hh hu ch with eq | bad | ⟨q, _, ho, hr, hd⟩
    · exact eq
    · exact (h122 bad.2).elim
    · exact (ban ho hr (hd.trans sh)).elim
  exact no_core_below_82 hn hk (by omega) hh (by omega) core

set_option maxRecDepth 16000 in
private theorem prime_new_13 : Nat.Prime 9509784532697089 := by
  apply lucas_factors _ 31 [(2, 14), (3, 5), (191, 1), (631, 1), (19819, 1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
  · decide +kernel

set_option maxRecDepth 16000 in
private theorem prime_new_15 : Nat.Prime 1209139201 := by
  apply lucas_factors _ 31 [(2, 17), (3, 2), (5, 2), (41, 1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
  · decide +kernel

theorem new_high_prime_exclusions {a k h u : ℕ} {S : Finset ℕ}
    (source : 19^k + 1 ∣ u) (primes : ∀ p ∈ S, Nat.Prime p)
    (balance : u * (∏ p ∈ S, (1 + p)) = (2 * (2^a * (19^k * 181^h))) * ∏ p ∈ S, p) :
    (¬ 9509784532697089 ∣ 19^k+1) ∧ (¬ 1209139201 ∣ 19^k+1) := by
  let shifts := ∏ p ∈ S, (1 + p)
  have cap := capacity primes balance
  have shift {p : ℕ} (hp : p ∈ S) : 1 + p ∣ shifts :=
    Finset.dvd_prod_of_mem (fun q : ℕ => 1 + q) hp
  have force {p : ℕ} (hp : p.Prime) (hc : p.Coprime (2 * (19 * 181))) (hd : p ∣ 19^k+1) : p ∈ S :=
    (cap p hp hc).1 ((hd.trans source).mul_right shifts)
  have follow {p q : ℕ} (hp : p.Prime) (hc : p.Coprime (2 * (19 * 181)))
      (hq : q ∈ S) (hd : p ∣ 1 + q) : p ∈ S :=
    (cap p hp hc).1 ((hd.trans (shift hq)).mul_left u)
  have no9 := (cap 3 Nat.prime_three (by decide)).2
  constructor
  · intro hd
    have p := force prime_new_13 (by decide) hd
    have r : 269 ∈ S := follow (by norm_num) (by decide) p (by decide)
    exact no9 (((by decide : 3*3 ∣ 1+269).trans (shift r)).mul_left u)
  · intro hd
    have p := force prime_new_15 (by decide) hd
    have r : 47 ∈ S := follow (by norm_num) (by decide) p (by decide)
    have s : 761 ∈ S := follow (by norm_num) (by decide) p (by decide)
    exact no9 ((two_shifts r s (by decide) (by decide) (by decide)).mul_left u)


theorem period_one {b t q : Nat} (hp : b^t % q = 1) (hq : 1 < q) (i : Nat) :
    b^(i*t) % q = 1 := by
  induction i with
  | zero => simp [Nat.mod_eq_of_lt hq]
  | succ i ih => rw [Nat.succ_mul, Nat.pow_add, Nat.mul_mod, ih, hp]; simp [Nat.mod_eq_of_lt hq]

theorem excluded_residue {b k d q : Nat} (hq : 1 < q) (odd : q%2=1) (bad : q%3=2)
    (at_d : (b^d+1)%q=0) (period : b^(2*d)%q=1)
    (allowed : ∀ u : Nat, u%2=1 → u%3=2 → ¬ u ∣ b^k+1) : k%(2*d) ≠ d := by
  intro h
  apply allowed q odd bad
  apply Nat.dvd_of_mod_eq_zero
  have split : k = (k/(2*d))*(2*d)+d := by
    have hs:= Nat.div_add_mod k (2*d)
    rw [Nat.mul_comm (2*d),h] at hs
    exact hs.symm
  conv => lhs; arg 1; arg 1; rw [split, Nat.pow_add]
  rw [Nat.add_mod,Nat.mul_mod,period_one period hq,Nat.one_mul,Nat.mod_mod]
  exact (Nat.add_mod _ _ _).symm.trans at_d

theorem high_nineteen {k : Nat} (high : 256 ∣ k)
    (allowed : ∀ u : Nat, u%2=1 → u%3=2 → ¬ u ∣ 19^k+1) : 8192 ∣ k := by
  have h₈ := excluded_residue (d:=256) (q:=295667201) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) allowed
  have h₉ := excluded_residue (d:=512) (q:=2191178753) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) allowed
  have h₁₀ := excluded_residue (d:=1024) (q:=3901455554561) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) allowed
  have h₁₁ := excluded_residue (d:=2048) (q:=286721) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) allowed
  have h₁₂ := excluded_residue (d:=4096) (q:=3141385388033) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) allowed
  omega


theorem forbidden_by_period {b k d q : Nat} (hq : 1 < q)
    (at_d : (b^d+1)%q=0) (period : b^(2*d)%q=1)
    (absent : ¬ q ∣ b^k+1) : k%(2*d) ≠ d := by
  intro h
  apply absent
  apply Nat.dvd_of_mod_eq_zero
  have split : k = (k/(2*d))*(2*d)+d := by
    have hs := Nat.div_add_mod k (2*d)
    rw [Nat.mul_comm (2*d),h] at hs
    exact hs.symm
  conv => lhs; arg 1; arg 1; rw [split, Nat.pow_add]
  rw [Nat.add_mod,Nat.mul_mod,period_one period hq,Nat.one_mul,Nat.mod_mod]
  exact (Nat.add_mod _ _ _).symm.trans at_d

theorem strengthened_high_nineteen {k : Nat} (high : 256 ∣ k)
    (allowed : ∀ u : Nat, u%2=1 → u%3=2 → ¬ u ∣ 19^k+1)
    (forbidden₁ : ¬ 9509784532697089 ∣ 19^k+1)
    (forbidden₂ : ¬ 1209139201 ∣ 19^k+1) : 262144 ∣ k := by
  have h₁₃ := forbidden_by_period (d:=8192) (by decide +kernel) (by decide +kernel) (by decide +kernel) forbidden₁
  have h₁₄ := excluded_residue (d:=16384) (q:=65537) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) allowed
  have h₁₅ := forbidden_by_period (d:=32768) (by decide +kernel) (by decide +kernel) (by decide +kernel) forbidden₂
  have h₁₆ := excluded_residue (d:=65536) (q:=29616504833) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) allowed
  have h₁₇ := excluded_residue (d:=131072) (q:=52166657) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) allowed
  have h := high_nineteen high allowed
  omega

set_option maxHeartbeats 2000000 in
/-- If 256 divides the exponent of 19, then another ten factors of two are forced. -/
theorem high_nineteen_completion {a k h : ℕ} {S : Finset ℕ}
    (ha : 0 < a) (hk : 0 < k) (high : 256 ∣ k) (primes : ∀ p ∈ S, Nat.Prime p)
    (balance : let b := 2^a * (19^k * 181^h)
               (∏ q ∈ b.primeFactors, (1+q^b.factorization q)) *
                 (∏ p ∈ S, (1+p)) = (2*b) * ∏ p ∈ S, p) : 262144 ∣ k := by
  let c := 19^k * 181^h
  let D := ∏ p ∈ c.primeFactors, (1+p^c.factorization p)
  have hc : Odd c := ((by decide : Odd 19).pow).mul ((by decide : Odd 181).pow)
  have eqn : ((2^a+1)*D)*(∏ p ∈ S, (1+p)) = (2*(2^a*c)) * ∏ p ∈ S, p := by
    rw [← Core19181.sigma_power_two_times ha hc (by dsimp [c]; positivity)]
    exact balance
  have source : 19^k+1 ∣ D := by
    have p19 : Nat.Prime 19 := by norm_num
    have p181 : Nat.Prime 181 := by norm_num
    have mem : 19 ∈ c.primeFactors := Nat.mem_primeFactors.mpr
      ⟨p19, (dvd_pow_self 19 hk.ne').mul_right _, by dsimp [c]; positivity⟩
    have val : c.factorization 19 = k := by
      dsimp [c]
      rw [Nat.factorization_mul (by positivity) (by positivity), p19.factorization_pow, p181.factorization_pow]
      simp
    simpa only [val, Nat.add_comm 1 (19^k)] using
      Finset.dvd_prod_of_mem (fun p : ℕ => 1+p^c.factorization p) mem
  have bad {q : ℕ} (odd : q%2=1) (res : q%3=2) : ¬ q ∣ 19^k+1 := by
    intro hd
    obtain ⟨p, hp, pq, rem⟩ := prime_two_mod_three q res
    have ne : p ≠ 2 := by rintro rfl; omega
    exact odd_core_avoids_two_mod_three ha primes eqn hp ne rem (pq.trans (hd.trans source))
  have special := new_high_prime_exclusions (source.mul_left (2^a+1)) primes eqn
  exact strengthened_high_nineteen high (fun u h1 h2 => bad h1 h2) special.1 special.2

/-- In a unitary perfect number with repeated odd part exactly 19^k 181^h,
    every k divisible by 256 is divisible by 262144. -/
theorem high_nineteen_unitary {n k h : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hk : 2 ≤ k) (hh : 2 ≤ h)
    (core : (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
      p^n.factorization p) = 19^k * 181^h) (high : 256 ∣ k) : 262144 ∣ k := by
  have split := OMA.R_Erdos1052_erdos_1052_R2.decompose hn
  dsimp only at split
  rw [core] at split
  obtain ⟨_, _, S, _, hp, eqn, repr, _⟩ := split
  have ha : 0 < n.factorization 2 := by
    by_contra! hz
    have d19 : 19 ∣ n := by
      rw [repr]
      exact (((dvd_pow_self 19 (by omega : k ≠ 0)).mul_right (181^h)).mul_left (2^n.factorization 2)).mul_right _
    rcases OMA.R_Erdos1052_erdos_1052_R2.small_two_exponent hn (by omega) with he | he | he <;>
      rw [he] at d19 <;> norm_num at d19
  exact high_nineteen_completion ha (by omega) high (fun p hs => (hp p hs).1) eqn


/-- The two surviving exponent classes for the 19 component. -/
theorem unitary_nineteen_classes {n k h : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hk : 2 ≤ k) (hh : 2 ≤ h)
    (core : (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
      p^n.factorization p) = 19^k * 181^h) :
    (k % 4 = 2 ∧ Nat.Coprime 3710369067405 k) ∨ 262144 ∣ k := by
  rcases (unitary_core_exponents_refined hn hk hh core).1 with low | high
  · exact Or.inl low
  · exact Or.inr (high_nineteen_unitary hn hk hh core high)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R1

namespace Graham1052
theorem path_bound (g : ℕ → ℕ) (β : ℕ → ℚ) : ∀ (n : ℕ) (P : Finset ℕ), P.card = n →
    (∀ p ∈ P, 0 < p) →
    (∀ p ∈ P, g p ∈ P → g p < p) →
    (∀ p ∈ P, ∀ p' ∈ P, g p ∈ P → g p = g p' → p = p') →
    (∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p) →
    (∀ p ∈ P, g p ∈ P → (1 + 1 / ((g p : ℕ) : ℚ)) * β p ≤ β (g p)) →
    ∏ p ∈ P, (1 + 1 / (p : ℚ)) ≤ ∏ q ∈ P.filter (fun q => g q ∉ P), β q := by
  intro n
  induction n with
  | zero =>
    intro P hP _ _ _ _ _
    rw [Finset.card_eq_zero.mp hP]
    simp
  | succ n ih =>
    intro P hcard hpos hlt hinj hβ hstep
    have hne : P.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨q, hqP, hqmin⟩ : ∃ q ∈ P, ∀ p ∈ P, q ≤ p :=
      ⟨P.min' hne, Finset.min'_mem P hne, fun p hp => Finset.min'_le P p hp⟩
    have hgq : g q ∉ P := fun h => absurd (hqmin _ h) (not_le.mpr (hlt q hqP h))
    have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => by
      have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
      linarith [hβ p hp]
    have hmem : ∀ x, x ∈ P.erase q → x ∈ P := fun x hx => Finset.mem_of_mem_erase hx
    have ih' := ih (P.erase q) (by rw [Finset.card_erase_of_mem hqP, hcard]; rfl)
      (fun p hp => hpos p (hmem p hp))
      (fun p hp hg => hlt p (hmem p hp) (hmem _ hg))
      (fun p hp p' hp' hg he => hinj p (hmem p hp) p' (hmem p' hp') (hmem _ hg) he)
      (fun p hp => hβ p (hmem p hp))
      (fun p hp hg => hstep p (hmem p hp) (hmem _ hg))
    have hqL : q ∈ P.filter (fun q => g q ∉ P) := Finset.mem_filter.mpr ⟨hqP, hgq⟩
    have hrest0 : 0 ≤ ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x :=
      Finset.prod_nonneg fun x hx =>
        (hβpos x (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).1).le
    have hq0 : (0 : ℚ) ≤ 1 + 1 / (q : ℚ) := by positivity
    have key : (1 + 1 / (q : ℚ)) * ∏ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q), β x ≤
        β q * ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x := by
      by_cases hpar : ∃ p ∈ P, g p = q
      · obtain ⟨p, hpP, hpq⟩ := hpar
        have hpne : p ≠ q := by
          intro h
          have := hlt p hpP (hpq ▸ hqP)
          omega
        have hset : (P.erase q).filter (fun x => g x ∉ P.erase q) =
            insert p ((P.filter (fun q => g q ∉ P)).erase q) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_insert, not_and]
          constructor
          · rintro ⟨⟨hxq, hxP⟩, hx⟩
            by_cases hgx : g x = q
            · left
              exact (hinj p hpP x hxP (hpq ▸ hqP) (hpq.trans hgx.symm)).symm
            · right
              exact ⟨hxq, hxP, fun h => hx hgx h⟩
          · rintro (rfl | ⟨hxq, hxP, hx⟩)
            · exact ⟨⟨hpne, hpP⟩, fun h => absurd hpq h⟩
            · exact ⟨⟨hxq, hxP⟩, fun _ h => hx h⟩
        have hnotin : p ∉ (P.filter (fun q => g q ∉ P)).erase q := by
          intro h
          exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).2 (hpq ▸ hqP)
        rw [hset, Finset.prod_insert hnotin, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ hrest0
        have := hstep p hpP (hpq ▸ hqP)
        rwa [hpq] at this
      · have hset : (P.erase q).filter (fun x => g x ∉ P.erase q) =
            (P.filter (fun q => g q ∉ P)).erase q := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, not_and]
          constructor
          · rintro ⟨⟨hxq, hxP⟩, hx⟩
            exact ⟨hxq, hxP, fun h => hx (fun hgx => hpar ⟨x, hxP, hgx⟩) h⟩
          · rintro ⟨hxq, hxP, hx⟩
            exact ⟨⟨hxq, hxP⟩, fun _ h => hx h⟩
        rw [hset]
        exact mul_le_mul_of_nonneg_right (hβ q hqP) hrest0
    calc ∏ p ∈ P, (1 + 1 / (p : ℚ))
        = (1 + 1 / (q : ℚ)) * ∏ p ∈ P.erase q, (1 + 1 / (p : ℚ)) :=
          (Finset.mul_prod_erase P (fun p : ℕ => (1 + 1 / (p : ℚ))) hqP).symm
      _ ≤ (1 + 1 / (q : ℚ)) * ∏ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q), β x :=
          mul_le_mul_of_nonneg_left ih' hq0
      _ ≤ β q * ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x := key
      _ = ∏ q ∈ P.filter (fun q => g q ∉ P), β q := Finset.mul_prod_erase _ β hqL


theorem two_mul_le {c p : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : c ∣ p + 1) : 2 * c ≤ p + 1 := by
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hcop : Nat.Coprime 2 c := (Nat.coprime_primes Nat.prime_two hc).mpr (Ne.symm hc2)
  exact Nat.le_of_dvd (by omega) (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h2 hd)


end Graham1052

namespace ImprovedCore19181Forest

def B (q : ℕ) : ℚ := ((q : ℚ) + 1) / ((q : ℚ) - 1)

def weight (q : ℕ) : ℚ :=
  if q = 7 then (8/7) * ((14/13) * (104/102)) else
  if q = 13 then (14/13) * (104/102) else
  if q = 31 then (32/31) * ((62/61) * (366/364)) else
  if q = 61 then (62/61) * (366/364) else
  if q = 37 then (38/37) * ((74/73) * (438/436)) else
  if q = 73 then (74/73) * (438/436) else
  if q = 127 then (128/127) * (762/760) else
  if q = 151 then (152/151) * (1208/1206) else B q

private theorem B_anti {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) : B b ≤ B a := by
  have h₁ : (2:ℚ) ≤ a := by exact_mod_cast ha
  have h₂ : (a:ℚ) ≤ b := by exact_mod_cast hab
  unfold B
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private theorem B_step {c p : ℕ} (hc : 2 ≤ c) (hp : 2*c ≤ p+1) :
    (1+1/(c:ℚ))*B p ≤ B c := by
  have h₁ : (2:ℚ) ≤ c := by exact_mod_cast hc
  have h₂ : 2*(c:ℚ) ≤ p+1 := by exact_mod_cast hp
  have e : 1+1/(c:ℚ)=((c:ℚ)+1)/c := by field_simp
  unfold B
  rw [e, div_mul_div_comm, div_le_div_iff₀ (by nlinarith) (by linarith)]
  nlinarith [mul_nonneg (by linarith : 0 ≤ (c:ℚ)+1) (by linarith : 0 ≤ (p:ℚ)+1-2*c)]

theorem weight_bounds {p : ℕ} (hp : 2 ≤ p) : 1+1/(p:ℚ) ≤ weight p ∧ weight p ≤ B p := by
  by_cases h7 : p = 7
  · subst p; norm_num [weight, B]
  by_cases h13 : p = 13
  · subst p; norm_num [weight, B]
  by_cases h31 : p = 31
  · subst p; norm_num [weight, B]
  by_cases h61 : p = 61
  · subst p; norm_num [weight, B]
  by_cases h37 : p = 37
  · subst p; norm_num [weight, B]
  by_cases h73 : p = 73
  · subst p; norm_num [weight, B]
  by_cases h127 : p = 127
  · subst p; norm_num [weight, B]
  by_cases h151 : p = 151
  · subst p; norm_num [weight, B]
  simp only [weight, if_neg h7, if_neg h13, if_neg h31, if_neg h61, if_neg h37, if_neg h73, if_neg h127, if_neg h151, le_refl, and_true, B]
  have h₁ : (2:ℚ) ≤ p := by exact_mod_cast hp
  have e : 1+1/(p:ℚ)=((p:ℚ)+1)/p := by field_simp
  rw [e, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem weight_step {c p : ℕ} (hc : 2 ≤ c) (pp : p.Prime) (hp : 2*c ≤ p+1)
    (hd : c ∣ p+1) : (1+1/(c:ℚ))*weight p ≤ weight c := by
  have more (a) (ha : 2 ≤ a) (hle : a ≤ p) := (weight_bounds pp.two_le).2.trans (B_anti ha hle)
  by_cases h7 : c = 7
  · subst c
    by_cases special : p = 13
    · subst p; norm_num [weight]
    have large : 27 ≤ p := by
      by_contra! small
      obtain ⟨d, he⟩ := hd
      have dl : d < 6 := by omega
      let i : Fin 6 := ⟨d, dl⟩
      have ep : 7*d-1=p := by omega
      have cert : ∀ j : Fin 6, let v := 7*j.val-1; 14 ≤ v+1 → v<27 → v.Prime → v=13 := by decide
      have cc := cert i
      change 14 ≤ 7*d-1+1 → 7*d-1<27 → (7*d-1).Prime → _ at cc
      rw [ep] at cc
      exact special (cc hp small pp)
    have bound := more 27 (by decide) large
    norm_num [B] at bound
    change (1+1/7 : ℚ)*weight p ≤ (8/7) * ((14/13) * (104/102))
    linarith
  by_cases h13 : c = 13
  · subst c
    have large : 103 ≤ p := by
      by_contra! small
      obtain ⟨d, he⟩ := hd
      have dl : d < 10 := by omega
      let i : Fin 10 := ⟨d, dl⟩
      have ep : 13*d-1=p := by omega
      have cert : ∀ j : Fin 10, let v := 13*j.val-1; 26 ≤ v+1 → v<103 → v.Prime → False := by decide
      have cc := cert i
      change 26 ≤ 13*d-1+1 → 13*d-1<103 → (13*d-1).Prime → _ at cc
      rw [ep] at cc
      exact cc hp small pp
    have bound := more 103 (by decide) large
    norm_num [B] at bound
    change (1+1/13 : ℚ)*weight p ≤ (14/13) * (104/102)
    linarith
  by_cases h31 : c = 31
  · subst c
    by_cases special : p = 61
    · subst p; norm_num [weight]
    have large : 433 ≤ p := by
      by_contra! small
      obtain ⟨d, he⟩ := hd
      have dl : d < 16 := by omega
      let i : Fin 16 := ⟨d, dl⟩
      have ep : 31*d-1=p := by omega
      have cert : ∀ j : Fin 16, let v := 31*j.val-1; 62 ≤ v+1 → v<433 → v.Prime → v=61 := by decide
      have cc := cert i
      change 62 ≤ 31*d-1+1 → 31*d-1<433 → (31*d-1).Prime → _ at cc
      rw [ep] at cc
      exact special (cc hp small pp)
    have bound := more 433 (by decide) large
    norm_num [B] at bound
    change (1+1/31 : ℚ)*weight p ≤ (32/31) * ((62/61) * (366/364))
    linarith
  by_cases h61 : c = 61
  · subst c
    have large : 365 ≤ p := by
      by_contra! small
      obtain ⟨d, he⟩ := hd
      have dl : d < 8 := by omega
      let i : Fin 8 := ⟨d, dl⟩
      have ep : 61*d-1=p := by omega
      have cert : ∀ j : Fin 8, let v := 61*j.val-1; 122 ≤ v+1 → v<365 → v.Prime → False := by decide
      have cc := cert i
      change 122 ≤ 61*d-1+1 → 61*d-1<365 → (61*d-1).Prime → _ at cc
      rw [ep] at cc
      exact cc hp small pp
    have bound := more 365 (by decide) large
    norm_num [B] at bound
    change (1+1/61 : ℚ)*weight p ≤ (62/61) * (366/364)
    linarith
  by_cases h37 : c = 37
  · subst c
    by_cases special : p = 73
    · subst p; norm_num [weight]
    have large : 443 ≤ p := by
      by_contra! small
      obtain ⟨d, he⟩ := hd
      have dl : d < 14 := by omega
      let i : Fin 14 := ⟨d, dl⟩
      have ep : 37*d-1=p := by omega
      have cert : ∀ j : Fin 14, let v := 37*j.val-1; 74 ≤ v+1 → v<443 → v.Prime → v=73 := by decide
      have cc := cert i
      change 74 ≤ 37*d-1+1 → 37*d-1<443 → (37*d-1).Prime → _ at cc
      rw [ep] at cc
      exact special (cc hp small pp)
    have bound := more 443 (by decide) large
    norm_num [B] at bound
    change (1+1/37 : ℚ)*weight p ≤ (38/37) * ((74/73) * (438/436))
    linarith
  by_cases h73 : c = 73
  · subst c
    have large : 437 ≤ p := by
      by_contra! small
      obtain ⟨d, he⟩ := hd
      have dl : d < 8 := by omega
      let i : Fin 8 := ⟨d, dl⟩
      have ep : 73*d-1=p := by omega
      have cert : ∀ j : Fin 8, let v := 73*j.val-1; 146 ≤ v+1 → v<437 → v.Prime → False := by decide
      have cc := cert i
      change 146 ≤ 73*d-1+1 → 73*d-1<437 → (73*d-1).Prime → _ at cc
      rw [ep] at cc
      exact cc hp small pp
    have bound := more 437 (by decide) large
    norm_num [B] at bound
    change (1+1/73 : ℚ)*weight p ≤ (74/73) * (438/436)
    linarith
  by_cases h127 : c = 127
  · subst c
    have large : 761 ≤ p := by
      by_contra! small
      obtain ⟨d, he⟩ := hd
      have dl : d < 8 := by omega
      let i : Fin 8 := ⟨d, dl⟩
      have ep : 127*d-1=p := by omega
      have cert : ∀ j : Fin 8, let v := 127*j.val-1; 254 ≤ v+1 → v<761 → v.Prime → False := by decide
      have cc := cert i
      change 254 ≤ 127*d-1+1 → 127*d-1<761 → (127*d-1).Prime → _ at cc
      rw [ep] at cc
      exact cc hp small pp
    have bound := more 761 (by decide) large
    norm_num [B] at bound
    change (1+1/127 : ℚ)*weight p ≤ (128/127) * (762/760)
    linarith
  by_cases h151 : c = 151
  · subst c
    have large : 1207 ≤ p := by
      by_contra! small
      obtain ⟨d, he⟩ := hd
      have dl : d < 10 := by omega
      let i : Fin 10 := ⟨d, dl⟩
      have ep : 151*d-1=p := by omega
      have cert : ∀ j : Fin 10, let v := 151*j.val-1; 302 ≤ v+1 → v<1207 → v.Prime → False := by decide
      have cc := cert i
      change 302 ≤ 151*d-1+1 → 151*d-1<1207 → (151*d-1).Prime → _ at cc
      rw [ep] at cc
      exact cc hp small pp
    have bound := more 1207 (by decide) large
    norm_num [B] at bound
    change (1+1/151 : ℚ)*weight p ≤ (152/151) * (1208/1206)
    linarith
  have eq : weight c = B c := by simp [weight, h7, h13, h31, h61, h37, h73, h127, h151]
  rw [eq]
  exact (mul_le_mul_of_nonneg_left (weight_bounds pp.two_le).2 (by positivity)).trans (B_step hc hp)

end ImprovedCore19181Forest

namespace ImprovedCore19181Forest

theorem forest_bound (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (unique : ∀ q ∈ P, ∀ p ∈ P, ∀ r ∈ P, q ∣ p+1 → q ∣ r+1 → p=r) :
    ∏ p ∈ P, (1+1/(p:ℚ)) ≤ ∏ t ∈ P.filter (fun t => ∀ q ∈ P, ¬q ∣ t+1), weight t := by
  classical
  let g (p : ℕ) := if h : ∃ q ∈ P, q ∣ p+1 then h.choose else 0
  have gmem {p : ℕ} : g p ∈ P ↔ ∃ q ∈ P, q ∣ p+1 := by
    by_cases h : ∃ q ∈ P, q ∣ p+1
    · exact ⟨fun _ => h, fun _ => by simpa [g, h] using h.choose_spec.1⟩
    · have not0 : 0 ∉ P := fun hx => Nat.not_prime_zero (hP _ hx).1
      simp [g, h, not0]
  have divisor {p : ℕ} (h : g p ∈ P) : g p ∣ p+1 := by
    have e := gmem.mp h
    simpa [g, e] using e.choose_spec.2
  have final : P.filter (fun p => g p ∉ P) = P.filter (fun p => ∀q ∈ P, ¬q ∣ p+1) := by
    ext p
    simp only [Finset.mem_filter, gmem, not_exists, not_and]
  rw [← final]
  apply Graham1052.path_bound g weight P.card P rfl (fun p hp => (hP p hp).1.pos)
  · intro p hp hg
    have H := Graham1052.two_mul_le (hP _ hg).1 (hP _ hg).2 (hP _ hp).1 (hP _ hp).2 (divisor hg)
    have := (hP _ hg).1.two_le
    omega
  · intro p hp r hr hg eq
    exact unique _ hg p hp r hr (divisor hg) (eq ▸ divisor (p := r) (eq ▸ hg))
  · exact fun p hp => (weight_bounds (hP p hp).1.two_le).1
  · intro p hp hg
    exact weight_step (hP _ hg).1.two_le (hP p hp).1
      (Graham1052.two_mul_le (hP _ hg).1 (hP _ hg).2 (hP _ hp).1 (hP _ hp).2 (divisor hg)) (divisor hg)

end ImprovedCore19181Forest

namespace ImprovedCore19181Forest
open Finset

private theorem geo_le (N : ℕ) (r : ℚ) (hr : 0 ≤ r) (hr' : r < 1) :
    (∑ i ∈ range N, r^i) ≤ 1 / (1-r) := by
  apply (le_div_iff₀ (by linarith)).mpr
  rw [geom_sum_mul_neg]
  linarith [pow_nonneg hr N]

private def shift (t : ℕ × ℕ × ℕ) : ℕ := 2*4^t.1*19^t.2.1*181^t.2.2

private theorem grid_bound (N : ℕ) :
    ∑ t ∈ range N ×ˢ (range N ×ˢ range N), 1 / (shift t : ℚ) ≤
      (2/3 : ℚ)*(19/18)*(181/180) := by
  let A (r : ℚ) := ∑ i ∈ range N, r^i
  have aux : ∀ t : ℕ × ℕ × ℕ, 1 / (shift t : ℚ) =
      (1/2)*(1/4)^t.1*(1/19)^t.2.1*(1/181)^t.2.2 := by
    intro t
    simp [shift, div_eq_mul_inv, mul_inv_rev, inv_pow]
    ring
  simp_rw [aux]
  rw [Finset.sum_product]
  simp_rw [Finset.sum_product]
  change ∑ i ∈ range N, ∑ j ∈ range N, ∑ k ∈ range N,
    (1/2:ℚ)*(1/4)^i*(1/19)^j*(1/181)^k ≤ _
  have h4 := geo_le N (1/4) (by norm_num) (by norm_num)
  have h19 := geo_le N (1/19) (by norm_num) (by norm_num)
  have h181 := geo_le N (1/181) (by norm_num) (by norm_num)
  have h := mul_le_mul_of_nonneg_left h4 (by norm_num : (0:ℚ) ≤ 1/2)
  have h' := mul_le_mul h h19 (by positivity) (by norm_num)
  have h'' := mul_le_mul h' h181 (by positivity) (by norm_num)
  calc
    _ = ((1/2)*A (1/4)*A (1/19))*A (1/181) := by
      unfold A
      simp_rw [← Finset.mul_sum]
      simp_rw [← Finset.sum_mul]
      simp_rw [← Finset.mul_sum]
      simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ ≤ _ := le_trans h'' (by norm_num)

private theorem smooth_mass (P : Finset ℕ)
    (hs : ∀ s ∈ P, ∃ i j k : ℕ, s = 2*4^i*19^j*181^k) :
    ∑ s ∈ P, 1/(s:ℚ) ≤ (2/3 : ℚ)*(19/18)*(181/180) := by
  let N := P.sup id + 1
  have sub : P ⊆ ((range N) ×ˢ (range N ×ˢ range N)).image shift := by
    intro s h
    obtain ⟨i,j,k,e⟩ := hs s h
    have b : s < N := Nat.lt_succ_of_le (Finset.le_sup (f:=id) h)
    have i1 : i < 4^i := Nat.lt_pow_self (by decide)
    have j1 : j < 19^j := Nat.lt_pow_self (by decide)
    have k1 : k < 181^k := Nat.lt_pow_self (by decide)
    have i2 : 4^i ≤ s := Nat.le_of_dvd (by rw [e]; positivity)
      (by rw [e]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)
    have j2 : 19^j ≤ s := Nat.le_of_dvd (by rw [e]; positivity)
      (by rw [e]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
    have k2 : 181^k ≤ s := Nat.le_of_dvd (by rw [e]; positivity)
      (by rw [e]; exact dvd_mul_left _ _)
    apply Finset.mem_image.mpr
    exact ⟨(i,j,k), by simp only [mem_product, mem_range]; omega, e.symm⟩
  apply (Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)).trans
  apply (Finset.sum_image_le_of_nonneg (fun _ _ => by positivity)).trans
  exact grid_bound N

private def lows : Finset ℕ := {2,8,32,38,128,152,362}

private theorem lowrep : ∀ s ∈ lows, ∃ i j k : ℕ, s = 2*4^i*19^j*181^k := by
  intro s h
  simp [lows] at h
  rcases h with h|h|h|h|h|h|h <;> subst s
  · exact ⟨0,0,0,rfl⟩
  · exact ⟨1,0,0,rfl⟩
  · exact ⟨2,0,0,rfl⟩
  · exact ⟨0,1,0,rfl⟩
  · exact ⟨3,0,0,rfl⟩
  · exact ⟨1,1,0,rfl⟩
  · exact ⟨0,0,1,rfl⟩

def tailMass : ℚ :=
  (2/3)*(19/18)*(181/180) -(1/2+1/8+1/32+1/38+1/128+1/152+1/362)

theorem smooth_tail_mass (P : Finset ℕ)
    (big : ∀ p ∈ P, 512 ≤ p+1)
    (smooth : ∀ p ∈ P, ∃ i j k : ℕ, p+1 = 2*4^i*19^j*181^k) :
    ∑ p ∈ P, 1/((p:ℚ)+1) ≤ tailMass := by
  let D := P.image (fun p => p+1)
  have hdis : Disjoint D lows := by
    apply disjoint_left.mpr
    intro s hds hlow
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hds
    have hb := big p hp
    simp [lows] at hlow
    omega
  have hm := smooth_mass (D ∪ lows) (by
    intro s hs
    rcases mem_union.mp hs with h|h
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp h
      exact smooth p hp
    · exact lowrep s h)
  rw [sum_union hdis] at hm
  dsimp [D] at hm
  rw [sum_image (by intro a _ b _ e; exact Nat.add_right_cancel e)] at hm
  norm_num [lows] at hm
  unfold tailMass
  norm_num
  linarith

private theorem bernoulli (P : Finset ℕ) (x : ℕ → ℚ)
    (hn : ∀ p ∈ P, 0 ≤ x p) (hl : ∀ p ∈ P, x p ≤ 1) :
    1-∑ p ∈ P, x p ≤ ∏ p ∈ P, (1-x p) := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    rw [sum_insert hp, prod_insert hp]
    have zp := hn p (mem_insert_self ..)
    have op := hl p (mem_insert_self ..)
    have ss := sum_nonneg (s:=S) (f:=x) (fun i hi => hn i (mem_insert_of_mem hi))
    have bound := ih (fun i hi => hn i (mem_insert_of_mem hi)) (fun i hi => hl i (mem_insert_of_mem hi))
    have step := mul_le_mul_of_nonneg_left bound (sub_nonneg.mpr op)
    nlinarith [mul_nonneg zp ss]

theorem smooth_tail_product (P : Finset ℕ)
    (big : ∀ p ∈ P, 512 ≤ p+1)
    (smooth : ∀ p ∈ P, ∃ i j k : ℕ, p+1 = 2*4^i*19^j*181^k) :
    ∏ p ∈ P, ((p:ℚ)+1)/((p:ℚ)-1) ≤ 1/(1-2*tailMass) := by
  have hm := smooth_tail_mass P big smooth
  let x (p : ℕ) : ℚ := 2/((p:ℚ)+1)
  have bn := bernoulli P x (fun p _ => by dsimp [x]; positivity) (by
    intro p hp
    have b : (512:ℚ) ≤ (p:ℚ)+1 := by exact_mod_cast big p hp
    dsimp [x]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith)
  have mass : ∑ p ∈ P, x p ≤ 2*tailMass := by
    apply (le_trans ?_ (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℚ) ≤ 2)))
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p _
    dsimp [x]
    ring_nf
    rfl
  have pos : (0:ℚ) < 1-2*tailMass := by norm_num [tailMass]
  have hpos : 1-2*tailMass ≤ ∏ p ∈ P, (1-x p) := le_trans (by linarith) bn
  calc
    _ = ∏ p ∈ P, (1-x p)⁻¹ := by
      apply Finset.prod_congr rfl
      intro p hp
      have b : (512:ℚ) ≤ (p:ℚ)+1 := by exact_mod_cast big p hp
      dsimp [x]
      field_simp
      ring
    _ = _ := Finset.prod_inv_distrib _
    _ ≤ _ := by simpa [one_div] using one_div_le_one_div_of_le pos hpos

end ImprovedCore19181Forest

namespace ImprovedCore19181Forest

def smallTerminals : Finset ℕ := {7,31,37,127,151}

set_option maxRecDepth 3000 in
theorem low_classification {p i j k : ℕ} (pp : p.Prime) (lo : p+1 < 512)
    (shape : p+1 = 2*4^i*19^j*181^k) : p ∈ smallTerminals := by
  have mono {a b c : ℕ} (ha : a ≤ i) (hb : b ≤ j) (hc : c ≤ k) :
        2*4^a*19^b*181^c ≤ p+1 := by rw [shape]; gcongr <;> decide
  have hi : i < 4 := by
    by_contra! f
    have z := mono f (Nat.zero_le j) (Nat.zero_le k)
    omega
  have hj : j < 2 := by
    by_contra! f
    have z := mono (Nat.zero_le i) f (Nat.zero_le k)
    omega
  have hk : k < 2 := by
    by_contra! f
    have z := mono (Nat.zero_le i) (Nat.zero_le j) f
    omega
  have cert : ∀ a : Fin 4, ∀ b c : Fin 2, let n := 2*4^a.val*19^b.val*181^c.val-1;
      n+1 < 512 → n.Prime → n ∈ smallTerminals := by decide +kernel
  have endp := cert ⟨i,hi⟩ ⟨j,hj⟩ ⟨k,hk⟩
  change 2*4^i*19^j*181^k-1+1 < 512 → (2*4^i*19^j*181^k-1).Prime → _ at endp
  simpa only [← shape, Nat.add_sub_cancel] using endp
    (by rw [← shape]; omega) (by rw [← shape]; simpa using pp)

private theorem head_prod : ∏ p ∈ smallTerminals, weight p = (79691776/56488705 : ℚ) := by
  norm_num [smallTerminals, weight, Finset.prod_insert, Finset.prod_singleton]

theorem forest_budget (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (unique : ∀ q ∈ P, ∀ p ∈ P, ∀ r ∈ P, q ∣ p+1 → q ∣ r+1 → p=r)
    (shape : ∀ p ∈ P, (∀ q ∈ P, ¬q ∣ p+1) → ∃ i j k : ℕ, p+1 = 2*4^i*19^j*181^k)
    (tail : ∀ R : Finset ℕ, (∀ p ∈ R, 512 ≤ p+1 ∧ ∃ i j k : ℕ, p+1 = 2*4^i*19^j*181^k) →
      (∏ p ∈ R, B p) ≤ (267416640/263194933 : ℚ)) :
    ∏ p ∈ P, (1+1/(p:ℚ)) < (359/250 : ℚ) := by
  classical
  let T := P.filter (fun t => ∀q ∈ P, ¬q ∣ t+1)
  let L := T.filter (fun p => p+1 < 512)
  let U := T.filter (fun p => ¬p+1 < 512)
  have properties {p} (ht : p ∈ T) : p.Prime ∧ ∃ i j k : ℕ, p+1 = 2*4^i*19^j*181^k := by
    obtain ⟨hp, hc⟩ := Finset.mem_filter.mp ht
    exact ⟨(hP p hp).1, shape p hp hc⟩
  have sub : L ⊆ smallTerminals := by
    intro p hp
    obtain ⟨ht, hl⟩ := Finset.mem_filter.mp hp
    obtain ⟨pp, i, j, k, h⟩ := properties ht
    exact low_classification pp hl h
  have positive (p) (hp : 2 ≤ p) : 1 ≤ weight p := by
    have h := (weight_bounds hp).1
    linarith [show (0:ℚ) ≤ 1/p by positivity]
  have low : ∏ p ∈ L, weight p ≤ 79691776/56488705 := by
    rw [← head_prod]
    apply Finset.prod_le_prod_of_subset_of_one_le sub
    · intro p hp
      exact zero_le_one.trans (positive p (properties (Finset.mem_filter.mp hp).1).1.two_le)
    · intro p hp _
      apply positive
      simp only [smallTerminals, Finset.mem_insert, Finset.mem_singleton] at hp
      omega
  have upper := tail U (by
    intro p hp
    obtain ⟨ht,hsize⟩ := Finset.mem_filter.mp hp
    exact ⟨by omega, (properties ht).2⟩)
  have wu : ∏ p ∈ U, weight p ≤ 267416640/263194933 := by
    refine le_trans (Finset.prod_le_prod ?_ ?_) upper
    · exact fun p hp => zero_le_one.trans (positive p (properties (Finset.mem_filter.mp hp).1).1.two_le)
    · exact fun p hp => (weight_bounds (properties (Finset.mem_filter.mp hp).1).1.two_le).2
  have posU : 0 ≤ ∏ p ∈ U, weight p := Finset.prod_nonneg fun p hp =>
    zero_le_one.trans (positive p (properties (Finset.mem_filter.mp hp).1).1.two_le)
  have eq : (∏ p ∈ L, weight p)*(∏ p ∈ U, weight p) = ∏ p ∈ T, weight p :=
    Finset.prod_filter_mul_prod_filter_not T (fun p => p+1<512) weight
  calc ∏ p ∈ P, (1+1/(p:ℚ)) ≤ ∏ p ∈ T, weight p := forest_bound P hP unique
    _ = _ := eq.symm
    _ ≤ _ := mul_le_mul low wu posU (by norm_num)
    _ < (359/250 : ℚ) := by norm_num

end ImprovedCore19181Forest

namespace ImprovedCore19181Forest

theorem forest_budget_closed (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (unique : ∀ q ∈ P, ∀ p ∈ P, ∀ r ∈ P, q ∣ p+1 → q ∣ r+1 → p=r)
    (shape : ∀ p ∈ P, (∀ q ∈ P, ¬q ∣ p+1) → ∃ i j k : ℕ, p+1 = 2*4^i*19^j*181^k) :
    ∏ p ∈ P, (1+1/(p:ℚ)) < (359/250 : ℚ) := by
  apply forest_budget P hP unique shape
  intro R h
  have est := smooth_tail_product R (fun p hp => (h p hp).1) (fun p hp => (h p hp).2)
  exact le_trans est (by norm_num [tailMass])

end ImprovedCore19181Forest

namespace Core19181Terminal

private theorem simple_multiplicity {S : Finset ℕ} {u v r : ℕ}
    (primes : ∀ p ∈ S, Nat.Prime p) (hr : r.Prime) (cop : r.Coprime v)
    (balance : u * (∏ p ∈ S, (1 + p)) = v * ∏ p ∈ S, p) :
    (r ∣ u * (∏ p ∈ S, (1 + p)) → r ∈ S) ∧
    ¬ r * r ∣ u * (∏ p ∈ S, (1 + p)) := by
  rw [balance]
  constructor
  · intro hd
    obtain ⟨p, hp, hdiv⟩ := (hr.prime.dvd_finsetProd_iff (fun p : ℕ => p)).mp
      (cop.dvd_of_dvd_mul_left hd)
    rwa [(Nat.prime_dvd_prime_iff_eq hr (primes p hp)).mp hdiv]
  · intro hd
    have squarefree : Squarefree (∏ p ∈ S, p) :=
      Finset.squarefree_prod_of_pairwise_isCoprime
        (fun p hp q hq ne => Nat.coprime_iff_isRelPrime.mp
          ((Nat.coprime_primes (primes p hp) (primes q hq)).mpr ne))
        (fun p hp => (primes p hp).squarefree)
    exact (Nat.squarefree_iff_prime_squarefree.mp squarefree r hr)
      (by simpa only [pow_two] using (cop.mul_left cop).dvd_of_dvd_mul_left hd)


private theorem capacity {a k h u : ℕ} {S : Finset ℕ}
    (primes : ∀ p ∈ S, Nat.Prime p)
    (balance : u * (∏ p ∈ S, (1 + p)) = (2 * (2^a * (19^k * 181^h))) * ∏ p ∈ S, p)
    (r : ℕ) (hr : r.Prime) (hc : r.Coprime (2 * (19 * 181))) :
    (r ∣ u * (∏ p ∈ S, (1 + p)) → r ∈ S) ∧ ¬ r * r ∣ u * (∏ p ∈ S, (1 + p)) := by
  obtain ⟨h2, hrest⟩ := Nat.coprime_mul_iff_right.mp hc
  obtain ⟨h19, h181⟩ := Nat.coprime_mul_iff_right.mp hrest
  exact simple_multiplicity primes hr
    (h2.mul_right ((h2.pow_right a).mul_right ((h19.pow_right k).mul_right (h181.pow_right h))))
    balance

private theorem two_shifts {S : Finset ℕ} {p q r : ℕ} (hp : p ∈ S) (hq : q ∈ S)
    (hne : p ≠ q) (hdp : r ∣ 1 + p) (hdq : r ∣ 1 + q) :
    r * r ∣ ∏ s ∈ S, (1 + s) := by
  have sub : ({p, q} : Finset ℕ) ⊆ S := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hp
    · rwa [Finset.mem_singleton.mp hx]
  have both := Finset.prod_dvd_prod_of_subset _ _ (fun s : ℕ => 1 + s) sub
  rw [Finset.prod_pair hne] at both
  exact (mul_dvd_mul hdp hdq).trans both

private theorem supported {m : ℕ} (h0 : 0 < m)
    (hm : ∀ r, Nat.Prime r → r ∣ m → r = 2 ∨ r = 19 ∨ r = 181) :
    ∃ v i k : ℕ, m = 2^v * 19^i * 181^k := by
  induction m using induction_on_primes with
  | zero => omega
  | one => exact ⟨0,0,0,by norm_num⟩
  | prime_mul p n hp ih =>
    obtain ⟨v,i,k,h⟩ := ih (by by_contra! hn; simp [show n = 0 by omega] at h0)
      (fun r hr hd => hm r hr (hd.mul_left p))
    rcases hm p hp (dvd_mul_right p n) with rfl | rfl | rfl
    · exact ⟨v+1,i,k,by rw [h,pow_succ]; ring⟩
    · exact ⟨v,i+1,k,by rw [h,pow_succ]; ring⟩
    · exact ⟨v,i,k+1,by rw [h,pow_succ]; ring⟩

theorem terminal_form {a k h u q p : ℕ} {S : Finset ℕ}
    (primes : ∀ r ∈ S, Nat.Prime r)
    (balance : u * (∏ r ∈ S, (1+r)) = (2*(2^a*(19^k*181^h))) * ∏ r ∈ S, r)
    (hq : q ∈ S) (hqu : q ∣ u) (hqmod : q % 3 = 2)
    (hp : p ∈ (S.erase q).erase 3)
    (terminal : ∀ r ∈ (S.erase q).erase 3, ¬ r ∣ p+1) :
    ∃ j i l : ℕ, p+1 = 2*4^j*19^i*181^l := by
  have hmem := Finset.mem_erase.mp hp
  obtain ⟨hpq, hps⟩ := Finset.mem_erase.mp hmem.2
  have hp3 := hmem.1
  have pprime := primes p hps
  have cap := capacity primes balance
  have cp {r : ℕ} (hr : Nat.Prime r) (r2 : r ≠ 2) (r19 : r ≠ 19) (r181 : r ≠ 181) :
      r.Coprime (2*(19*181)) := by
    rw [Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right]
    exact ⟨(Nat.coprime_primes hr Nat.prime_two).mpr r2,
      (Nat.coprime_primes hr (by norm_num : Nat.Prime 19)).mpr r19,
      (Nat.coprime_primes hr (by norm_num : Nat.Prime 181)).mpr r181⟩
  have shift := Finset.dvd_prod_of_mem (fun r : ℕ => 1+r) hps
  have no3 : ¬ 3 ∣ p+1 := by
    intro d
    exact (cap 3 Nat.prime_three (by decide)).2 ((two_shifts hps hq hpq
      (by omega : 3 ∣ 1+p) (by omega : 3 ∣ 1+q)).mul_left u)
  have noc3 : ¬ 3 ∣ p := fun d => hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pprime).mp d).symm
  obtain ⟨v,i,l,eq⟩ := supported (m:=p+1) (by omega) (by
    intro r hr d
    by_contra! hn
    have dc := (show r ∣ 1+p by simpa only [Nat.add_comm] using d).trans shift
    have c := cap r hr (cp hr hn.1 hn.2.1 hn.2.2)
    have rs := c.1 (dc.mul_left u)
    have rq : r ≠ q := fun e => c.2 (mul_dvd_mul (e ▸ hqu) dc)
    have r3 : r ≠ 3 := fun e => no3 (e ▸ d)
    exact terminal r (Finset.mem_erase.mpr ⟨r3,Finset.mem_erase.mpr ⟨rq,rs⟩⟩) d)
  have u19 : 19^i ≡ 1 [MOD 3] := by simpa using (show 19 ≡ 1 [MOD 3] by decide).pow i
  have u181 : 181^l ≡ 1 [MOD 3] := by simpa using (show 181 ≡ 1 [MOD 3] by decide).pow l
  have product : p+1 ≡ 2^v [MOD 3] := by
    rw [eq]
    simpa using ((Nat.ModEq.refl (2^v)).mul u19).mul u181
  have odd : v % 2 = 1 := by
    by_contra! he
    have hv : v = 2*(v/2) := by omega
    have pow : 2^v ≡ 1 [MOD 3] := by
      rw [hv,pow_mul]
      simpa using (show 2^2 ≡ 1 [MOD 3] by decide).pow (v/2)
    exact noc3 (Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel' 1 (product.trans pow)))
  refine ⟨v/2,i,l,?_⟩
  calc
    p+1 = 2^v*19^i*181^l := eq
    _ = 2*(2^2)^(v/2)*19^i*181^l := by
      rw [← pow_mul,← pow_succ']
      congr 3
      omega
    _ = _ := by norm_num

end Core19181Terminal

namespace Core19181Terminal

private theorem pow_residue (m d a : ℕ) (period : 2^d ≡ 1 [MOD m]) :
    2^a ≡ 2^(a%d) [MOD m] := by
  have h := period.pow (a/d)
  have e : 2^a = 2^(a%d) * (2^d)^(a/d) := by
    rw [← pow_mul,← pow_add,Nat.mod_add_div]
  rw [e]
  simpa using (Nat.ModEq.refl (2^(a%d))).mul h

theorem small_seed_alternatives {q a : ℕ} (hq : q.Prime) (ho : q ≠ 2)
    (hr : q%3=2) (hd : q∣2^a+1) (ha : Even a) : q=5 ∨ q=17 ∨ 29≤q := by
  by_contra! hn
  obtain ⟨hn5,hn17,hbound⟩ := hn
  have exclude {m d : ℕ} (period : 2^d ≡ 1 [MOD m]) (hm : m ∣ 2^a+1) :
      m ∣ 2^(a%d)+1 := by
    apply Nat.modEq_zero_iff_dvd.mp
    exact ((pow_residue m d a period).symm.add_right 1).trans hm.modEq_zero_nat
  have qlist : q=11 ∨ q=23 := by interval_cases q <;> first | omega | norm_num at hq
  rcases qlist with rfl|rfl
  · have H := exclude (d:=10) (by decide) hd
    obtain ⟨t,ht⟩ := ha
    have r : a%10=0 ∨ a%10=2 ∨ a%10=4 ∨ a%10=6 ∨ a%10=8 := by omega
    rcases r with h|h|h|h|h <;> rw [h] at H <;> norm_num at H
  · have H := exclude (d:=11) (by decide) hd
    have bound := Nat.mod_lt a (by decide : 0 < 11)
    generalize a%11 = s at H bound
    interval_cases s <;> norm_num at H

theorem five_seed_residue {a : ℕ} (hd : 5 ∣ 2^a+1) : a%4=2 := by
  have h := (((pow_residue 5 4 a (by decide)).symm.add_right 1).trans hd.modEq_zero_nat)
  have d := Nat.modEq_zero_iff_dvd.mp h
  have bound := Nat.mod_lt a (by decide : 0<4)
  generalize a%4 = s at bound d ⊢
  interval_cases s <;> norm_num at *

theorem five_not_dvd_exponent {a : ℕ} (hd : 5 ∣ 2^a+1) (h25 : ¬25 ∣ 2^a+1) : ¬5 ∣ a := by
  intro h
  have r4 := five_seed_residue hd
  have r : a%20 = 10 := by omega
  have t := (pow_residue 25 20 a (by decide)).add_right 1
  rw [r] at t
  have u : 2^10+1 ≡ 0 [MOD 25] := by decide
  exact h25 (Nat.modEq_zero_iff_dvd.mp (t.trans u))

end Core19181Terminal

/-! A numerical obstruction for the repeated-prime core 19,181. -/

namespace Core19181High

private theorem oddCoreSum {k h : ℕ} (hk : 0 < k) (hh : 0 < h) :
    let c : ℕ := 19^k*181^h
    (∏ p ∈ c.primeFactors, (1+p^c.factorization p)) = (1+19^k)*(1+181^h) := by
  dsimp only
  have p19 : Nat.Prime 19 := by norm_num
  have p181 : Nat.Prime 181 := by norm_num
  have n19 : (19:ℕ)^k ≠ 0 := by positivity
  have n181 : (181:ℕ)^h ≠ 0 := by positivity
  rw [Nat.primeFactors_mul n19 n181, Nat.primeFactors_prime_pow hk.ne' p19,
    Nat.primeFactors_prime_pow hh.ne' p181, Finset.singleton_union,
    Finset.prod_pair (by decide : (19:ℕ) ≠ 181)]
  rw [Nat.factorization_mul n19 n181, p19.factorization_pow, p181.factorization_pow]
  simp

/-- A tail of abundance at most 359/250 cannot supply the ratio needed after
extracting 3 and any prime at least 29 from a completion at the 19,181 core. -/
theorem no_completion_of_tail {a k h q : ℕ} {S : Finset ℕ} (ha : 8 ≤ a)
    (hk : 2 ≤ k) (hh : 2 ≤ h) (hq : 29 ≤ q) (h3S : 3 ∈ S) (hqS : q ∈ S)
    (primes : ∀ p ∈ S, Nat.Prime p)
    (tail : (∏ p ∈ (S.erase q).erase 3, (1 + 1 / (p:ℚ))) ≤ 359/250)
    (balance : let b := 2^a * (19^k * 181^h)
               (∏ r ∈ b.primeFactors, (1+r^b.factorization r)) *
               (∏ p ∈ S, (1+p)) = (2*b) * ∏ p ∈ S, p) : False := by
  dsimp only at balance
  have hodd : Odd (19^k*181^h : ℕ) :=
    ((by decide : Odd 19).pow).mul ((by decide : Odd 181).pow)
  rw [Core19181.sigma_power_two_times (by omega) hodd (by positivity),
    oddCoreSum (by omega) (by omega)] at balance
  have num : ((2:ℚ)^a+1)*((1+(19:ℚ)^k)*(1+(181:ℚ)^h)) *
        (∏ p ∈ S, (1+(p:ℚ))) =
      (2*((2:ℚ)^a*((19:ℚ)^k*(181:ℚ)^h))) * ∏ p ∈ S, (p:ℚ) := by
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one,
      Nat.cast_prod] using congrArg (Nat.cast : ℕ → ℚ) balance
  have pos : (0:ℚ) < ∏ p ∈ S, (p:ℚ) :=
    Finset.prod_pos fun p hp => by exact_mod_cast (primes p hp).pos
  have ratios : (∏ p ∈ S, (1+1/(p:ℚ))) =
      (∏ p ∈ S, (1+(p:ℚ))) / (∏ p ∈ S, (p:ℚ)) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have nz : (p:ℚ) ≠ 0 := by exact_mod_cast (primes p hp).ne_zero
    field_simp [nz] <;> ring
  have eqn : (1+1/(2:ℚ)^a)*(1+1/(19:ℚ)^k)*(1+1/(181:ℚ)^h) *
        (∏ p ∈ S, (1+1/(p:ℚ))) = 2 := by
    rw [ratios]
    field_simp [pos.ne'] <;> linarith only [num]
  let f : ℕ → ℚ := fun p => 1+1/(p:ℚ)
  have h3 : 3 ∈ S.erase q := Finset.mem_erase.mpr ⟨by omega, h3S⟩
  have pieces : (∏ p ∈ S, f p) =
      f q * (f 3 * ∏ p ∈ (S.erase q).erase 3, f p) := by
    rw [Finset.mul_prod_erase _ _ h3, Finset.mul_prod_erase _ _ hqS]
  change _ * (∏ p ∈ S, f p) = 2 at eqn
  rw [pieces] at eqn
  have tail' : (∏ p ∈ (S.erase q).erase 3, f p) ≤ 359/250 := tail
  have est : (1+1/(2:ℚ)^a)*(1+1/(19:ℚ)^k)*(1+1/(181:ℚ)^h) *
      (f q * (f 3 * ∏ p ∈ (S.erase q).erase 3, f p)) ≤
      (1+1/(2:ℚ)^8)*(1+1/(19:ℚ)^2)*(1+1/(181:ℚ)^2) *
      ((1+1/(29:ℚ)) * ((1+1/(3:ℚ)) * (359/250))) := by
    dsimp only [f] at *
    gcongr 5 <;> first
    | exact pow_le_pow_right₀ (by norm_num) ha
    | exact pow_le_pow_right₀ (by norm_num) hk
    | exact pow_le_pow_right₀ (by norm_num) hh
    | exact_mod_cast hq
    | norm_num
  rw [eqn] at est
  norm_num at est

end Core19181High

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R1

theorem five_supplies_even_seed {a k h : ℕ} {S : Finset ℕ} (ha : 8 ≤ a) (ev : Even a)
    (hk : 2 ≤ k) (hh : 2 ≤ h)
    (hp : ∀ p ∈ S, p.Prime ∧ ¬p ∣ 2^a*(19^k*181^h))
    (balance : let b := 2^a*(19^k*181^h)
               (∏ r ∈ b.primeFactors, (1+r^b.factorization r)) *
               (∏ p ∈ S, (1+p)) = (2*b)* ∏ p ∈ S, p) : 5 ∣ 2^a+1 := by
  let b := 2^a*(19^k*181^h)
  let u := ∏ r ∈ b.primeFactors, (1+r^b.factorization r)
  have primes : ∀ p ∈ S, Nat.Prime p := fun p hs => (hp p hs).1
  have seed : 2^a+1 ∣ u := binary_component_dvd (by omega)
  have rem : (2^a+1)%3=2 := by
    obtain ⟨t, ht⟩ := ev
    have E : 2^a ≡ 1 [MOD 3] := by
      rw [show a=2*t by omega,pow_mul]
      simpa using (show 2^2≡1 [MOD 3] by decide).pow t
    exact E.add_right 1
  obtain ⟨q, qp, qs, qm⟩ := prime_two_mod_three _ rem
  have q2 : q ≠ 2 := by
    rintro rfl
    have a2 := dvd_pow_self 2 (show a ≠ 0 by omega)
    omega
  have qu : q ∣ u := qs.trans seed
  have cap := capacity primes balance
  have qS := (cap q qp (outside_core_of_two_mod_three qp q2 qm)).1 (qu.mul_right _)
  obtain ⟨_, follow, nosq, nopair⟩ := successor_rules primes balance
  have h3 : 3 ∈ S := follow Nat.prime_three (by decide) qS (by omega)
  rcases Core19181Terminal.small_seed_alternatives qp q2 qm qs ev with rfl | rfl | hq
  · exact qs
  · exact (nosq Nat.prime_three (by decide) qS (by decide)).elim
  let T := (S.erase q).erase 3
  have sub : T ⊆ S := fun x hx => Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)
  have base : 2*(19*181) ∣ b := mul_dvd_mul (dvd_pow_self 2 (by omega))
    (mul_dvd_mul (dvd_pow_self 19 (by omega)) (dvd_pow_self 181 (by omega)))
  have oddT : ∀ p ∈ T, p.Prime ∧ p ≠ 2 := by
    intro p ht
    refine ⟨primes p (sub ht), ?_⟩
    rintro rfl
    exact (hp 2 (sub ht)).2 ((dvd_mul_right 2 (19*181)).trans base)
  have unique : ∀ t ∈ T, ∀ p ∈ T, ∀ r ∈ T, t∣p+1 → t∣r+1 → p=r := by
    intro t ht p hpt r hrt d1 d2
    by_contra ne
    have cop := (primes t (sub ht)).coprime_iff_not_dvd.mpr (fun d => (hp t (sub ht)).2 (d.trans base))
    exact nopair (primes t (sub ht)) cop (sub hpt) (sub hrt) ne (by simpa [Nat.add_comm] using d1)
      (by simpa [Nat.add_comm] using d2)
  have forest := ImprovedCore19181Forest.forest_budget_closed T oddT unique
    (fun p ht terminal => Core19181Terminal.terminal_form primes balance qS qu qm ht terminal)
  exact (Core19181High.no_completion_of_tail ha hk hh hq h3 qS primes forest.le balance).elim

theorem unitary_binary_two_mod_four {n k h : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hk : 2 ≤ k) (hh : 2 ≤ h)
    (core : (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
      p^n.factorization p) = 19^k * 181^h) : n.factorization 2 % 4 = 2 ∧ ¬ 5 ∣ n.factorization 2 := by
  obtain ⟨_, _, binary⟩ := unitary_core_exponents_refined hn hk hh core
  have split := OMA.R_Erdos1052_erdos_1052_R2.decompose hn
  dsimp only at split
  rw [core] at split
  obtain ⟨_, _, S, _, hp, eqn, repr, _⟩ := split
  let a := n.factorization 2
  have low : a%4=2 := by
    rcases binary with small | high
    · exact small.1
    · have d19 : 19 ∣ n := by
        rw [repr]
        exact (((dvd_pow_self 19 (by omega : k ≠ 0)).mul_right (181^h)).mul_left (2^a)).mul_right _
      have ha : 5 ≤ a := by
        by_contra! hz
        rcases OMA.R_Erdos1052_erdos_1052_R2.small_two_exponent hn hz with he | he | he <;> rw [he] at d19 <;> norm_num at d19
      change 8192∣a at high
      have d := five_supplies_even_seed (by omega : 8≤a) (even_iff_two_dvd.mpr (by omega)) hk hh hp eqn
      exact Core19181Terminal.five_seed_residue d
  refine ⟨low, ?_⟩
  rcases binary with small | high
  · intro five
    have D : 5 ∣ a/2 := by omega
    have disj := small.2 5 D
    omega
  · change 8192∣a at high
    omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R1
