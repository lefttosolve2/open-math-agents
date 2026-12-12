import OMAReductions.R_oeis_a110073_R1_H2_R1_H2_R1

-- Reduction oeis-a110073.R1.H2.R1.H2.R1.H2.R1 of step oeis-a110073.R1.H2.R1.H2.R1.H2
-- Credit: @neurofoo

/-!
Write j = b − 2, N = p − 1, S = support(N), D = ∏ q, E = ∏ (q − 1)
over S. Then N = dD and φ(N) = dE. Since every q is 2 modulo 3,
d is 2 modulo 3 and S has odd size. In particular N is not squarefree.
Eliminating t gives d((25·5^j + 3)D − 64·5^j E) = 350·5^j − 6.
For each j this fixes a finite set of possible repeated parts d.

The 2-adic calculation eliminates j = 1 mod 4. For even j the repeated
part is odd. At j = 2 it would divide 1093, a prime congruent to 1 mod 3,
which is impossible. When j = 3 mod 4 the repeated part is even.
The two remaining equations use only distinct primes and a divisor d.
-/

namespace OMA.R_oeis_a110073_R1_H2_R1_H2_R1_H2_R1

private theorem mod_three (S : Finset ℕ) (h : ∀ q ∈ S, q % 3 = 2) :
    (∏ q ∈ S, (q - 1)) % 3 = 1 ∧
    ((S.card % 2 = 0 ∧ (∏ q ∈ S, q) % 3 = 1) ∨
     (S.card % 2 = 1 ∧ (∏ q ∈ S, q) % 3 = 2)) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have ra := h a (Finset.mem_insert_self a S)
    have prev := ih (fun q hq => h q (Finset.mem_insert_of_mem hq))
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have r1 : (a - 1) % 3 = 1 := by omega
    have m : (a * (∏ q ∈ S, q)) % 3 = (2 * ((∏ q ∈ S, q) % 3)) % 3 := by
      rw [Nat.mul_mod, ra]
    constructor
    · rw [Nat.mul_mod, r1, prev.1]
    · omega

private theorem odd_product (S : Finset ℕ) (h : ∀ q ∈ S, q % 2 = 1) :
    (∏ q ∈ S, q) % 2 = 1 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have ra := h a (Finset.mem_insert_self a S)
    have prev := ih (fun q hq => h q (Finset.mem_insert_of_mem hq))
    rw [Finset.prod_insert ha, Nat.mul_mod, ra, prev]

private theorem five_cycle (j : ℕ) :
    (j % 4 = 0 ∧ 5^j % 16 = 1) ∨ (j % 4 = 1 ∧ 5^j % 16 = 5) ∨
    (j % 4 = 2 ∧ 5^j % 16 = 9) ∨ (j % 4 = 3 ∧ 5^j % 16 = 13) := by
  induction j with
  | zero => decide
  | succ j ih =>
    have step : 5^(j+1) % 16 = (5^j % 16 * 5) % 16 := by
      rw [Nat.pow_succ, Nat.mul_mod]
    rw [step]
    rcases ih with h|h|h|h <;> omega

private theorem parity_cases {j t p φ D d : ℕ}
    (po : p % 2 = 1) (shift : 5^j * t = p + 1)
    (core : (25 * 5^j + 3) * t = 64 * φ + 400)
    (factor : p - 1 = d * D) (D4 : D % 4 = 2) (d3 : d % 3 = 2) :
    (j % 2 = 0 ∧ d % 6 = 5) ∨ (j % 4 = 3 ∧ d % 6 = 2) := by
  have cycle := five_cycle j
  have r : 5^j % 4 = 1 := by omega
  have st : (p+1) % 4 = t % 4 := by
    rw [← shift, Nat.mul_mod, r, one_mul, Nat.mod_mod]
  obtain ⟨u, hu⟩ := (show 2 ∣ t by omega)
  have half : (25 * 5^j + 3) * u = 32 * φ + 200 := by
    rw [hu, mul_left_comm (25 * 5^j + 3) 2 u] at core
    omega
  have m : ((25 * 5^j + 3) % 16 * (u % 16)) % 16 = 8 := by
    rw [← Nat.mul_mod, half]
    omega
  have pd : (p - 1) % 4 = (d % 4 * 2) % 4 := by
    rw [factor, Nat.mul_mod, D4]
  rcases cycle with h|h|h|h
  · rw [show (25 * 5^j + 3) % 16 = 12 by omega] at m
    left
    omega
  · rw [show (25 * 5^j + 3) % 16 = 0 by omega] at m
    omega
  · rw [show (25 * 5^j + 3) % 16 = 4 by omega] at m
    left
    omega
  · rw [show (25 * 5^j + 3) % 16 = 8 by omega] at m
    right
    omega

private theorem exclude_two {d : ℕ} (hd : d % 6 = 5) (dv : d ∣ 350 * 5^2 - 6) :
    False := by
  have h2 : Nat.Coprime d 2 :=
    ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega : ¬ 2 ∣ d)).symm
  have hh : Nat.Coprime d (2^3) := h2.pow_right 3
  change d ∣ 2^3 * 1093 at dv
  have prime : Nat.Prime 1093 := by norm_num
  rcases (Nat.dvd_prime prime).mp (hh.dvd_of_dvd_mul_left dv) with h|h <;> omega

/-- Even j. An odd prime must occur at least twice in N. -/
def H1 : Prop :=
  ∀ (j d : ℕ) (S : Finset ℕ), 4 ≤ j → j % 2 = 0 → d % 6 = 5 →
    d ∣ 350 * 5^j - 6 → 7 ≤ S.card → S.card % 2 = 1 → 2 ∈ S →
    (∀ q ∈ S, q.Prime ∧ (q = 2 ∨ (11 ≤ q ∧ q % 3 = 2))) →
    (∀ q : ℕ, q.Prime → q ∣ d → q ∈ S) →
    (d * (∏ q ∈ S, q) + 1).Prime →
    Nat.Coprime (d * (∏ q ∈ S, q) + 1) 30030 →
    5^j ∣ d * (∏ q ∈ S, q) + 2 →
    d * ((25 * 5^j + 3) * (∏ q ∈ S, q)) + 6 ≠
      d * (64 * 5^j * (∏ q ∈ S, (q - 1))) + 350 * 5^j

/-- Odd j. The repeated part is even, so 4 divides N. -/
def H2 : Prop :=
  ∀ (j d : ℕ) (S : Finset ℕ), 3 ≤ j → j % 4 = 3 → d % 6 = 2 →
    d ∣ 350 * 5^j - 6 → 7 ≤ S.card → S.card % 2 = 1 → 2 ∈ S →
    (∀ q ∈ S, q.Prime ∧ (q = 2 ∨ (11 ≤ q ∧ q % 3 = 2))) →
    (∀ q : ℕ, q.Prime → q ∣ d → q ∈ S) →
    (d * (∏ q ∈ S, q) + 1).Prime →
    Nat.Coprime (d * (∏ q ∈ S, q) + 1) 30030 →
    5^j ∣ d * (∏ q ∈ S, q) + 2 →
    d * ((25 * 5^j + 3) * (∏ q ∈ S, q)) + 6 ≠
      d * (64 * 5^j * (∏ q ∈ S, (q - 1))) + 350 * 5^j

theorem main : H1 → H2 → OMA.R_oeis_a110073_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 b p t hb hp cop rp hpow restr size heq
  let j := b - 2
  have hj : 1 ≤ j := by unfold j; omega
  have shift : 5^j * t = p + 1 := hpow
  have p2 : p ≠ 2 := by
    intro e
    subst p
    exact (by decide : ¬ Nat.Coprime 2 30030) cop
  have po : p % 2 = 1 := hp.eq_two_or_odd.resolve_left p2
  have large := hp.two_le
  have ne : p - 1 ≠ 0 := by omega
  let S := (p - 1).primeFactors
  let D := ∏ q ∈ S, q
  let E := ∏ q ∈ S, (q - 1)
  have two : 2 ∈ S := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, by omega, ne⟩
  have info : ∀ q ∈ S, q.Prime ∧ (q = 2 ∨ (11 ≤ q ∧ q % 3 = 2)) := by
    intro q hq
    have prime := Nat.prime_of_mem_primeFactors hq
    exact ⟨prime, restr q prime (Nat.dvd_of_mem_primeFactors hq)⟩
  have D4 : D % 4 = 2 := by
    have o := odd_product (S.erase 2) (by
      intro q hq
      obtain ⟨diff, mem⟩ := Finset.mem_erase.mp hq
      exact (info q mem).1.eq_two_or_odd.resolve_left diff)
    unfold D
    rw [← Finset.mul_prod_erase _ (fun q => q) two]
    omega
  have pos : 0 < D := by omega
  obtain ⟨d, hd⟩ := Nat.prod_primeFactors_dvd (p - 1)
  have fac : p - 1 = d * D := by rw [Nat.mul_comm d D]; exact hd
  have phi : (p - 1).totient = d * E := by
    have key : (p - 1).totient * D = (p - 1) * E :=
      Nat.totient_mul_prod_primeFactors (p - 1)
    apply Nat.eq_of_mul_eq_mul_right pos
    rw [key, fac]
    ac_rfl
  have res := mod_three S (by
    intro q hq
    rcases (info q hq).2 with e|h
    · rw [e]
    · exact h.2)
  have E3 : E % 3 = 1 := res.1
  have d3 : d % 3 = 2 := by
    have ph3 : (p - 1).totient % 3 = 2 := by omega
    rw [phi, Nat.mul_mod, E3, mul_one, Nat.mod_mod] at ph3
    exact ph3
  have card : S.card % 2 = 1 := by
    rcases res.2 with e|e
    · have D3 : D % 3 = 1 := e.2
      have a : (p - 1) % 3 = 1 := by omega
      rw [fac, Nat.mul_mod, d3, D3] at a
      norm_num at a
    exact e.1
  have seven : 7 ≤ S.card := by
    change 6 ≤ S.card at size
    omega
  have supported : ∀ q : ℕ, q.Prime → q ∣ d → q ∈ S := by
    intro q hq qd
    have div : q ∣ p - 1 := by rw [fac]; exact dvd_mul_of_dvd_left qd _
    exact Nat.mem_primeFactors.mpr ⟨hq, div, ne⟩
  have pform : d * D + 1 = p := by omega
  have isprime : (d * D + 1).Prime := by rw [pform]; exact hp
  have coprime : Nat.Coprime (d * D + 1) 30030 := by rw [pform]; exact cop
  have link : 5^j * t = d * D + 2 := by omega
  have divisible : 5^j ∣ d * D + 2 := ⟨t, link.symm⟩
  have core : (25 * 5^j + 3) * t = 64 * (p - 1).totient + 400 := by
    rw [add_mul, mul_assoc 25, shift]
    omega
  have balance : d * ((25 * 5^j + 3) * D) + 6 = d * (64 * 5^j * E) + 350 * 5^j := by
    have eq : d * ((25 * 5^j + 3) * D) + 6 + 50 * 5^j =
        d * (64 * 5^j * E) + 350 * 5^j + 50 * 5^j := by
      calc
        _ = (25 * 5^j + 3) * (d * D + 2) := by ring
        _ = (25 * 5^j + 3) * (5^j * t) := by rw [link]
        _ = 5^j * ((25 * 5^j + 3) * t) := by ring
        _ = 5^j * (64 * (d * E) + 400) := by rw [core, phi]
        _ = _ := by ring
    exact Nat.add_right_cancel eq
  have dv : d ∣ 350 * 5^j - 6 := by
    have power : 0 < 5^j := by positivity
    have sum : (350 * 5^j - 6) + d * (64 * 5^j * E) = d * ((25 * 5^j + 3) * D) := by
      omega
    apply (Nat.dvd_add_iff_left (Nat.dvd_mul_right d (64 * 5^j * E))).mp
    rw [sum]
    exact Nat.dvd_mul_right _ _
  rcases parity_cases po shift core fac D4 d3 with ⟨evenJ, oddD⟩|⟨oddJ, evenD⟩
  · have notTwo : j ≠ 2 := by
      intro e
      rw [e] at dv
      exact exclude_two oddD dv
    exact h1 j d S (by omega) evenJ oddD dv seven card two info supported isprime coprime
      divisible balance
  exact h2 j d S (by omega) oddJ evenD dv seven card two info supported isprime coprime
    divisible balance

end OMA.R_oeis_a110073_R1_H2_R1_H2_R1_H2_R1
