import OMAReductions.R_mo_331984_R3

/-!
For every odd u in the interval write u+1 as a sum of two different odd primes.
The product of these primes then has cototient u. All finite data below are
checked by kernel arithmetic, independently of how the masks were found.
-/

namespace MO331984Small

-- With d = 2*a+1 we exclude positions a+d, a+2*d, ... . The auxiliary
-- periodic bit pattern is certified directly by comparing its low bits.
def stripe (d : ℕ) : ℕ :=
  (2^(d*(16387/d+1))-1) / (2^d-1)

-- Construct the sieve itself. Bit j denotes 2*j+1. The periodic masks
-- mark odd composite numbers starting at 3*d for d = 3, 5, ..., 181.
def marked : ℕ → ℕ
  | 0 => 0
  | a+1 => marked a ||| (stripe (2*(a+1)+1) <<< ((a+1)+(2*(a+1)+1)))

def primes : ℕ := (2^16387-2) - (marked 90 % 2^16387)

def checkStripe (a : ℕ) : Bool :=
  let d := 2*a+1
  let r := stripe d
  (r % 2 == 1) &&
  ((r / 2^d) % 2^(16387-d) == r % 2^(16387-d)) &&
  (primes &&& (r <<< (a+d)) == 0)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem checked : (List.range 90).all (fun i => checkStripe (i+1)) = true := by
  decide +kernel

-- Shift by t only if the smaller prime is present. Delete the prefix through
-- index t so that the second prime must be strictly larger.
def row (t : ℕ) : ℕ :=
  if primes.testBit t then (primes >>> (t+1)) <<< (2*t+1) else 0

def rows : List ℕ := [1, 2, 3, 5, 6, 8, 9, 14, 18, 20, 36, 41, 65, 83, 90, 105, 111, 113, 131, 138, 140, 153, 165, 194, 221, 228, 329, 336, 384, 441]

def cover : List ℕ → ℕ
  | [] => 0
  | t::ts => row t ||| cover ts

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem covered : ((cover rows ||| (2^3-1)) % 2^16387) = 2^16387-1 := by
  decide +kernel

theorem stripe_bit {d : ℕ} (h0 : stripe d % 2 = 1)
    (hs : (stripe d / 2^d) % 2^(16387-d) = stripe d % 2^(16387-d))
    (k : ℕ) (hk : k*d < 16387) : (stripe d).testBit (k*d) = true := by
  induction k with
  | zero => simp [Nat.testBit_zero,h0]
  | succ k ih =>
    rw [Nat.succ_mul] at hk ⊢
    have lt : k*d < 16387-d := by omega
    have hh := congrArg (fun z : ℕ => z.testBit (k*d)) hs
    simp only [Nat.testBit_mod_two_pow, decide_eq_true lt, Bool.true_and] at hh
    rw [Nat.testBit_add, hh]
    exact ih (by omega)

theorem clean (a k : ℕ) (ha : 1 ≤ a) (hb : a ≤ 90)
    (hk : a+(2*a+1)+k*(2*a+1) < 16387) :
    primes.testBit (a+(2*a+1)+k*(2*a+1)) = false := by
  have hc := List.all_eq_true.mp checked (a-1) (List.mem_range.mpr (by omega))
  simp only [Nat.sub_add_cancel ha, checkStripe, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨h0,hs⟩,hp⟩ := hc
  let d := 2*a+1
  have he := congrArg (fun z : ℕ => z.testBit (a+d+k*d)) hp
  have ht := stripe_bit h0 hs k (by omega)
  simp only [Nat.testBit_and, Nat.testBit_shiftLeft, d,
    Nat.add_sub_cancel_left, decide_eq_true (show a+(2*a+1)+k*(2*a+1) ≥ a+(2*a+1) by omega),
    ht, Bool.and_true, Nat.zero_testBit] at he
  exact he

theorem sound {i : ℕ} (hi : i < 16387) (h : primes.testBit i = true) :
    (2*i+1).Prime := by
  have hi0 : i ≠ 0 := by
    rintro rfl
    have hz : primes.testBit 0 = false := by decide +kernel
    simp [hz] at h
  by_contra hn
  let d := (2*i+1).minFac
  have hd : Nat.Prime d := Nat.minFac_prime (by omega)
  have hlo := hd.two_le
  have hs : d^2 ≤ 2*i+1 := Nat.minFac_sq_le_self (by omega) hn
  have hhi : d ≤ 181 := by
    by_contra! hh
    have : 182^2 ≤ d^2 := Nat.pow_le_pow_left hh 2
    omega
  obtain ⟨z,hz⟩ : d ∣ 2*i+1 := Nat.minFac_dvd _
  have odd : d%2 = 1 ∧ z%2 = 1 := by
    have he : d*z%2 = 1 := by rw [← hz]; omega
    rw [Nat.mul_mod] at he
    rcases Nat.mod_two_eq_zero_or_one d with h0|h1
    · simp [h0] at he
    · simp [h1] at he
      exact ⟨h1, by omega⟩
  have hz1 : z ≠ 1 := by
    intro he
    rw [he,mul_one] at hz
    nlinarith
  obtain ⟨a,ha⟩ : ∃ a : ℕ, d = 2*a+1 := ⟨d/2,by omega⟩
  obtain ⟨k,hk⟩ : ∃ k : ℕ, z = 2*k+3 := ⟨z/2-1,by omega⟩
  have he : i = a+(2*a+1)+k*(2*a+1) := by
    rw [ha,hk] at hz
    nlinarith
  rw [he] at h
  have hc := clean a k (by omega) (by omega) (by omega)
  rw [hc] at h
  contradiction

theorem hit (i : ℕ) (hl : 3 ≤ i) (hi : i < 16387) :
    (cover rows).testBit i = true := by
  have he := congrArg (fun z : ℕ => z.testBit i) covered
  have h3 : ¬ i < 3 := by omega
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_or, Nat.testBit_two_pow_sub_one,
    decide_eq_true hi, decide_eq_false h3, Bool.true_and, Bool.or_false] at he
  exact he

theorem split_cover (i : ℕ) (L : List ℕ) (h : (cover L).testBit i = true) :
    ∃ t, (row t).testBit i = true := by
  induction L with
  | nil => simp [cover] at h
  | cons t ts ih =>
    rw [cover,Nat.testBit_or,Bool.or_eq_true] at h
    exact h.elim (fun ht => ⟨t,ht⟩) ih

theorem pair (u : ℕ) (hl : 7 ≤ u) (hu : u ≤ 32773) (ho : u%2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = u+1 := by
  let i := u/2
  obtain ⟨t,ht⟩ := split_cover i rows (hit i (by omega) (by omega))
  unfold row at ht
  split at ht
  next hp =>
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, Nat.testBit_shiftRight] at ht
    obtain ⟨hlt,hq⟩ := ht
    refine ⟨_,_,sound (by omega) hp,sound (by omega) hq,by omega,by omega⟩
  next => simp at ht

theorem semiprime (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (lt : p < q) :
    p*q - (p*q).totient = p+q-1 := by
  rw [Nat.totient_mul ((Nat.coprime_primes hp hq).mpr lt.ne),
      Nat.totient_prime hp,Nat.totient_prime hq]
  have h1 := hp.one_lt
  have h2 := hq.one_lt
  have he : p*q = (p-1)*(q-1)+(p+q-1) := by
    rw [Nat.sub_mul, Nat.mul_sub, Nat.mul_sub]
    simp only [one_mul,mul_one]
    have hge : p+q ≤ p*q := by nlinarith
    omega
  omega

end MO331984Small

theorem OMA.solution : OMA.R_mo_331984_R3.H1 := by
  intro u hl hu ho
  obtain ⟨p,q,hp,hq,hlt,he⟩ := MO331984Small.pair u hl hu ho
  have h1 := hp.one_lt
  have h2 := hq.one_lt
  refine ⟨p*q,?_,?_,?_⟩
  · nlinarith
  · rw [pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)
  · rw [MO331984Small.semiprime _ _ hp hq hlt]
    omega

