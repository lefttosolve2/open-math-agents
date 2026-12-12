import OMAReductions.R_oeis_a000225_R2

/-
# Even lengths in Wu's two-deleted-bit problem (A000225)

Write L = m+1 = u D with u odd and D a power of two. The Fermat
divisor obstruction restricts the gap to bD. The witnesses here cover
every even non-power-of-two length up to 130 and the cofactor-three
family through s = 13, D = 2^s. In particular, length24576 supplies
the missing case at s = 13 with (j,k,P) = (15801,23993,5).
The smaller cofactor-three cases and the Lucas method are credited below.

For u = 3 or 5 six finite modular tests exclude powers with exponents
3, 5 and 7. The linear term of an odd power modulo (x+1)^2 then rules
out all remaining proper powers once 22j ≥ L+55 and j ≥ 3.
For arbitrary u the analogous elementary cutoff is L ≤ 3(j-1).
Thus a prime-power witness suffices in the given ranges of j.
The two infinite existence assertions remain open.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/230038
-- Trace identities and the square bound are adapted from @zainhash,
-- following the binary Lucas method of @viftode4 (desk note #1104011).
namespace EvenBitTrace

private lemma cast_mod_of_zero {K : Type*} [Ring K] {N x : ℕ} (hN : (N : K) = 0) :
    ((x % N : ℕ) : K) = x := by
  have h := congrArg (fun n : ℕ => (n : K)) (Nat.mod_add_div x N)
  simpa [hN] using h

theorem tracePair_correct {K : Type*} [CommRing K] {N P : ℕ}
    (hN : 2 ≤ N) (hP : P ≤ N) (hn : (N : K) = 0) {z w : K}
    (hzw : z * w = 1) (hsum : z + w = P) {pair : ℕ → ℕ → ℕ × ℕ}
    (hBase : ∀ index, pair 0 index = (2 % N, P % N))
    (hStep : ∀ fuel index,
      let (a, b) := pair fuel (index / 2)
      let middle := (a * b + N - P) % N
      pair (fuel + 1) index =
        if index % 2 = 0 then ((a * a + N - 2) % N, middle)
        else (middle, (b * b + N - 2) % N))
    {fuel index : ℕ} (hindex : index < 2 ^ fuel) :
    ((pair fuel index).1 : K) = z ^ index + w ^ index ∧
    ((pair fuel index).2 : K) = z ^ (index + 1) + w ^ (index + 1) := by
  induction fuel generalizing index with
  | zero =>
    have hi : index = 0 := by simpa using hindex
    subst index
    simp [hBase, cast_mod_of_zero hn, hsum, one_add_one_eq_two]
  | succ fuel ih =>
    have hHalf : index / 2 < 2 ^ fuel := by rw [pow_succ] at hindex; omega
    let k := index / 2
    let a := (pair fuel k).1
    let b := (pair fuel k).2
    obtain ⟨ha, hb⟩ := ih (index := k) hHalf
    change (a : K) = _ at ha
    change (b : K) = _ at hb
    have hMiddle : (((a * b + N - P) % N : ℕ) : K) = z ^ (2 * k + 1) + w ^ (2 * k + 1) := by
      rw [cast_mod_of_zero hn, Nat.cast_sub (by omega : P ≤ a * b + N),
        Nat.cast_add, Nat.cast_mul, hn, add_zero, ha, hb, ← hsum]
      have hProd : z ^ k * w ^ k = 1 := by rw [← mul_pow, hzw, one_pow]
      rw [mul_comm 2 k]
      simp only [pow_succ _ k, pow_add _ (k * 2) 1, pow_mul _ k 2, pow_one]
      linear_combination (z + w) * hProd
    have hDouble (i : ℕ) (c : ℕ) (hc : (c : K) = z ^ i + w ^ i) :
        (((c * c + N - 2) % N : ℕ) : K) = z ^ (2 * i) + w ^ (2 * i) := by
      rw [cast_mod_of_zero hn, Nat.cast_sub (by omega : 2 ≤ c * c + N),
        Nat.cast_add, Nat.cast_mul, hn, add_zero, Nat.cast_two, hc,
        mul_comm 2 i, pow_mul, pow_mul]
      have hProd : z ^ i * w ^ i = 1 := by rw [← mul_pow, hzw, one_pow]
      linear_combination 2 * hProd
    change ((pair (fuel + 1) index).1 : K) = _ ∧
      ((pair (fuel + 1) index).2 : K) = _
    rw [hStep fuel index]
    by_cases hParity : index % 2 = 0
    · have hEq : 2 * k = index := by dsimp [k]; omega
      have hd := hDouble k a ha
      rw [hEq] at hMiddle hd
      constructor
      · simpa [hParity, a, b, k] using hd
      · simpa [hParity, a, b, k] using hMiddle
    · have hEq : 2 * k + 1 = index := by dsimp [k]; omega
      have hEq' : 2 * (k + 1) = index + 1 := by omega
      have hd := hDouble (k + 1) b hb
      rw [hEq] at hMiddle
      rw [hEq'] at hd
      constructor
      · simpa [hParity, a, b, k] using hMiddle
      · simpa [hParity, a, b, k] using hd

private theorem prime_divisor_restriction {N P s u : ℕ}
    (hLength : N + 1 = 4 * (2 ^ s * u))
    (hTrace : ∀ (K : Type) [CommRing K], (N : K) = 0 → ∀ z w : K,
      z * w = 1 → z + w = P → z ^ (2 ^ s * u) + w ^ (2 ^ s * u) = 0)
    {p : ℕ} (hp : p.Prime) (hpN : p ∣ N) :
    2 ^ (s + 2) ∣ p - 1 ∨ 2 ^ (s + 2) ∣ p + 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  let f : Polynomial (ZMod p) :=
    Polynomial.X ^ 2 - Polynomial.C (P : ZMod p) * Polynomial.X + 1
  let K := f.SplittingField
  let _ : CharP K p := charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p
  have hn : (N : K) = 0 := (CharP.cast_eq_zero_iff K p N).mpr hpN
  have ht : (2 : K) ≠ 0 := by
    intro ht
    have hp2 : p ∣ 2 := (CharP.cast_eq_zero_iff K p 2).mp (by simpa using ht)
    have he : p = 2 := ((Nat.dvd_prime (by decide : Nat.Prime 2)).mp hp2).resolve_left hp.ne_one
    rw [he] at hpN
    have hTwo : 2 ∣ 4 * (2 ^ s * u) := ⟨2 * (2 ^ s * u), by omega⟩
    rw [← hLength] at hTwo
    omega
  let g := f.map (algebraMap (ZMod p) K)
  have hForm : g = Polynomial.X ^ 2 - Polynomial.C (P : K) * Polynomial.X + 1 := by
    simp [g, f, Polynomial.C_eq_natCast]
  have hCoeff : g.coeff 2 = 1 := by
    simp [hForm, Polynomial.coeff_X_pow, Polynomial.coeff_add, Polynomial.coeff_sub,
      Polynomial.coeff_one]
  have hDeg : g.degree ≠ 0 := by
    intro h
    have hc : g.coeff 2 = 0 := Polynomial.coeff_eq_zero_of_degree_lt (by rw [h]; decide)
    exact one_ne_zero (hCoeff.symm.trans hc)
  obtain ⟨z, hz⟩ := (Polynomial.SplittingField.splits f).exists_eval_eq_zero hDeg
  have hzEq : z ^ 2 - (P : K) * z + 1 = 0 := by
    change g.eval z = 0 at hz
    rw [hForm] at hz
    simpa using hz
  let w := (P : K) - z
  have hzw : z * w = 1 := by
    dsimp [w]
    linear_combination -hzEq
  have hsum : z + w = P := by dsimp [w]; ring
  let e := 2 ^ s * u
  have h0 : z ^ e + w ^ e = 0 := hTrace K hn z w hzw hsum
  have hProd : z ^ e * w ^ e = 1 := by rw [← mul_pow, hzw, one_pow]
  have hNeg : (z ^ u) ^ (2 ^ (s + 1)) = -1 := by
    rw [pow_succ, pow_mul, ← pow_mul z u (2 ^ s), mul_comm u (2 ^ s)]
    change (z ^ e) ^ 2 = -1
    have hw : w ^ e = -z ^ e := eq_neg_of_add_eq_zero_right h0
    rw [hw] at hProd
    linear_combination -hProd
  have hNegOne : (-1 : K) ≠ 1 := by
    intro h
    apply ht
    calc
      (2 : K) = 1 + 1 := by norm_num
      _ = -1 + 1 := congrArg (· + 1) h.symm
      _ = 0 := neg_add_cancel _
  have hOrder : orderOf (z ^ u) = 2 ^ (s + 2) := by
    apply orderOf_eq_prime_pow (n := s + 1)
    · rwa [hNeg]
    · rw [pow_succ, pow_mul, hNeg, neg_one_sq]
  have hdOrder : 2 ^ (s + 2) ∣ orderOf z := hOrder ▸ orderOf_pow_dvd (x := z) u
  have hFrob := congrArg (frobenius K p) hzEq
  simp only [map_sub, map_mul, map_pow, map_add, map_one, map_zero] at hFrob
  have hParameter : frobenius K p (P : K) = (P : K) := map_natCast _ _
  rw [hParameter] at hFrob
  change (z ^ p) ^ 2 - (P : K) * z ^ p + 1 = 0 at hFrob
  have hFactor : (z ^ p - z) * (z ^ p - w) = 0 := by
    linear_combination hFrob - (z ^ p) * hsum + hzw
  rcases mul_eq_zero.mp hFactor with hFixed | hInverted
  · left
    apply hdOrder.trans
    apply orderOf_dvd_of_pow_eq_one
    have hFix := sub_eq_zero.mp hFixed
    have hz0 : z ≠ 0 := by intro he; simp [he] at hzw
    apply mul_left_cancel₀ hz0
    calc
      z * z ^ (p - 1) = z ^ ((p - 1) + 1) := (pow_succ' z (p - 1)).symm
      _ = z * 1 := by rw [Nat.sub_add_cancel hp.one_le, hFix, mul_one]
  · right
    apply hdOrder.trans
    apply orderOf_dvd_of_pow_eq_one
    rw [pow_succ, sub_eq_zero.mp hInverted, mul_comm, hzw]

private theorem prime_of_zero_trace {N P s u : ℕ} (hN : 2 ≤ N)
    (hLength : N + 1 = 4 * (2 ^ s * u))
    (hBound : N < (2 ^ (s + 2) - 1) ^ 2)
    (hTrace : ∀ (K : Type) [CommRing K], (N : K) = 0 → ∀ z w : K,
      z * w = 1 → z + w = P → z ^ (2 ^ s * u) + w ^ (2 ^ s * u) = 0) :
    N.Prime := by
  by_contra hPrime
  let p := N.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpN : p ∣ N := Nat.minFac_dvd N
  have hpSq : p ^ 2 ≤ N := Nat.minFac_sq_le_self (by omega) hPrime
  have hpBound : 2 ^ (s + 2) - 1 ≤ p := by
    have hpp := hp.two_le
    rcases prime_divisor_restriction hLength hTrace hp hpN with h | h
    · have := Nat.le_of_dvd (by omega : 0 < p - 1) h
      omega
    · have := Nat.le_of_dvd (by omega : 0 < p + 1) h
      omega
  have hSq := Nat.pow_le_pow_left hpBound 2
  omega

private theorem prime_of_trace {N P s u : ℕ} (hN : 2 ≤ N) (hP : P ≤ N)
    (hLength : N + 1 = 4 * (2 ^ s * u))
    (hBound : N < (2 ^ (s + 2) - 1) ^ 2) :
    let index := 2 ^ s * u
    let pair : ℕ → ℕ → ℕ × ℕ :=
      Nat.rec (fun _ => (2 % N, P % N)) (fun _ previous index =>
        let (a, b) := previous (index / 2)
        let middle := (a * b + N - P) % N
        if index % 2 = 0 then ((a * a + N - 2) % N, middle)
        else (middle, (b * b + N - 2) % N))
    (pair (index.log2 + 1) index).1 = 0 → N.Prime := by
  intro index pair hTrace
  apply prime_of_zero_trace hN hLength hBound
  intro K _ hn z w hzw hsum
  have h := (tracePair_correct hN hP hn hzw hsum (pair := pair)
    (by intro; rfl) (by intros; rfl) (Nat.lt_log2_self (n := index))).1
  rw [hTrace] at h
  simpa using h.symm


/- A 24576-bit prime with exactly the two prescribed zero bits.
The two indices differ by 8192. The trace parameter is 5. -/
set_option maxRecDepth 120000 in
set_option maxHeartbeats 12000000 in
theorem length24576 :
    (2^24576 - 2^15801 - 2^23993 - 1 : ℕ).Prime := by
  let N : ℕ := 2^24576 - 2^15801 - 2^23993 - 1
  change N.Prime
  apply prime_of_trace (P := 5) (s := 15799) (u := (N+1)/2^15801) <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem prime6 : (2^6 - 2^3 - 2^5 - 1 : ℕ).Prime := by
  let N : ℕ := 2^6 - 2^3 - 2^5 - 1
  change N.Prime
  apply prime_of_trace (P := 3) (s := 1) (u := (N+1)/2^3) <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem prime10 : (2^10 - 2^7 - 2^9 - 1 : ℕ).Prime := by
  let N : ℕ := 2^10 - 2^7 - 2^9 - 1
  change N.Prime
  apply prime_of_trace (P := 3) (s := 5) (u := (N+1)/2^7) <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem prime12 : (2^12 - 2^3 - 2^11 - 1 : ℕ).Prime := by
  norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem prime14 : (2^14 - 2^11 - 2^13 - 1 : ℕ).Prime := by
  let N : ℕ := 2^14 - 2^11 - 2^13 - 1
  change N.Prime
  apply prime_of_trace (P := 3) (s := 9) (u := (N+1)/2^11) <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem prime18 : (2^18 - 2^12 - 2^14 - 1 : ℕ).Prime := by
  let N : ℕ := 2^18 - 2^12 - 2^14 - 1
  change N.Prime
  apply prime_of_trace (P := 3) (s := 10) (u := (N+1)/2^12) <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem prime20 : (2^20 - 2^14 - 2^18 - 1 : ℕ).Prime := by
  let N : ℕ := 2^20 - 2^14 - 2^18 - 1
  change N.Prime
  apply prime_of_trace (P := 3) (s := 12) (u := (N+1)/2^14) <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem prime22 : (2^22 - 2^17 - 2^21 - 1 : ℕ).Prime := by
  let N : ℕ := 2^22 - 2^17 - 2^21 - 1
  change N.Prime
  apply prime_of_trace (P := 9) (s := 15) (u := (N+1)/2^17) <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem prime24 : (2^24 - 2^2 - 2^10 - 1 : ℕ).Prime := by
  norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem prime26 : (2^26 - 2^15 - 2^23 - 1 : ℕ).Prime := by
  let N : ℕ := 2^26 - 2^15 - 2^23 - 1
  change N.Prime
  apply prime_of_trace (P := 3) (s := 13) (u := (N+1)/2^15) <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem prime28 : (2^28 - 2^21 - 2^25 - 1 : ℕ).Prime := by
  let N : ℕ := 2^28 - 2^21 - 2^25 - 1
  change N.Prime
  apply prime_of_trace (P := 9) (s := 19) (u := (N+1)/2^21) <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem prime30 : (2^30 - 2^26 - 2^28 - 1 : ℕ).Prime := by
  let N : ℕ := 2^30 - 2^26 - 2^28 - 1
  change N.Prime
  apply prime_of_trace (P := 3) (s := 24) (u := (N+1)/2^26) <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem prime34 : (2^34 - 2^27 - 2^29 - 1 : ℕ).Prime := by
  let N : ℕ := 2^34 - 2^27 - 2^29 - 1
  change N.Prime
  apply prime_of_trace (P := 3) (s := 25) (u := (N+1)/2^27) <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem prime36 : (2^36 - 2^31 - 2^35 - 1 : ℕ).Prime := by
  let N : ℕ := 2^36 - 2^31 - 2^35 - 1
  change N.Prime
  apply prime_of_trace (P := 5) (s := 29) (u := (N+1)/2^31) <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem prime38 : (2^38 - 2^31 - 2^35 - 1 : ℕ).Prime := by
  let N : ℕ := 2^38 - 2^31 - 2^35 - 1
  change N.Prime
  apply prime_of_trace (P := 3) (s := 29) (u := (N+1)/2^31) <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem prime40 : (2^40 - 2^25 - 2^33 - 1 : ℕ).Prime := by
  let N : ℕ := 2^40 - 2^25 - 2^33 - 1
  change N.Prime
  apply prime_of_trace (P := 9) (s := 23) (u := (N+1)/2^25) <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem prime42 : (2^42 - 2^37 - 2^39 - 1 : ℕ).Prime := by
  let N : ℕ := 2^42 - 2^37 - 2^39 - 1
  change N.Prime
  apply prime_of_trace (P := 3) (s := 35) (u := (N+1)/2^37) <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem prime44 : (2^44 - 2^33 - 2^41 - 1 : ℕ).Prime := by
  let N : ℕ := 2^44 - 2^33 - 2^41 - 1
  change N.Prime
  apply prime_of_trace (P := 9) (s := 31) (u := (N+1)/2^33) <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem prime46 : (2^46 - 2^43 - 2^45 - 1 : ℕ).Prime := by
  let N : ℕ := 2^46 - 2^43 - 2^45 - 1
  change N.Prime
  apply prime_of_trace (P := 3) (s := 41) (u := (N+1)/2^43) <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem prime48 : (2^48 - 2^31 - 2^47 - 1 : ℕ).Prime := by
  let N : ℕ := 2^48 - 2^31 - 2^47 - 1
  change N.Prime
  apply prime_of_trace (P := 5) (s := 29) (u := (N+1)/2^31) <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem prime50 : (2^50 - 2^41 - 2^49 - 1 : ℕ).Prime := by
  let N : ℕ := 2^50 - 2^41 - 2^49 - 1
  change N.Prime
  apply prime_of_trace (P := 5) (s := 39) (u := (N+1)/2^41) <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem prime52 : (2^52 - 2^42 - 2^46 - 1 : ℕ).Prime := by
  let N : ℕ := 2^52 - 2^42 - 2^46 - 1
  change N.Prime
  apply prime_of_trace (P := 3) (s := 40) (u := (N+1)/2^42) <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem prime54 : (2^54 - 2^50 - 2^52 - 1 : ℕ).Prime := by
  let N : ℕ := 2^54 - 2^50 - 2^52 - 1
  change N.Prime
  apply prime_of_trace (P := 3) (s := 48) (u := (N+1)/2^50) <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem prime56 : (2^56 - 2^39 - 2^47 - 1 : ℕ).Prime := by
  let N : ℕ := 2^56 - 2^39 - 2^47 - 1
  change N.Prime
  apply prime_of_trace (P := 11) (s := 37) (u := (N+1)/2^39) <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem prime58 : (2^58 - 2^55 - 2^57 - 1 : ℕ).Prime := by
  let N : ℕ := 2^58 - 2^55 - 2^57 - 1
  change N.Prime
  apply prime_of_trace (P := 3) (s := 53) (u := (N+1)/2^55) <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem prime60 : (2^60 - 2^50 - 2^58 - 1 : ℕ).Prime := by
  let N : ℕ := 2^60 - 2^50 - 2^58 - 1
  change N.Prime
  apply prime_of_trace (P := 3) (s := 48) (u := (N+1)/2^50) <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem prime62 : (2^62 - 2^45 - 2^57 - 1 : ℕ).Prime := by
  let N : ℕ := 2^62 - 2^45 - 2^57 - 1
  change N.Prime
  apply prime_of_trace (P := 5) (s := 43) (u := (N+1)/2^45) <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem prime66 : (2^66 - 2^59 - 2^63 - 1 : ℕ).Prime := by
  let N : ℕ := 2^66 - 2^59 - 2^63 - 1
  change N.Prime
  apply prime_of_trace (P := 3) (s := 57) (u := (N+1)/2^59) <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem prime68 : (2^68 - 2^59 - 2^63 - 1 : ℕ).Prime := by
  let N : ℕ := 2^68 - 2^59 - 2^63 - 1
  change N.Prime
  apply prime_of_trace (P := 11) (s := 57) (u := (N+1)/2^59) <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem prime70 : (2^70 - 2^61 - 2^69 - 1 : ℕ).Prime := by
  let N : ℕ := 2^70 - 2^61 - 2^69 - 1
  change N.Prime
  apply prime_of_trace (P := 9) (s := 59) (u := (N+1)/2^61) <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem prime72 : (2^72 - 2^55 - 2^63 - 1 : ℕ).Prime := by
  let N : ℕ := 2^72 - 2^55 - 2^63 - 1
  change N.Prime
  apply prime_of_trace (P := 5) (s := 53) (u := (N+1)/2^55) <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem prime74 : (2^74 - 2^67 - 2^71 - 1 : ℕ).Prime := by
  let N : ℕ := 2^74 - 2^67 - 2^71 - 1
  change N.Prime
  apply prime_of_trace (P := 3) (s := 65) (u := (N+1)/2^67) <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem prime76 : (2^76 - 2^70 - 2^74 - 1 : ℕ).Prime := by
  let N : ℕ := 2^76 - 2^70 - 2^74 - 1
  change N.Prime
  apply prime_of_trace (P := 3) (s := 68) (u := (N+1)/2^70) <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem prime78 : (2^78 - 2^73 - 2^77 - 1 : ℕ).Prime := by
  let N : ℕ := 2^78 - 2^73 - 2^77 - 1
  change N.Prime
  apply prime_of_trace (P := 5) (s := 71) (u := (N+1)/2^73) <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem prime80 : (2^80 - 2^44 - 2^60 - 1 : ℕ).Prime := by
  let N : ℕ := 2^80 - 2^44 - 2^60 - 1
  change N.Prime
  apply prime_of_trace (P := 3) (s := 42) (u := (N+1)/2^44) <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem prime82 : (2^82 - 2^72 - 2^80 - 1 : ℕ).Prime := by
  let N : ℕ := 2^82 - 2^72 - 2^80 - 1
  change N.Prime
  apply prime_of_trace (P := 4) (s := 70) (u := (N+1)/2^72) <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem prime84 : (2^84 - 2^78 - 2^82 - 1 : ℕ).Prime := by
  let N : ℕ := 2^84 - 2^78 - 2^82 - 1
  change N.Prime
  apply prime_of_trace (P := 3) (s := 76) (u := (N+1)/2^78) <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem prime86 : (2^86 - 2^71 - 2^83 - 1 : ℕ).Prime := by
  let N : ℕ := 2^86 - 2^71 - 2^83 - 1
  change N.Prime
  apply prime_of_trace (P := 3) (s := 69) (u := (N+1)/2^71) <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem prime88 : (2^88 - 2^62 - 2^70 - 1 : ℕ).Prime := by
  let N : ℕ := 2^88 - 2^62 - 2^70 - 1
  change N.Prime
  apply prime_of_trace (P := 3) (s := 60) (u := (N+1)/2^62) <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem prime90 : (2^90 - 2^83 - 2^87 - 1 : ℕ).Prime := by
  let N : ℕ := 2^90 - 2^83 - 2^87 - 1
  change N.Prime
  apply prime_of_trace (P := 3) (s := 81) (u := (N+1)/2^83) <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem prime92 : (2^92 - 2^80 - 2^84 - 1 : ℕ).Prime := by
  let N : ℕ := 2^92 - 2^80 - 2^84 - 1
  change N.Prime
  apply prime_of_trace (P := 3) (s := 78) (u := (N+1)/2^80) <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem prime94 : (2^94 - 2^81 - 2^85 - 1 : ℕ).Prime := by
  let N : ℕ := 2^94 - 2^81 - 2^85 - 1
  change N.Prime
  apply prime_of_trace (P := 9) (s := 79) (u := (N+1)/2^81) <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem prime96 : (2^96 - 2^58 - 2^90 - 1 : ℕ).Prime := by
  let N : ℕ := 2^96 - 2^58 - 2^90 - 1
  change N.Prime
  apply prime_of_trace (P := 3) (s := 56) (u := (N+1)/2^58) <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem prime98 : (2^98 - 2^91 - 2^97 - 1 : ℕ).Prime := by
  let N : ℕ := 2^98 - 2^91 - 2^97 - 1
  change N.Prime
  apply prime_of_trace (P := 3) (s := 89) (u := (N+1)/2^91) <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem prime100 : (2^100 - 2^92 - 2^96 - 1 : ℕ).Prime := by
  let N : ℕ := 2^100 - 2^92 - 2^96 - 1
  change N.Prime
  apply prime_of_trace (P := 3) (s := 90) (u := (N+1)/2^92) <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem prime102 : (2^102 - 2^93 - 2^97 - 1 : ℕ).Prime := by
  let N : ℕ := 2^102 - 2^93 - 2^97 - 1
  change N.Prime
  apply prime_of_trace (P := 5) (s := 91) (u := (N+1)/2^93) <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem prime104 : (2^104 - 2^95 - 2^103 - 1 : ℕ).Prime := by
  let N : ℕ := 2^104 - 2^95 - 2^103 - 1
  change N.Prime
  apply prime_of_trace (P := 5) (s := 93) (u := (N+1)/2^95) <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem prime106 : (2^106 - 2^103 - 2^105 - 1 : ℕ).Prime := by
  let N : ℕ := 2^106 - 2^103 - 2^105 - 1
  change N.Prime
  apply prime_of_trace (P := 3) (s := 101) (u := (N+1)/2^103) <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem prime108 : (2^108 - 2^94 - 2^106 - 1 : ℕ).Prime := by
  let N : ℕ := 2^108 - 2^94 - 2^106 - 1
  change N.Prime
  apply prime_of_trace (P := 3) (s := 92) (u := (N+1)/2^94) <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem prime110 : (2^110 - 2^99 - 2^107 - 1 : ℕ).Prime := by
  let N : ℕ := 2^110 - 2^99 - 2^107 - 1
  change N.Prime
  apply prime_of_trace (P := 3) (s := 97) (u := (N+1)/2^99) <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem prime112 : (2^112 - 2^91 - 2^107 - 1 : ℕ).Prime := by
  let N : ℕ := 2^112 - 2^91 - 2^107 - 1
  change N.Prime
  apply prime_of_trace (P := 5) (s := 89) (u := (N+1)/2^91) <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem prime114 : (2^114 - 2^104 - 2^110 - 1 : ℕ).Prime := by
  let N : ℕ := 2^114 - 2^104 - 2^110 - 1
  change N.Prime
  apply prime_of_trace (P := 3) (s := 102) (u := (N+1)/2^104) <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem prime116 : (2^116 - 2^100 - 2^112 - 1 : ℕ).Prime := by
  let N : ℕ := 2^116 - 2^100 - 2^112 - 1
  change N.Prime
  apply prime_of_trace (P := 3) (s := 98) (u := (N+1)/2^100) <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem prime118 : (2^118 - 2^110 - 2^112 - 1 : ℕ).Prime := by
  let N : ℕ := 2^118 - 2^110 - 2^112 - 1
  change N.Prime
  apply prime_of_trace (P := 3) (s := 108) (u := (N+1)/2^110) <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem prime120 : (2^120 - 2^94 - 2^102 - 1 : ℕ).Prime := by
  let N : ℕ := 2^120 - 2^94 - 2^102 - 1
  change N.Prime
  apply prime_of_trace (P := 3) (s := 92) (u := (N+1)/2^94) <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem prime122 : (2^122 - 2^112 - 2^118 - 1 : ℕ).Prime := by
  let N : ℕ := 2^122 - 2^112 - 2^118 - 1
  change N.Prime
  apply prime_of_trace (P := 3) (s := 110) (u := (N+1)/2^112) <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem prime124 : (2^124 - 2^113 - 2^121 - 1 : ℕ).Prime := by
  let N : ℕ := 2^124 - 2^113 - 2^121 - 1
  change N.Prime
  apply prime_of_trace (P := 5) (s := 111) (u := (N+1)/2^113) <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem prime126 : (2^126 - 2^121 - 2^123 - 1 : ℕ).Prime := by
  let N : ℕ := 2^126 - 2^121 - 2^123 - 1
  change N.Prime
  apply prime_of_trace (P := 3) (s := 119) (u := (N+1)/2^121) <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem prime130 : (2^130 - 2^126 - 2^128 - 1 : ℕ).Prime := by
  let N : ℕ := 2^130 - 2^126 - 2^128 - 1
  change N.Prime
  apply prime_of_trace (P := 3) (s := 124) (u := (N+1)/2^126) <;> decide +kernel

-- The seven witnesses at s = 6,...,12 are from @zainhash, PR #230038.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem prime192 : (2^192 - 2^104 - 2^168 - 1 : ℕ).Prime := by
  let N : ℕ := 2^192 - 2^104 - 2^168 - 1
  change N.Prime
  apply prime_of_trace (P := 3) (s := 102) (u := (N+1)/2^104) <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem prime384 : (2^384 - 2^195 - 2^323 - 1 : ℕ).Prime := by
  let N : ℕ := 2^384 - 2^195 - 2^323 - 1
  change N.Prime
  apply prime_of_trace (P := 5) (s := 193) (u := (N+1)/2^195) <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem prime768 : (2^768 - 2^484 - 2^740 - 1 : ℕ).Prime := by
  let N : ℕ := 2^768 - 2^484 - 2^740 - 1
  change N.Prime
  apply prime_of_trace (P := 3) (s := 482) (u := (N+1)/2^484) <;> decide +kernel

set_option maxRecDepth 6144 in
set_option maxHeartbeats 1800000 in
private theorem prime1536 : (2^1536 - 2^986 - 2^1498 - 1 : ℕ).Prime := by
  let N : ℕ := 2^1536 - 2^986 - 2^1498 - 1
  change N.Prime
  apply prime_of_trace (P := 3) (s := 984) (u := (N+1)/2^986) <;> decide +kernel

set_option maxRecDepth 12288 in
set_option maxHeartbeats 1800000 in
private theorem prime3072 : (2^3072 - 2^1938 - 2^2962 - 1 : ℕ).Prime := by
  let N : ℕ := 2^3072 - 2^1938 - 2^2962 - 1
  change N.Prime
  apply prime_of_trace (P := 3) (s := 1936) (u := (N+1)/2^1938) <;> decide +kernel

set_option maxRecDepth 24576 in
set_option maxHeartbeats 1800000 in
private theorem prime6144 : (2^6144 - 2^3172 - 2^5220 - 1 : ℕ).Prime := by
  let N : ℕ := 2^6144 - 2^3172 - 2^5220 - 1
  change N.Prime
  apply prime_of_trace (P := 3) (s := 3170) (u := (N+1)/2^3172) <;> decide +kernel

set_option maxRecDepth 49152 in
set_option maxHeartbeats 1800000 in
private theorem prime12288 : (2^12288 - 2^8165 - 2^12261 - 1 : ℕ).Prime := by
  let N : ℕ := 2^12288 - 2^8165 - 2^12261 - 1
  change N.Prime
  apply prime_of_trace (P := 5) (s := 8163) (u := (N+1)/2^8165) <;> decide +kernel

set_option maxHeartbeats 2000000 in
theorem even_small (L : ℕ) (hpos : 0 < L) (he : Even L) (hle : L ≤ 130) :
    (∃ s : ℕ, L = 2^s) ∨
    ∃ j k : ℕ, j < k ∧ k < L ∧ (2^L - 2^j - 2^k - 1).Prime := by
  obtain ⟨a,ha⟩ := he
  have hlo : 1 ≤ a := by omega
  have hup : a ≤ 65 := by omega
  subst L
  interval_cases a
  · exact .inl ⟨1, by decide⟩
  · exact .inl ⟨2, by decide⟩
  · exact .inr ⟨3,5,by decide,by decide,prime6⟩
  · exact .inl ⟨3, by decide⟩
  · exact .inr ⟨7,9,by decide,by decide,prime10⟩
  · exact .inr ⟨3,11,by decide,by decide,prime12⟩
  · exact .inr ⟨11,13,by decide,by decide,prime14⟩
  · exact .inl ⟨4, by decide⟩
  · exact .inr ⟨12,14,by decide,by decide,prime18⟩
  · exact .inr ⟨14,18,by decide,by decide,prime20⟩
  · exact .inr ⟨17,21,by decide,by decide,prime22⟩
  · exact .inr ⟨2,10,by decide,by decide,prime24⟩
  · exact .inr ⟨15,23,by decide,by decide,prime26⟩
  · exact .inr ⟨21,25,by decide,by decide,prime28⟩
  · exact .inr ⟨26,28,by decide,by decide,prime30⟩
  · exact .inl ⟨5, by decide⟩
  · exact .inr ⟨27,29,by decide,by decide,prime34⟩
  · exact .inr ⟨31,35,by decide,by decide,prime36⟩
  · exact .inr ⟨31,35,by decide,by decide,prime38⟩
  · exact .inr ⟨25,33,by decide,by decide,prime40⟩
  · exact .inr ⟨37,39,by decide,by decide,prime42⟩
  · exact .inr ⟨33,41,by decide,by decide,prime44⟩
  · exact .inr ⟨43,45,by decide,by decide,prime46⟩
  · exact .inr ⟨31,47,by decide,by decide,prime48⟩
  · exact .inr ⟨41,49,by decide,by decide,prime50⟩
  · exact .inr ⟨42,46,by decide,by decide,prime52⟩
  · exact .inr ⟨50,52,by decide,by decide,prime54⟩
  · exact .inr ⟨39,47,by decide,by decide,prime56⟩
  · exact .inr ⟨55,57,by decide,by decide,prime58⟩
  · exact .inr ⟨50,58,by decide,by decide,prime60⟩
  · exact .inr ⟨45,57,by decide,by decide,prime62⟩
  · exact .inl ⟨6, by decide⟩
  · exact .inr ⟨59,63,by decide,by decide,prime66⟩
  · exact .inr ⟨59,63,by decide,by decide,prime68⟩
  · exact .inr ⟨61,69,by decide,by decide,prime70⟩
  · exact .inr ⟨55,63,by decide,by decide,prime72⟩
  · exact .inr ⟨67,71,by decide,by decide,prime74⟩
  · exact .inr ⟨70,74,by decide,by decide,prime76⟩
  · exact .inr ⟨73,77,by decide,by decide,prime78⟩
  · exact .inr ⟨44,60,by decide,by decide,prime80⟩
  · exact .inr ⟨72,80,by decide,by decide,prime82⟩
  · exact .inr ⟨78,82,by decide,by decide,prime84⟩
  · exact .inr ⟨71,83,by decide,by decide,prime86⟩
  · exact .inr ⟨62,70,by decide,by decide,prime88⟩
  · exact .inr ⟨83,87,by decide,by decide,prime90⟩
  · exact .inr ⟨80,84,by decide,by decide,prime92⟩
  · exact .inr ⟨81,85,by decide,by decide,prime94⟩
  · exact .inr ⟨58,90,by decide,by decide,prime96⟩
  · exact .inr ⟨91,97,by decide,by decide,prime98⟩
  · exact .inr ⟨92,96,by decide,by decide,prime100⟩
  · exact .inr ⟨93,97,by decide,by decide,prime102⟩
  · exact .inr ⟨95,103,by decide,by decide,prime104⟩
  · exact .inr ⟨103,105,by decide,by decide,prime106⟩
  · exact .inr ⟨94,106,by decide,by decide,prime108⟩
  · exact .inr ⟨99,107,by decide,by decide,prime110⟩
  · exact .inr ⟨91,107,by decide,by decide,prime112⟩
  · exact .inr ⟨104,110,by decide,by decide,prime114⟩
  · exact .inr ⟨100,112,by decide,by decide,prime116⟩
  · exact .inr ⟨110,112,by decide,by decide,prime118⟩
  · exact .inr ⟨94,102,by decide,by decide,prime120⟩
  · exact .inr ⟨112,118,by decide,by decide,prime122⟩
  · exact .inr ⟨113,121,by decide,by decide,prime124⟩
  · exact .inr ⟨121,123,by decide,by decide,prime126⟩
  · exact .inl ⟨7, by decide⟩
  · exact .inr ⟨126,128,by decide,by decide,prime130⟩

/-- Together with the new length 24576 this fills the cofactor-three
range through s = 13. The smaller exponents follow from even_small. -/
theorem cofactor_three (s : ℕ) (hs : 6 ≤ s) (hs' : s ≤ 13) :
    ∃ j k : ℕ, j < k ∧ k < 3 * 2^s ∧
      (2^(3 * 2^s) - 2^j - 2^k - 1).Prime := by
  interval_cases s
  · rw [show (3 : ℕ) * 2^6 = 192 by decide]
    exact ⟨104,168,by decide,by decide,prime192⟩
  · rw [show (3 : ℕ) * 2^7 = 384 by decide]
    exact ⟨195,323,by decide,by decide,prime384⟩
  · rw [show (3 : ℕ) * 2^8 = 768 by decide]
    exact ⟨484,740,by decide,by decide,prime768⟩
  · rw [show (3 : ℕ) * 2^9 = 1536 by decide]
    exact ⟨986,1498,by decide,by decide,prime1536⟩
  · rw [show (3 : ℕ) * 2^10 = 3072 by decide]
    exact ⟨1938,2962,by decide,by decide,prime3072⟩
  · rw [show (3 : ℕ) * 2^11 = 6144 by decide]
    exact ⟨3172,5220,by decide,by decide,prime6144⟩
  · rw [show (3 : ℕ) * 2^12 = 12288 by decide]
    exact ⟨8165,12261,by decide,by decide,prime12288⟩
  · rw [show (3 : ℕ) * 2^13 = 24576 by decide]
    exact ⟨15801,23993,by decide,by decide,length24576⟩

end EvenBitTrace

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/638e1a870def91bef20cf8c31e6687cf0932698d/proofs/oeis-a000225.R2.H3.lean
-- Adapted from the Fermat-divisor argument attributed there to ehsanmok.
-- The length L here can have an arbitrary odd part.

/-- At a prime pair of length L ≥ 6, every power of two dividing L also
divides the gap between the exponents. -/
theorem gap_dvd {L j k r : ℕ} (hl : 6 ≤ L) (hjk : j < k) (hkl : k < L)
    (hd : 2^r ∣ L) (hp : Nat.Prime (2^L - 2^j - 2^k - 1)) : 2^r ∣ k-j := by
  obtain ⟨s, u, hu, hgap⟩ := Nat.exists_eq_two_pow_mul_odd (n := k-j) (by omega)
  by_cases hrs : r ≤ s
  · rw [hgap]
    exact dvd_mul_of_dvd_left (pow_dvd_pow 2 hrs) u
  have hlen : 2^s * 2 ∣ L := by
    rw [← pow_succ]
    exact dvd_trans (pow_dvd_pow 2 (by omega : s+1 ≤ r)) hd
  -- With d = 2^s, both 2^L - 1 and 2^j + 2^k vanish modulo 2^d + 1.
  have hm : 2^(2^s) + 1 ∣ 2^L - 1 := by
    apply dvd_trans _ (Nat.pow_sub_one_dvd_pow_sub_one 2 hlen)
    rw [pow_mul, sq]
    refine ⟨2^(2^s) - 1, ?_⟩
    rw [Nat.mul_sub, Nat.mul_one, Nat.add_mul, one_mul]
    omega
  have hsum : 2^(2^s) + 1 ∣ 2^j + 2^k := by
    have h : 2^(2^s) + 1 ∣ (2^(2^s))^u + 1^u := hu.nat_add_dvd_pow_add_pow _ _
    rw [one_pow, ← pow_mul] at h
    rw [show k = j + 2^s * u by omega]
    simpa [pow_add, Nat.mul_add, Nat.mul_comm, Nat.add_comm] using h.mul_left (2^j)
  have hf : 2^(2^s) + 1 ∣ 2^L - 2^j - 2^k - 1 := by
    rw [show 2^L - 2^j - 2^k - 1 = (2^L-1) - (2^j + 2^k) by omega]
    exact Nat.dvd_sub hm hsum
  have hbound : 2^s + 4 ≤ L := by
    have hle := Nat.le_of_dvd (by omega : 0 < L) hlen
    by_cases hs : s ≤ 1
    · have hsmall : 2^s ≤ 2 := Nat.pow_le_pow_right (by decide : 0 < 2) hs
      omega
    · have hbig : 4 ≤ 2^s := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ s by omega)
      omega
  have hlarge := Nat.pow_le_pow_right (by decide : 0 < 2) hbound
  rw [pow_add] at hlarge
  change 2^(2^s) * 16 ≤ 2^L at hlarge
  have hx : 1 ≤ 2^(2^s) := Nat.one_le_two_pow
  have hj : 2 * 2^j ≤ 2^k := by
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by decide : 0 < 2) hjk
  have hk : 2 * 2^k ≤ 2^L := by
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by decide : 0 < 2) hkl
  rcases hp.eq_one_or_self_of_dvd _ hf with h | h <;> omega

/-- The geometric quotient of x^q + 1 by x + 1 is odd for every odd exponent q.
Thus a long trailing string of ones forces the base of a prime power to be large. -/
theorem exponent_dvd {x q j : ℕ} (hx : 1 < x) (hq : q.Prime) (hj : 3 ≤ j)
    (hd : 2^j ∣ x^q+1) : q ≠ 2 ∧ 2^j ∣ x+1 := by
  have hne : q ≠ 2 := by
    intro h
    have h4 : 4 ∣ x ^ 2 + 1 := by
      rw [h] at hd
      exact (Nat.pow_dvd_pow 2 (by omega : 2 ≤ j)).trans hd
    have hzero := Nat.mod_eq_zero_of_dvd h4
    rw [Nat.add_mod, Nat.pow_mod] at hzero
    rcases (show x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 by omega) with
      he | he | he | he <;> rw [he] at hzero <;> contradiction
  refine ⟨hne, ?_⟩
  have factor (n : ℕ) : ∃ r : ℕ, x ^ (2*n+1) + 1 = (x+1) * r ∧ Odd r := by
    induction n with
    | zero => exact ⟨1, by simp, odd_one⟩
    | succ n ih =>
      obtain ⟨r, hr, s, hs⟩ := ih
      obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : x ≠ 0)
      refine ⟨2*s*x^2 + t*(t+1) + 1, ?_, ?_⟩
      · rw [show 2 * n.succ + 1 = (2*n+1)+2 by omega, pow_add]
        suffices x^(2*n+1)*x^2 + 1 + x^2 =
            (x+1)*(2*s*x^2 + t*(t+1) + 1) + x^2 from Nat.add_right_cancel this
        rw [show x^(2*n+1)*x^2 + 1 + x^2 = (x^(2*n+1)+1)*x^2 + 1 by ring,
          hr, hs, ht, Nat.succ_eq_add_one]
        ring
      · obtain ⟨w, hw⟩ := Nat.even_mul_succ_self t
        exact ⟨s*x^2+w, by rw [hw]; ring⟩
  obtain ⟨n, hn⟩ := hq.eq_two_or_odd'.resolve_left hne
  obtain ⟨r, hr, hodd⟩ := factor n
  rw [hn, hr] at hd
  exact (hodd.coprime_two_left.pow_left j).dvd_of_dvd_mul_right hd

theorem exponent_bound {x q L j : ℕ} (hx : 1 < x) (hq : q.Prime) (hj : 3 ≤ j)
    (hd : 2^j ∣ x^q+1) (hlt : x^q < 2^L) : q ≠ 2 ∧ q*(j-1) < L := by
  obtain ⟨hne, hd'⟩ := exponent_dvd hx hq hj hd
  refine ⟨hne, ?_⟩
  have hx' : 2 ^ (j-1) ≤ x := by
    have hle := Nat.le_of_dvd (by omega : 0 < x+1) hd'
    rw [show j = j - 1 + 1 by omega, pow_succ] at hle
    omega
  by_contra! h
  have hpow : 2 ^ L ≤ x ^ q := calc
    2 ^ L ≤ (2 : ℕ) ^ (q * (j-1)) := Nat.pow_le_pow_right (by decide) h
    _ = (2 ^ (j-1)) ^ q := by rw [Nat.mul_comm q, pow_mul]
    _ ≤ x ^ q := Nat.pow_le_pow_left hx' _
  exact (Nat.not_lt_of_ge hpow) hlt

/-
Local obstructions to odd prime powers in the two-deleted-bit problem.

In each congruence test the first bit mask contains the possible residues of D
modulo the common period. Each subsequent mask contains all qth powers modulo
the corresponding modulus. The kernel checks both containments independently,
then checks that no pair of exponent residues passes every test.
-/

namespace WuPowers

/-- Reduce a base-two exponent using any certified period. -/
private lemma periodic {m T a b : ℕ} (hp : 2 ^ T ≡ 1 [MOD m]) (he : a ≡ b [MOD T]) :
    2 ^ a ≡ 2 ^ b [MOD m] := by
  have step (n : ℕ) : 2 ^ n ≡ 2 ^ (n % T) [MOD m] := by
    calc
      2 ^ n = 2 ^ (n % T) * (2 ^ T) ^ (n / T) := by
        rw [← pow_mul, ← pow_add, Nat.mod_add_div]
      _ ≡ 2 ^ (n % T) * 1 ^ (n / T) [MOD m] := (hp.pow _).mul_left _
      _ = 2 ^ (n % T) := by rw [one_pow, mul_one]
  have h : a % T = b % T := he
  exact (step a).trans (by rw [h]; exact (step b).symm)

/-- The set of allowed power residues modulo m is encoded by the bits of M. -/
private lemma necessary_bit {u D j b q x : ℕ} (T m M : ℕ)
    (h : 2 ^ (u * D) = x ^ q + 2 ^ j + 2 ^ (j + b * D) + 1)
    (hm : 0 < m) (hp : 2 ^ T ≡ 1 [MOD m])
    (hM : ∀ z : Fin m, Nat.testBit M (z.val ^ q % m) = true) :
    Nat.testBit M ((2 ^ (u * (D % T)) + (m - 1) *
      (2 ^ (j % T) + 2 ^ (j % T + b * (D % T)) + 1)) % m) = true := by
  have hd := Nat.mod_modEq D T
  have hj := Nat.mod_modEq j T
  have he := (periodic hp (hd.mul_left u)).add
    ((((periodic hp hj).add (periodic hp (hj.add (hd.mul_left b)))).add_right 1).mul_left (m - 1))
  have hsub (z : ℕ) : x ^ q + z + (m - 1) * z = x ^ q + m * z := by
    rw [add_assoc, ← one_add_mul, show 1 + (m - 1) = m by omega]
  have hnat : 2 ^ (u * D) + (m - 1) * (2 ^ j + 2 ^ (j + b * D) + 1) ≡ x ^ q [MOD m] := by
    rw [h, add_assoc (x ^ q) (2 ^ j), add_assoc (x ^ q) _ 1, hsub]
    simp [Nat.ModEq]
  have hz : (2 ^ (u * (D % T)) + (m - 1) *
      (2 ^ (j % T) + 2 ^ (j % T + b * (D % T)) + 1)) % m = (x % m) ^ q % m :=
    (he.trans hnat).trans ((Nat.mod_modEq x m).pow q).symm
  rw [hz]
  exact hM ⟨x % m, Nat.mod_lt _ hm⟩


/-- The residues of D are generated by starting at 2 and doubling. -/
private lemma good_residue {D : ℕ} (hD : ∃ s : ℕ, 1 ≤ s ∧ D = 2 ^ s)
    (T A : ℕ) (ht : 0 < T) (h0 : Nat.testBit A (2 % T) = true)
    (hs : ∀ z : Fin T, Nat.testBit A z.val = true → Nat.testBit A (z.val * 2 % T) = true) :
    Nat.testBit A (D % T) = true := by
  obtain ⟨s, h, rfl⟩ := hD
  induction s, h using Nat.le_induction with
  | base => simpa using h0
  | succ n _ ih =>
    have hstep := hs ⟨2 ^ n % T, Nat.mod_lt _ ht⟩ ih
    rw [pow_succ, Nat.mul_mod]
    simpa [Nat.mul_mod] using hstep

private lemma table_3_3 :
    ∀ d : Fin 6, Nat.testBit 20 d.val = true →
      ∀ r : Fin 6, ∀ c : Fin 2,
        Nat.testBit 67
          ((2 ^ (3 * d.val) + (7 - 1) *
            (2 ^ r.val + 2 ^ (r.val + (c.val + 1) * d.val) + 1)) % 7) = true →
        Nat.testBit 259
          ((2 ^ (3 * d.val) + (9 - 1) *
            (2 ^ r.val + 2 ^ (r.val + (c.val + 1) * d.val) + 1)) % 9) = true →
        False := by decide +kernel

private lemma table_3_5 :
    ∀ d : Fin 20, Nat.testBit 69908 d.val = true →
      ∀ r : Fin 20, ∀ c : Fin 2,
        Nat.testBit 1027
          ((2 ^ (3 * d.val) + (11 - 1) *
            (2 ^ r.val + 2 ^ (r.val + (c.val + 1) * d.val) + 1)) % 11) = true →
        Nat.testBit 1174405219
          ((2 ^ (3 * d.val) + (31 - 1) *
            (2 ^ r.val + 2 ^ (r.val + (c.val + 1) * d.val) + 1)) % 31) = true →
        Nat.testBit 17039491
          ((2 ^ (3 * d.val) + (25 - 1) *
            (2 ^ r.val + 2 ^ (r.val + (c.val + 1) * d.val) + 1)) % 25) = true →
        False := by decide +kernel

private lemma table_3_7 :
    ∀ d : Fin 28, Nat.testBit 65812 d.val = true →
      ∀ r : Fin 28, ∀ c : Fin 2,
        Nat.testBit 268570627
          ((2 ^ (3 * d.val) + (29 - 1) *
            (2 ^ r.val + 2 ^ (r.val + (c.val + 1) * d.val) + 1)) % 29) = true →
        Nat.testBit 4604204941507
          ((2 ^ (3 * d.val) + (43 - 1) *
            (2 ^ r.val + 2 ^ (r.val + (c.val + 1) * d.val) + 1)) % 43) = true →
        Nat.testBit 5192653385580806378763603889389571
          ((2 ^ (3 * d.val) + (113 - 1) *
            (2 ^ r.val + 2 ^ (r.val + (c.val + 1) * d.val) + 1)) % 113) = true →
        False := by decide +kernel

private lemma table_5_3 :
    ∀ d : Fin 10, Nat.testBit 340 d.val = true →
      ∀ r : Fin 10, ∀ c : Fin 4,
        Nat.testBit 1753317655
          ((2 ^ (5 * d.val) + (31 - 1) *
            (2 ^ r.val + 2 ^ (r.val + (c.val + 1) * d.val) + 1)) % 31) = true →
        False := by decide +kernel

private lemma table_5_5 :
    ∀ d : Fin 10, Nat.testBit 340 d.val = true →
      ∀ r : Fin 10, ∀ c : Fin 4,
        Nat.testBit 1027
          ((2 ^ (5 * d.val) + (11 - 1) *
            (2 ^ r.val + 2 ^ (r.val + (c.val + 1) * d.val) + 1)) % 11) = true →
        Nat.testBit 1174405219
          ((2 ^ (5 * d.val) + (31 - 1) *
            (2 ^ r.val + 2 ^ (r.val + (c.val + 1) * d.val) + 1)) % 31) = true →
        False := by decide +kernel

private lemma table_5_7 :
    ∀ d : Fin 28, Nat.testBit 65812 d.val = true →
      ∀ r : Fin 28, ∀ c : Fin 4,
        Nat.testBit 268570627
          ((2 ^ (5 * d.val) + (29 - 1) *
            (2 ^ r.val + 2 ^ (r.val + (c.val + 1) * d.val) + 1)) % 29) = true →
        Nat.testBit 5192653385580806378763603889389571
          ((2 ^ (5 * d.val) + (113 - 1) *
            (2 ^ r.val + 2 ^ (r.val + (c.val + 1) * d.val) + 1)) % 113) = true →
        Nat.testBit 85071129849152390863170700109527121923
          ((2 ^ (5 * d.val) + (127 - 1) *
            (2 ^ r.val + 2 ^ (r.val + (c.val + 1) * d.val) + 1)) % 127) = true →
        False := by decide +kernel

/-- For either thin even-length family, a stride candidate cannot be a cube,
fifth power or seventh power. This version avoids truncated subtraction. -/
theorem no_small_odd_power (u D j b q x : ℕ)
    (hu : u = 3 ∨ u = 5) (hD : ∃ s : ℕ, 1 ≤ s ∧ D = 2 ^ s)
    (hb : 0 < b ∧ b < u) (hq : q = 3 ∨ q = 5 ∨ q = 7) :
    2 ^ (u * D) ≠ x ^ q + 2 ^ j + 2 ^ (j + b * D) + 1 := by
  intro h
  obtain ⟨c, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.1.ne'
  rcases hu with rfl | rfl <;> rcases hq with rfl | rfl | rfl
  · exact table_3_3 ⟨D % 6, Nat.mod_lt _ (by decide)⟩
      (good_residue hD 6 20 (by decide) (by decide) (by decide +kernel))
      ⟨j % 6, Nat.mod_lt _ (by decide)⟩ ⟨c, by omega⟩
      (necessary_bit 6 7 67 h (by decide) (by decide) (by decide +kernel))
      (necessary_bit 6 9 259 h (by decide) (by decide) (by decide +kernel))
  · exact table_3_5 ⟨D % 20, Nat.mod_lt _ (by decide)⟩
      (good_residue hD 20 69908 (by decide) (by decide) (by decide +kernel))
      ⟨j % 20, Nat.mod_lt _ (by decide)⟩ ⟨c, by omega⟩
      (necessary_bit 20 11 1027 h (by decide) (by decide) (by decide +kernel))
      (necessary_bit 20 31 1174405219 h (by decide) (by decide) (by decide +kernel))
      (necessary_bit 20 25 17039491 h (by decide) (by decide) (by decide +kernel))
  · exact table_3_7 ⟨D % 28, Nat.mod_lt _ (by decide)⟩
      (good_residue hD 28 65812 (by decide) (by decide) (by decide +kernel))
      ⟨j % 28, Nat.mod_lt _ (by decide)⟩ ⟨c, by omega⟩
      (necessary_bit 28 29 268570627 h (by decide) (by decide) (by decide +kernel))
      (necessary_bit 28 43 4604204941507 h (by decide) (by decide) (by decide +kernel))
      (necessary_bit 28 113 5192653385580806378763603889389571 h (by decide) (by decide) (by decide +kernel))
  · exact table_5_3 ⟨D % 10, Nat.mod_lt _ (by decide)⟩
      (good_residue hD 10 340 (by decide) (by decide) (by decide +kernel))
      ⟨j % 10, Nat.mod_lt _ (by decide)⟩ ⟨c, by omega⟩
      (necessary_bit 10 31 1753317655 h (by decide) (by decide) (by decide +kernel))
  · exact table_5_5 ⟨D % 10, Nat.mod_lt _ (by decide)⟩
      (good_residue hD 10 340 (by decide) (by decide) (by decide +kernel))
      ⟨j % 10, Nat.mod_lt _ (by decide)⟩ ⟨c, by omega⟩
      (necessary_bit 10 11 1027 h (by decide) (by decide) (by decide +kernel))
      (necessary_bit 10 31 1174405219 h (by decide) (by decide) (by decide +kernel))
  · exact table_5_7 ⟨D % 28, Nat.mod_lt _ (by decide)⟩
      (good_residue hD 28 65812 (by decide) (by decide) (by decide +kernel))
      ⟨j % 28, Nat.mod_lt _ (by decide)⟩ ⟨c, by omega⟩
      (necessary_bit 28 29 268570627 h (by decide) (by decide) (by decide +kernel))
      (necessary_bit 28 113 5192653385580806378763603889389571 h (by decide) (by decide) (by decide +kernel))
      (necessary_bit 28 127 85071129849152390863170700109527121923 h (by decide) (by decide) (by decide +kernel))

/-- Legal candidate form, with the same order of subtraction as in AllComposite. -/
theorem no_small_odd_power_sub (u D j b q x : ℕ)
    (hu : u = 3 ∨ u = 5) (hD : ∃ s : ℕ, 1 ≤ s ∧ D = 2 ^ s)
    (hb : 0 < b ∧ b < u) (hj : j + b * D < u * D)
    (hq : q = 3 ∨ q = 5 ∨ q = 7) :
    2 ^ (u * D) - 2 ^ j - 2 ^ (j + b * D) - 1 ≠ x ^ q := by
  intro heq
  have hd : 0 < D := by
    obtain ⟨s, _, rfl⟩ := hD
    exact Nat.two_pow_pos _
  have hstep := Nat.mul_pos hb.1 hd
  have hlow : 2 ^ j < 2 ^ (j + b * D) :=
    Nat.pow_lt_pow_right (by decide) (by omega)
  have hhigh : 2 ^ (j + b * D) * 2 ≤ 2 ^ (u * D) := by
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by decide) hj
  apply no_small_odd_power u D j b q x hu hD hb hq
  omega

end WuPowers

namespace WuPowers

/-- The odd power is linear modulo the square of x+1. -/
private lemma linear_odd_power (x q : ℕ) (ho : Odd q) :
    x ^ q + 1 ≡ q * (x + 1) [MOD (x + 1) ^ 2] := by
  obtain ⟨t, rfl⟩ := ho
  induction t with
  | zero => simp [Nat.ModEq]
  | succ t ih =>
    have key : x ^ 2 * (x + 1) ≡ x + 1 [MOD (x + 1) ^ 2] := by
      calc
        _ ≡ x ^ 2 * (x + 1) + (x + 1) ^ 2 [MOD (x + 1) ^ 2] := by simp [Nat.ModEq]
        _ = x + 1 + x * (x + 1) ^ 2 := by ring
        _ ≡ x + 1 [MOD (x + 1) ^ 2] := by simp [Nat.ModEq]
    apply Nat.ModEq.add_right_cancel' (x ^ 2)
    calc
      _ = x ^ 2 * (x ^ (2 * t + 1) + 1) + 1 := by ring
      _ ≡ x ^ 2 * ((2 * t + 1) * (x + 1)) + 1 [MOD (x + 1) ^ 2] :=
        (ih.mul_left _).add_right _
      _ = (2 * t + 1) * (x ^ 2 * (x + 1)) + 1 := by ring
      _ ≡ (2 * t + 1) * (x + 1) + 1 [MOD (x + 1) ^ 2] :=
        (key.mul_left _).add_right _
      _ ≡ (2 * t + 1) * (x + 1) + 1 + (x + 1) ^ 2 [MOD (x + 1) ^ 2] := by
        simp [Nat.ModEq]
      _ = (2 * (t + 1) + 1) * (x + 1) + x ^ 2 := by ring

/-- A second binary block excludes all remaining powers in the stated range. -/
theorem large_power_cutoff {x q L j b D : ℕ}
    (hj : 3 ≤ j) (hb : 0 < b) (hL : L ≤ 5 * D)
    (hq : 11 ≤ q) (ho : Odd q) (hql : q * (j - 1) < L)
    (hd : 2 ^ j ∣ x + 1)
    (h : 2 ^ L = x ^ q + 2 ^ j + 2 ^ (j + b * D) + 1) :
    22 * j < L + 55 := by
  by_contra hbad
  have hmin := Nat.mul_le_mul_right (j - 1) hq
  have hq' : q ≤ 21 := by
    by_contra hn
    have := Nat.mul_le_mul_right (j - 1) (show 22 ≤ q by omega)
    omega
  have hgap : j ≤ b * D := by
    have := Nat.mul_le_mul_right D (show 1 ≤ b by omega)
    omega
  have hA : 2 ^ (2 * j) ∣ 2 ^ L := pow_dvd_pow _ (by omega)
  have hB : 2 ^ (2 * j) ∣ 2 ^ (j + b * D) := pow_dvd_pow _ (by omega)
  have hdiv : 2 ^ (2 * j) ∣ x ^ q + 1 + 2 ^ j := by
    apply (Nat.dvd_add_iff_left hB).mpr
    rw [show x ^ q + 1 + 2 ^ j + 2 ^ (j + b * D) = 2 ^ L by omega]
    exact hA
  have hsq : 2 ^ (2 * j) ∣ (x + 1) ^ 2 := by
    rw [Nat.mul_comm 2 j, pow_mul]
    exact pow_dvd_pow_of_dvd hd 2
  have he := ((linear_odd_power x q ho).of_dvd hsq).add_right (2 ^ j)
  have hdiv' := Nat.modEq_zero_iff_dvd.mp (he.symm.trans (Nat.modEq_zero_iff_dvd.mpr hdiv))
  have hpos : 0 < 2 ^ j := Nat.two_pow_pos _
  have hsize := Nat.le_of_dvd (show 0 < q * (x + 1) + 2 ^ j by omega) hdiv'
  have hbase := Nat.le_of_dvd (Nat.succ_pos x) hd
  have h8 : 8 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hj
  have hmul := Nat.mul_le_mul_right (x + 1) hq'
  have hlow : 2 ^ (2 * j - 5) ≤ x := by
    apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < (2 : ℕ) ^ 5)
    rw [← pow_add, Nat.sub_add_cancel (by omega : 5 ≤ 2 * j)]
    change 2 ^ (2 * j) ≤ x * 32
    omega
  have hpow : 2 ^ L ≤ x ^ q := by
    calc
      _ ≤ 2 ^ ((2 * j - 5) * 11) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = (2 ^ (2 * j - 5)) ^ 11 := pow_mul _ _ _
      _ ≤ x ^ 11 := Nat.pow_le_pow_left hlow _
      _ ≤ x ^ q := Nat.pow_le_pow_right (by omega) hq
  apply Nat.not_lt_of_ge hpow
  rw [h]
  exact Nat.lt_succ_of_le ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))

end WuPowers

namespace OMA.R_oeis_a000225_R2_H2_R1

open OMA.S_oeis_a000225

/-- For the two smallest odd cofactors we may count prime powers once
the first zero position reaches (L+55)/22. -/
def H1 : Prop :=
  ∀ s u : ℕ, 1 ≤ s → (u = 3 ∨ u = 5) → (u = 3 → 13 < s) → 130 < u * 2^s →
    let D := 2^s
    let L := u * D
    ∃ j b : ℕ, 0 < b ∧ b < u ∧ j + b*D < L ∧
      let n := 2^L - 2^j - 2^(j+b*D) - 1
      n.Prime ∨ (3 ≤ j ∧ L+55 ≤ 22*j ∧ IsPrimePow n)

/-- For larger odd cofactors the elementary cutoff suffices. -/
def H2 : Prop :=
  ∀ s u : ℕ, 1 ≤ s → Odd u → 7 ≤ u → 130 < u * 2^s →
    let D := 2^s
    let L := u * D
    ∃ j b : ℕ, 0 < b ∧ b < u ∧ j + b*D < L ∧
      let n := 2^L - 2^j - 2^(j+b*D) - 1
      n.Prime ∨ (3 ≤ j ∧ L ≤ 3*(j-1) ∧ IsPrimePow n)

private theorem nontrivial_power {n : ℕ} (hn : IsPrimePow n) (hc : ¬n.Prime) :
    ∃ x q : ℕ, 1 < x ∧ q.Prime ∧ n = x^q := by
  obtain ⟨p,e,hp,he,h⟩ := (isPrimePow_nat_iff n).mp hn
  have hne : e ≠ 1 := by
    intro h1
    rw [h1,pow_one] at h
    exact hc (h ▸ hp)
  obtain ⟨q,hq,d,hd⟩ := Nat.exists_prime_and_dvd hne
  have hdpos : d ≠ 0 := by intro h0; simp [h0] at hd; omega
  refine ⟨p^d,q,one_lt_pow₀ hp.one_lt hdpos,hq,?_⟩
  rw [← pow_mul, Nat.mul_comm d q, ← hd, h]

/-- At a high enough first zero bit a prime power must already be prime. -/
theorem prime_in_window {s u j b : ℕ} (hs : 1 ≤ s) (hb : 0 < b ∧ b < u)
    (hk : j+b*2^s < u*2^s) (hj : 3 ≤ j)
    (hwin : u*2^s ≤ 3*(j-1) ∨ ((u=3 ∨ u=5) ∧ u*2^s+55 ≤ 22*j))
    (hpow : IsPrimePow (2^(u*2^s) - 2^j - 2^(j+b*2^s) - 1 : ℕ)) :
    (2^(u*2^s) - 2^j - 2^(j+b*2^s) - 1 : ℕ).Prime := by
  by_contra hcomp
  obtain ⟨x,q,hx,hq,hn⟩ := nontrivial_power hpow hcomp
  have hxp : 0 < x^q := pow_pos (by omega) _
  have he : 2^(u*2^s) = x^q + 2^j + 2^(j+b*2^s) + 1 := by omega
  have hd : 2^j ∣ x^q+1 := by
    have h₁ := Nat.pow_dvd_pow 2 (show j ≤ u*2^s by omega)
    have h₂ := Nat.pow_dvd_pow 2 (show j ≤ j+b*2^s by omega)
    rw [show x^q+1 = 2^(u*2^s) - (2^j + 2^(j+b*2^s)) by omega]
    exact Nat.dvd_sub h₁ (dvd_add (dvd_refl _) h₂)
  have hlt : x^q < 2^(u*2^s) := by
    rw [he]
    exact Nat.lt_succ_of_le ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  obtain ⟨hne,hql⟩ := exponent_bound hx hq hj hd hlt
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  rcases hwin with hwin | ⟨hu,hwin⟩
  · have := Nat.mul_le_mul_right (j-1) hq3
    omega
  have hq11 : 11 ≤ q := by
    by_contra! hlt
    have hsmall : q = 3 ∨ q = 5 ∨ q = 7 := by
      interval_cases q <;> first | omega | norm_num at hq
    exact WuPowers.no_small_odd_power u (2^s) j b q x hu ⟨s,hs,rfl⟩ hb hsmall he
  have hL : u*2^s ≤ 5*2^s := Nat.mul_le_mul_right _ (by omega)
  have hdiv := (exponent_dvd hx hq hj hd).2
  have hh := WuPowers.large_power_cutoff hj hb.1 hL hq11 (hq.odd_of_ne_two hne) hql hdiv he
  omega

theorem main : H1 → H2 → OMA.R_oeis_a000225_R2.H2 := by
  intro small large m hev hAll
  by_cases hle : m+1 ≤ 130
  · rcases EvenBitTrace.even_small (m+1) (by omega) hev hle with ⟨s,hs⟩ | ⟨j,k,hjk,hk,hp⟩
    · exact ⟨s,by omega⟩
    · exact (hAll j k hjk (by omega) hp).elim
  obtain ⟨s,u,hu,hLen⟩ := Nat.exists_eq_two_pow_mul_odd (n := m+1) (by omega)
  have hs : 1 ≤ s := by
    by_contra! h
    rw [show s = 0 by omega,pow_zero,one_mul] at hLen
    exact (Nat.not_even_iff_odd.mpr hu) (hLen ▸ hev)
  rw [Nat.mul_comm] at hLen
  by_cases hu1 : u = 1
  · subst u
    rw [one_mul] at hLen
    exact ⟨s,by omega⟩
  exfalso
  have hlarge : 130 < u*2^s := by omega
  by_cases hsmall : u=3 ∨ u=5
  · have htail : u=3 → 13 < s := by
      intro hu3
      subst u
      by_contra! hs'
      have hlo : 6 ≤ s := by
        by_contra! hlow
        have := Nat.pow_le_pow_right (by decide : 0 < 2) (show s ≤ 5 by omega)
        omega
      obtain ⟨j,k,hjk,hk,hp⟩ := EvenBitTrace.cofactor_three s hlo hs'
      exact hAll j k hjk (by omega) (hLen.symm ▸ hp)
    obtain ⟨j,b,hb,hbu,hk,hp⟩ := small s u hs hsmall htail hlarge
    have hgap := Nat.mul_pos hb (Nat.two_pow_pos s)
    apply hAll j (j+b*2^s) (by omega) (by omega)
    rw [hLen]
    rcases hp with hp | ⟨hj,hw,hpow⟩
    · exact hp
    · exact prime_in_window hs ⟨hb,hbu⟩ hk hj (.inr ⟨hsmall,hw⟩) hpow
  · have hu7 : 7 ≤ u := by have := Nat.odd_iff.mp hu; omega
    obtain ⟨j,b,hb,hbu,hk,hp⟩ := large s u hs hu hu7 hlarge
    have hgap := Nat.mul_pos hb (Nat.two_pow_pos s)
    apply hAll j (j+b*2^s) (by omega) (by omega)
    rw [hLen]
    rcases hp with hp | ⟨hj,hw,hpow⟩
    · exact hp
    · exact prime_in_window hs ⟨hb,hbu⟩ hk hj (.inl hw) hpow

end OMA.R_oeis_a000225_R2_H2_R1
