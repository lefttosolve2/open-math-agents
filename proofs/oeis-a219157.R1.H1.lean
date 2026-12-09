import OMAReductions.R_oeis_a219157_R1

namespace OMA.A219157Certificate

def K : ℕ := 256041159035492609053110100510385311995538591998443060216114576417920917800321526504084465112487730

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
theorem small_divisors : ∀ d : Fin 251, d.val.Prime → d.val ∣ K := by
  decide +kernel

theorem prime_of_gcd_eq_one {n : ℕ}
    (lo : 250 < n) (hi : n ≤ 62500) (hg : Nat.gcd n K = 1) : n.Prime := by
  by_contra hp
  have sq := Nat.minFac_sq_le_self (by omega : 0 < n) hp
  have hmle : n.minFac ≤ 250 := by nlinarith
  have hmprime : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hdivK : n.minFac ∣ K := small_divisors ⟨n.minFac, by omega⟩ hmprime
  have hdiv : n.minFac ∣ Nat.gcd n K := Nat.dvd_gcd (Nat.minFac_dvd n) hdivK
  rw [hg] at hdiv
  have hone : n.minFac = 1 := Nat.eq_one_of_dvd_one hdiv
  have htwo := hmprime.two_le
  omega

def primeBool (n : ℕ) : Bool :=
  if n ≤ 250 then decide n.Prime else decide (n ≤ 62500) && (Nat.gcd n K == 1)

theorem primeBool_sound {n : ℕ} (h : primeBool n = true) : n.Prime := by
  unfold primeBool at h
  split at h
  · exact of_decide_eq_true h
  · rename_i hn
    have hh : n ≤ 62500 ∧ Nat.gcd n K = 1 := by simpa using h
    exact prime_of_gcd_eq_one (by omega) hh.1 hh.2

theorem largePair_prime {p : ℕ}
    (lo : 252 < p) (hi : p ≤ 62500)
    (hg : Nat.gcd (p * (p - 2)) K = 1) : p.Prime ∧ (p - 2).Prime := by
  have hc : Nat.Coprime (p * (p - 2)) K := hg
  have hh := Nat.coprime_mul_iff_left.mp hc
  exact ⟨prime_of_gcd_eq_one (by omega) hi hh.1,
    prime_of_gcd_eq_one (by omega) (by omega) hh.2⟩

def smallTwins : List ℕ := [4229, 4217, 4001, 3467, 4271, 5, 2729, 3461, 4337, 191, 3299, 2267, 4049, 1667, 1931, 3329, 11, 1787, 4259, 1427, 2381, 857, 3581, 1031, 419, 347, 2129, 311, 827, 1451, 1319, 107, 569, 4127, 4721, 5231, 4787, 1289, 41, 197, 5009, 1697, 2999, 71, 2969, 641, 3167, 3767, 2081, 5849, 3671, 2687, 6449, 3389, 3917, 4091, 1277, 809, 4517, 521, 1481, 7331, 7949, 17, 2657, 4481, 1049, 1619, 8087, 227, 1151, 1721, 1877, 2141, 6359, 10937, 137, 281, 431, 1949, 2801, 4019, 239, 1997, 2087, 3527, 15137, 17921, 3, 29, 101, 269, 617, 3119, 4547, 4799, 10499]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem smallTwins_checked : smallTwins.all (fun q => primeBool q && primeBool (q + 2)) = true := by
  decide +kernel

theorem smallTwins_prime {q : ℕ} (hq : q ∈ smallTwins) : q.Prime ∧ (q + 2).Prime := by
  have h := (List.all_eq_true.mp smallTwins_checked) q hq
  have hh : primeBool q = true ∧ primeBool (q + 2) = true := by
    simpa only [Bool.and_eq_true] using h
  exact ⟨primeBool_sound hh.1, primeBool_sound hh.2⟩

open OMA.S_oeis_a219157

def works (n q : ℕ) : Bool :=
  let p := if n % 6 = 2 then n + q else n - (1 + (6 - n % 6) % 6) * q
  decide (252 < p ∧ p ≤ 62500 ∧ q < p ∧
    (if n % 6 = 2 then 2 * q < n else p + (1 + (6 - n % 6) % 6) * q = n)) &&
    (Nat.gcd (p * (p - 2)) K == 1)

theorem works_sound {n q : ℕ} (hq : q ∈ smallTwins) (h : works n q = true) :
    ∃ p q, Counted n p q := by
  let p := if n % 6 = 2 then n + q else n - (1 + (6 - n % 6) % 6) * q
  have hh : (252 < p ∧ p ≤ 62500 ∧ q < p ∧
      (if n % 6 = 2 then 2 * q < n else p + (1 + (6 - n % 6) % 6) * q = n)) ∧
      Nat.gcd (p * (p - 2)) K = 1 := by
    simpa only [works, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] using h
  obtain ⟨⟨hlo, hhi, hlt, hrel⟩, hg⟩ := hh
  have hp := largePair_prime hlo hhi hg
  have hq' := smallTwins_prime hq
  refine ⟨p, q, hp.1, hq'.1, hlt, hp.2, hq'.2, ?_⟩
  by_cases hn : n % 6 = 2
  · simp only [hn, if_true] at hrel ⊢
    exact ⟨by simp [p, hn], hrel⟩
  · simpa only [hn, if_false] using hrel

def checkOne (n : ℕ) : Bool := n == 38451 || smallTwins.any (works n)

theorem checkOne_sound {n : ℕ} (h : checkOne n = true) (he : n ≠ 38451) :
    ∃ p q, Counted n p q := by
  have hh : smallTwins.any (works n) = true := by
    simpa only [checkOne, beq_eq_false_iff_ne.mpr he, Bool.false_or] using h
  obtain ⟨q, hq, hworks⟩ := List.any_eq_true.mp hh
  exact works_sound hq hworks

def checkRange (start len : ℕ) : Bool :=
  (List.range len).all (fun i => checkOne (start + i))

theorem checkRange_sound {start len n : ℕ} (h : checkRange start len = true)
    (hlo : start ≤ n) (hhi : n < start + len) (he : n ≠ 38451) :
    ∃ p q, Counted n p q := by
  have hi : n - start ∈ List.range len := List.mem_range.mpr (by omega)
  have hn : start + (n - start) = n := by omega
  apply checkOne_sound (he := he)
  have hh := List.all_eq_true.mp h (n - start) hi
  simpa only [hn] using hh

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem range_30001 : checkRange 30001 200 = true := by
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem range_30201 : checkRange 30201 200 = true := by
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem range_30401 : checkRange 30401 200 = true := by
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem range_30601 : checkRange 30601 200 = true := by
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem range_30801 : checkRange 30801 200 = true := by
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem range_31001 : checkRange 31001 200 = true := by
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem range_31201 : checkRange 31201 200 = true := by
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem range_31401 : checkRange 31401 200 = true := by
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem range_31601 : checkRange 31601 200 = true := by
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem range_31801 : checkRange 31801 200 = true := by
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem range_32001 : checkRange 32001 200 = true := by
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem range_32201 : checkRange 32201 200 = true := by
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem range_32401 : checkRange 32401 200 = true := by
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem range_32601 : checkRange 32601 200 = true := by
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem range_32801 : checkRange 32801 200 = true := by
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem range_33001 : checkRange 33001 200 = true := by
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem range_33201 : checkRange 33201 200 = true := by
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem range_33401 : checkRange 33401 200 = true := by
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem range_33601 : checkRange 33601 200 = true := by
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem range_33801 : checkRange 33801 200 = true := by
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem range_34001 : checkRange 34001 200 = true := by
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem range_34201 : checkRange 34201 200 = true := by
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem range_34401 : checkRange 34401 200 = true := by
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem range_34601 : checkRange 34601 200 = true := by
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem range_34801 : checkRange 34801 200 = true := by
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem range_35001 : checkRange 35001 200 = true := by
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem range_35201 : checkRange 35201 200 = true := by
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem range_35401 : checkRange 35401 200 = true := by
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem range_35601 : checkRange 35601 200 = true := by
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem range_35801 : checkRange 35801 200 = true := by
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem range_36001 : checkRange 36001 200 = true := by
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem range_36201 : checkRange 36201 200 = true := by
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem range_36401 : checkRange 36401 200 = true := by
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem range_36601 : checkRange 36601 200 = true := by
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem range_36801 : checkRange 36801 200 = true := by
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem range_37001 : checkRange 37001 200 = true := by
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem range_37201 : checkRange 37201 200 = true := by
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem range_37401 : checkRange 37401 200 = true := by
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem range_37601 : checkRange 37601 200 = true := by
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem range_37801 : checkRange 37801 200 = true := by
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem range_38001 : checkRange 38001 200 = true := by
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem range_38201 : checkRange 38201 200 = true := by
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem range_38401 : checkRange 38401 200 = true := by
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem range_38601 : checkRange 38601 200 = true := by
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem range_38801 : checkRange 38801 200 = true := by
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem range_39001 : checkRange 39001 200 = true := by
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem range_39201 : checkRange 39201 200 = true := by
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem range_39401 : checkRange 39401 200 = true := by
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem range_39601 : checkRange 39601 200 = true := by
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem range_39801 : checkRange 39801 200 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
theorem allBlocks (k : Fin 50) : checkRange (30001 + 200 * k.val) 200 = true := by
  rcases k with ⟨k, hk⟩
  interval_cases k
  · exact range_30001
  · exact range_30201
  · exact range_30401
  · exact range_30601
  · exact range_30801
  · exact range_31001
  · exact range_31201
  · exact range_31401
  · exact range_31601
  · exact range_31801
  · exact range_32001
  · exact range_32201
  · exact range_32401
  · exact range_32601
  · exact range_32801
  · exact range_33001
  · exact range_33201
  · exact range_33401
  · exact range_33601
  · exact range_33801
  · exact range_34001
  · exact range_34201
  · exact range_34401
  · exact range_34601
  · exact range_34801
  · exact range_35001
  · exact range_35201
  · exact range_35401
  · exact range_35601
  · exact range_35801
  · exact range_36001
  · exact range_36201
  · exact range_36401
  · exact range_36601
  · exact range_36801
  · exact range_37001
  · exact range_37201
  · exact range_37401
  · exact range_37601
  · exact range_37801
  · exact range_38001
  · exact range_38201
  · exact range_38401
  · exact range_38601
  · exact range_38801
  · exact range_39001
  · exact range_39201
  · exact range_39401
  · exact range_39601
  · exact range_39801

theorem covered {n : ℕ} (hlo : 30000 < n) (hhi : n ≤ 40000) (he : n ≠ 38451) :
    ∃ p q, Counted n p q := by
  have hk : (n - 30001) / 200 < 50 := by omega
  have h : checkRange (30001 + 200 * ((n - 30001) / 200)) 200 = true :=
    allBlocks ⟨(n - 30001) / 200, hk⟩
  exact checkRange_sound h (by omega) (by omega) he

end OMA.A219157Certificate

theorem OMA.solution : OMA.R_oeis_a219157_R1.H1 := by
  intro n hlo hhi hex
  have he : n ≠ 38451 := by
    intro hn
    apply hex
    simp [hn]
  exact OMA.A219157Certificate.covered hlo hhi he
