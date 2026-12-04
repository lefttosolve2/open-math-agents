import OMAReductions.R_oeis_a007944_R1

namespace OMA.R_oeis_a007944_R1.FiniteGoldbach

def trialDivisors : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61,
    67, 71, 73, 79, 83, 89, 97]

def primeCheck (n : ℕ) : Bool :=
  decide (2 ≤ n) && trialDivisors.all (fun d => decide (n ≤ d) || (n % d != 0))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem trial_divisors_check :
    ((List.range 101).all (fun d => decide (Nat.Prime d → d ∈ trialDivisors))) = true := by
  decide +kernel

theorem prime_of_primeCheck {n : ℕ} (hn : n ≤ 10000) (hc : primeCheck n = true) :
    Nat.Prime n := by
  obtain ⟨hge, hall⟩ := Bool.and_eq_true_iff.mp hc
  have htwo : 2 ≤ n := of_decide_eq_true hge
  by_contra hnp
  have hlt : n.minFac < n := (Nat.not_prime_iff_minFac_lt htwo).mp hnp
  have hsq := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
  have hbound : n.minFac < 101 := by
    by_contra! hlarge
    have hlargeSq := Nat.pow_le_pow_left hlarge 2
    omega
  have hp : Nat.Prime n.minFac := Nat.minFac_prime (by omega : n ≠ 1)
  have hmem : n.minFac ∈ trialDivisors :=
    (of_decide_eq_true (List.all_eq_true.mp trial_divisors_check _
      (List.mem_range.mpr hbound))) hp
  have htest := List.all_eq_true.mp hall _ hmem
  have hmod := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n)
  simp [hmod, Nat.not_le.mpr hlt] at htest

def candidates : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67,
    71, 73, 79, 83, 97, 103, 127, 139, 157, 173]

theorem candidates_check : (candidates.all (fun q => decide (q ≤ 10000) && primeCheck q)) = true := by
  decide +kernel

def goldbachCheck (m : ℕ) : Bool := candidates.any (fun q => primeCheck (m - q))

-- The 51 blocks of length 98 cover the 4998 even numbers from 6 through 10000.
def blockCheck (b : ℕ) : Bool :=
  (List.range 98).all (fun i => goldbachCheck (2 * (98 * b + i + 3)))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem range_check : ((List.range 51).all blockCheck) = true := by
  decide +kernel

end OMA.R_oeis_a007944_R1.FiniteGoldbach

open OMA.R_oeis_a007944_R1.FiniteGoldbach

theorem OMA.solution : OMA.R_oeis_a007944_R1.H1 := by
  intro m hm6 hme hmmax
  obtain ⟨k, hk⟩ := hme
  have hb : (k - 3) / 98 < 51 := by omega
  have hi : (k - 3) % 98 < 98 := Nat.mod_lt _ (by decide)
  have hblock := List.all_eq_true.mp range_check _ (List.mem_range.mpr hb)
  have hcheck := List.all_eq_true.mp hblock _ (List.mem_range.mpr hi)
  have heq : 2 * (98 * ((k - 3) / 98) + (k - 3) % 98 + 3) = m := by omega
  rw [heq] at hcheck
  obtain ⟨q, hq, hr⟩ := List.any_eq_true.mp hcheck
  obtain ⟨hqle, hqcheck⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp candidates_check q hq)
  have hqp := prime_of_primeCheck (of_decide_eq_true hqle) hqcheck
  have hrp := prime_of_primeCheck (n := m - q) (by omega) hr
  have := hrp.two_le
  exact ⟨q, m - q, hqp, hrp, by omega⟩
