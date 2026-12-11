import OMAReductions.R_oeis_a057778_R1

-- Reduction oeis-a057778.R1.H1.R1 of step oeis-a057778.R1.H1
-- Credit: @para1lel

/-!
The first 256 exponents have explicit Proth certificates. The two remaining
searches use the possible odd multiplier residues modulo six: 1 and 3 for
even exponents, and 3 and 5 for odd exponents. The omitted residue makes the
candidate divisible by three.
-/

namespace OMA.R_oeis_a057778_R1_H1_R1

open OMA.S_oeis_a057778

/-- Reduce after each squaring, starting with the residue of `x`. -/
private def squareChain (p : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x % p
  | j + 1, x =>
    let residue := squareChain p j x
    (residue * residue) % p

private theorem squareChain_eq (p j x : ℕ) : squareChain p j x = x ^ (2 ^ j) % p := by
  induction j with
  | zero => simp [squareChain]
  | succ j ih =>
    simp only [squareChain, ih, pow_succ 2, pow_mul, pow_two]
    exact (Nat.mul_mod _ _ _).symm

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0b255468236cc12885629528c3dc5ada1aa75e68/proofs/ProthPrime.proth_primality_criterion.lean#L5-L35 (via LTS Wiki)
private theorem proth_of_certificate {n k b : ℕ} (hn : 0 < n) (hk : Odd k)
    (hkn : k < 2 ^ n)
    (hcert : (b ^ k) ^ (2 ^ (n - 1)) % (k * 2 ^ n + 1) = k * 2 ^ n) :
    (k * 2 ^ n + 1).Prime := by
  cases n with
  | zero => omega
  | succ m =>
    let B := 2 ^ (m + 1)
    let N := k * B + 1
    change N.Prime
    change k < B at hkn
    change (b ^ k) ^ (2 ^ m) % N = k * B at hcert
    have hB : 0 < B := by dsimp [B]; positivity
    have hkpos : 0 < k := hk.pos
    have hN1 : 1 < N := by dsimp [N]; exact Nat.succ_lt_succ (Nat.mul_pos hkpos hB)
    have hpow : k * B = 2 * (k * 2 ^ m) := by dsimp [B]; rw [pow_succ]; ring
    have hodd : Odd N := ⟨k * 2 ^ m, by dsimp [N]; omega⟩
    have hd : N ∣ (b ^ k) ^ (2 ^ m) + 1 := by
      rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, hcert, Nat.mod_eq_of_lt hN1]
      exact Nat.mod_self N
    by_contra hnp
    have hq := Nat.minFac_prime (by omega : N ≠ 1)
    have hqd := Nat.minFac_dvd N
    have hsq := Nat.minFac_sq_le_self (by omega) hnp
    obtain ⟨c, hc⟩ := Nat.pow_pow_add_primeFactors_one_lt hq
      (hodd.ne_two_of_dvd_nat hqd) (hqd.trans hd)
    have hbound : B < N.minFac := by
      change N.minFac = c * B + 1 at hc
      cases c with
      | zero =>
        simp only [Nat.zero_mul, Nat.zero_add] at hc
        exact (hq.ne_one hc).elim
      | succ c => rw [Nat.succ_mul] at hc; omega
    have hupper : N ≤ B * B := by
      dsimp only [N]
      have hmul := Nat.mul_le_mul_right B (show k + 1 ≤ B by omega)
      rw [Nat.add_mul, one_mul] at hmul
      omega
    have hlower : B * B < N.minFac ^ 2 := by
      rw [sq]
      exact Nat.mul_self_lt_mul_self_iff.mpr hbound
    exact (not_lt_of_ge (hsq.trans hupper)) hlower

/-- Pairs `(multiplier, base)` in order of increasing exponent, starting at one. -/
private def certificates : List (List (ℕ × ℕ)) := [
  [(1, 2), (1, 2), (5, 3), (1, 3), (3, 5), (3, 5), (5, 3), (1, 3),
    (15, 13), (13, 3), (9, 5), (3, 11), (5, 3), (7, 3), (5, 3), (1, 3)],
  [(9, 19), (3, 5), (11, 3), (7, 3), (11, 3), (25, 3), (45, 7), (45, 11),
    (5, 3), (7, 3), (15, 11), (13, 3), (23, 3), (3, 5), (35, 3), (43, 3)],
  [(9, 7), (75, 11), (59, 3), (3, 11), (15, 7), (15, 7), (5, 3), (27, 5),
    (3, 5), (9, 5), (9, 5), (15, 7), (35, 3), (19, 3), (27, 5), (15, 11)],
  [(23, 3), (7, 3), (17, 3), (7, 3), (51, 5), (49, 3), (5, 3), (27, 5),
    (29, 3), (99, 5), (27, 5), (31, 3), (53, 3), (105, 13), (9, 5), (25, 3)],
  [(9, 19), (3, 5), (9, 5), (31, 3), (23, 3), (39, 5), (39, 5), (127, 3),
    (23, 3), (67, 3), (5, 3), (93, 7), (29, 3), (15, 11), (249, 5), (195, 19)],
  [(9, 7), (13, 3), (51, 11), (37, 3), (5, 3), (87, 7), (75, 7), (61, 3),
    (51, 5), (135, 7), (117, 5), (7, 3), (29, 3), (43, 3), (77, 3), (57, 5)],
  [(131, 3), (43, 3), (219, 5), (165, 13), (221, 3), (67, 3), (29, 3), (43, 3),
    (53, 3), (37, 3), (105, 11), (93, 7), (321, 5), (37, 3), (95, 3), (15, 7)],
  [(179, 3), (115, 3), (197, 3), (177, 5), (101, 3), (33, 5), (51, 11), (7, 3),
    (81, 5), (93, 5), (101, 3), (21, 5), (11, 3), (99, 5), (5, 3), (21, 5)],
  [(21, 5), (205, 3), (221, 3), (247, 3), (53, 3), (9, 5), (225, 11), (363, 7),
    (111, 5), (103, 3), (411, 13), (31, 3), (123, 5), (249, 5), (29, 3), (43, 3)],
  [(69, 7), (175, 3), (17, 3), (81, 5), (191, 3), (177, 7), (65, 3), (81, 5),
    (63, 5), (249, 5), (105, 11), (117, 5), (83, 3), (43, 3), (225, 13), (141, 5)],
  [(221, 3), (9, 5), (75, 11), (93, 13), (131, 3), (37, 3), (95, 3), (15, 11),
    (183, 5), (93, 5), (207, 5), (351, 5), (101, 3), (7, 3), (27, 5), (333, 7)],
  [(299, 3), (303, 5), (147, 5), (7, 3), (83, 3), (105, 13), (227, 3), (25, 3),
    (29, 3), (99, 5), (21, 13), (13, 3), (3, 5), (7, 3), (149, 3), (133, 3)],
  [(111, 5), (163, 3), (261, 7), (421, 3), (203, 3), (165, 7), (131, 3), (45, 7),
    (3, 5), (135, 7), (137, 3), (243, 7), (65, 3), (9, 5), (87, 5), (261, 5)],
  [(3, 5), (535, 3), (9, 5), (73, 3), (273, 5), (67, 3), (27, 5), (31, 3),
    (413, 3), (279, 5), (381, 11), (55, 3), (395, 3), (75, 7), (245, 3), (823, 3)],
  [(329, 3), (93, 5), (281, 3), (63, 17), (15, 7), (73, 3), (29, 3), (25, 3),
    (83, 3), (513, 5), (341, 3), (37, 3), (95, 3), (67, 3), (65, 3), (205, 3)],
  [(299, 3), (433, 3), (17, 3), (55, 3), (29, 3), (465, 11), (75, 13), (207, 5),
    (381, 5), (103, 3), (39, 5), (43, 3), (135, 7), (37, 3), (435, 11), (207, 5)]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem check_row (r : Fin 16) : (List.range 16).all (fun i =>
    let n := 1 + 16 * r.val + i
    let pair := (certificates.getD r.val []).getD i (0, 0)
    let k := pair.1
    let b := pair.2
    let p := k * 2 ^ n + 1
    decide (k % 2 = 1 ∧ k < 2 ^ n ∧ squareChain p (n - 1) (b ^ k) = k * 2 ^ n)) = true := by
  fin_cases r <;> decide +kernel

private theorem from_certificate {n k b : ℕ} (hn : 0 < n) (hk : Odd k)
    (hkn : k < 2 ^ n)
    (hc : (b ^ k) ^ (2 ^ (n - 1)) % (k * 2 ^ n + 1) = k * 2 ^ n) : a n < 2 ^ n :=
  (Nat.sInf_le (show k ∈ {j : ℕ | Odd j ∧ (j * 2 ^ n + 1).Prime} from
    ⟨hk, proth_of_certificate hn hk hkn hc⟩)).trans_lt hkn

private theorem finite_prefix {n : ℕ} (hn : 0 < n) (hmax : n ≤ 256) : a n < 2 ^ n := by
  let r : Fin 16 := ⟨(n - 1) / 16, by omega⟩
  let i := (n - 1) % 16
  have hi : i ∈ List.range 16 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have hindex : 1 + 16 * r.val + i = n := by dsimp [r, i]; omega
  have h := decide_eq_true_eq.mp (List.all_eq_true.mp (check_row r) i hi)
  rw [hindex] at h
  obtain ⟨hodd, hlt, hc⟩ := h
  rw [squareChain_eq] at hc
  let pair := (certificates.getD r.val []).getD i (0, 0)
  have hk : Odd pair.1 := ⟨pair.1 / 2, by change pair.1 % 2 = 1 at hodd; omega⟩
  exact from_certificate hn hk hlt hc

/-- The even exponents beyond the checked prefix, with their admissible multipliers. -/
def H1 : Prop := ∀ m : ℕ, 129 ≤ m → ∃ k b : ℕ,
  (k % 6 = 1 ∨ k % 6 = 3) ∧ k < 2 ^ (2 * m) ∧
    (b ^ k) ^ (2 ^ (2 * m - 1)) % (k * 2 ^ (2 * m) + 1) = k * 2 ^ (2 * m)

/-- The odd exponents beyond the checked prefix, with their admissible multipliers. -/
def H2 : Prop := ∀ m : ℕ, 128 ≤ m → ∃ k b : ℕ,
  (k % 6 = 3 ∨ k % 6 = 5) ∧ k < 2 ^ (2 * m + 1) ∧
    (b ^ k) ^ (2 ^ (2 * m + 1 - 1)) % (k * 2 ^ (2 * m + 1) + 1) = k * 2 ^ (2 * m + 1)

theorem main : H1 → H2 → OMA.R_oeis_a057778_R1.H1 := by
  intro evenTail oddTail n hn
  by_cases hmax : n ≤ 256
  · exact finite_prefix hn hmax
  by_cases hparity : n % 2 = 0
  · have hn' : n = 2 * (n / 2) := by omega
    obtain ⟨k, b, hk, hlt, hc⟩ := evenTail (n / 2) (by omega)
    rw [← hn'] at hlt hc
    exact from_certificate hn ⟨k / 2, by omega⟩ hlt hc
  · have hn' : n = 2 * (n / 2) + 1 := by omega
    obtain ⟨k, b, hk, hlt, hc⟩ := oddTail (n / 2) (by omega)
    rw [← hn'] at hlt hc
    exact from_certificate hn ⟨k / 2, by omega⟩ hlt hc

end OMA.R_oeis_a057778_R1_H1_R1
