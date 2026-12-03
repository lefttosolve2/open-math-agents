import OMAReductions.R_oeis_a069482_R1
import Mathlib.Tactic
-- Step oeis-a069482.R1.H1: hypothesis H1 of reduction oeis-a069482.R1
-- Credit: @ehsanmok
-- Witnesses n <= 204 with explicit prime factorizations; primes certified by trial division,
-- nth prime via Nat.nth_count and a computable prime-counting bridge, all checked by decide +kernel.

namespace OMA.Aoeis_a069482Tab
open OMA.S_oeis_a069482

/-- Primes up to 37 (enough for trial division below 41 ^ 2 = 1681). -/
def PL : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]

/-- Trial-division primality test, valid below 1681. -/
def isPrimeB (k : ℕ) : Bool :=
  Nat.blt k 1681 && Nat.ble 2 k && PL.all (fun p => k == p || k % p != 0)

theorem PL_complete (q : ℕ) (hq : q < 41) (hp : q.Prime) : q ∈ PL := by
  interval_cases q <;> first | (simp [PL]; done) | (exfalso; norm_num at hp)

theorem PL_prime (p : ℕ) (h : p ∈ PL) : p.Prime := by
  simp only [PL, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

theorem isPrimeB_sound (k : ℕ) (h : isPrimeB k = true) : k.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, List.all_eq_true,
    Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨hk, h2⟩, h⟩ := h
  by_contra hp
  have hmp := Nat.minFac_prime (show k ≠ 1 by omega)
  have hsq := Nat.minFac_sq_le_self (show 0 < k by omega) hp
  have hlt : k.minFac < 41 := by nlinarith
  rcases h _ (PL_complete _ hlt hmp) with he | hne
  · exact hp (he ▸ hmp)
  · exact hne (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd k))

theorem isPrimeB_iff (k : ℕ) (hk : k < 1681) : isPrimeB k = true ↔ k.Prime := by
  refine ⟨isPrimeB_sound k, fun hp => ?_⟩
  simp only [isPrimeB, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, List.all_eq_true,
    Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq]
  refine ⟨⟨hk, hp.two_le⟩, fun p hpL => ?_⟩
  by_cases hd : k % p = 0
  · left
    exact ((Nat.prime_dvd_prime_iff_eq (PL_prime p hpL) hp).mp (Nat.dvd_of_mod_eq_zero hd)).symm
  · right; exact hd

theorem count_eq (n : ℕ) (hn : n ≤ 1681) :
    Nat.count Nat.Prime n = (List.range n).countP isPrimeB := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.count_succ, ih (by omega), List.range_succ, List.countP_append]
    have := isPrimeB_iff n (by omega)
    by_cases h : n.Prime
    · have h' : isPrimeB n = true := this.mpr h
      simp [h, h']
    · have h' : isPrimeB n = false := by
        cases hb : isPrimeB n
        · rfl
        · exact absurd (this.mp hb) h
      simp [h, h']

theorem prime_eq (j p : ℕ) (hp : isPrimeB p = true)
    (hc : (List.range p).countP isPrimeB = j) : prime (j + 1) = p := by
  have hlt : p < 1681 := by
    simp only [isPrimeB, Bool.and_eq_true, Nat.blt_eq] at hp; exact hp.1.1
  unfold prime
  rw [Nat.add_sub_cancel, ← hc, ← count_eq p (by omega)]
  exact Nat.nth_count (isPrimeB_sound p hp)

theorem sopfr_eq (a : ℕ) (F : List ℕ) (hprod : F.prod = a) (hF : F.all isPrimeB = true) :
    sopfr a = F.sum := by
  have hpr : ∀ p ∈ F, p.Prime := fun p hp => isPrimeB_sound p (List.all_eq_true.mp hF p hp)
  unfold sopfr
  exact ((Nat.primeFactorsList_unique hprod hpr).sum_eq).symm

/-- Check one table entry `(m, n, p, q, F)`: `p = prime n`, `q = prime (n + 1)`,
`F` is a prime factorization of `q ^ 2 - p ^ 2` with sum `m`. -/
def good : ℕ × ℕ × ℕ × ℕ × List ℕ → Bool
  | (m, n, p, q, F) =>
    Nat.ble 1 n && isPrimeB p && isPrimeB q &&
    (List.range p).countP isPrimeB == n - 1 && (List.range q).countP isPrimeB == n &&
    F.prod == q ^ 2 - p ^ 2 && F.all isPrimeB && F.sum == m

def T : List (ℕ × ℕ × ℕ × ℕ × List ℕ) := [
  (5, 1, 2, 3, [5]),
  (8, 2, 3, 5, [2, 2, 2, 2]),
  (9, 3, 5, 7, [2, 2, 2, 3]),
  (11, 5, 11, 13, [2, 2, 2, 2, 3]),
  (12, 4, 7, 11, [2, 2, 2, 3, 3]),
  (14, 6, 13, 17, [2, 2, 2, 3, 5]),
  (16, 8, 19, 23, [2, 2, 2, 3, 7]),
  (17, 14, 43, 47, [2, 2, 2, 3, 3, 5]),
  (18, 22, 79, 83, [2, 2, 2, 3, 3, 3, 3]),
  (19, 15, 47, 53, [2, 2, 2, 3, 5, 5]),
  (20, 16, 53, 59, [2, 2, 2, 2, 2, 3, 7]),
  (21, 27, 103, 107, [2, 2, 2, 3, 5, 7]),
  (22, 9, 23, 29, [2, 2, 2, 3, 13]),
  (23, 25, 97, 101, [2, 2, 2, 3, 3, 11]),
  (24, 65, 313, 317, [2, 2, 2, 3, 3, 5, 7]),
  (25, 30, 113, 127, [2, 2, 2, 2, 2, 3, 5, 7]),
  (26, 11, 31, 37, [2, 2, 2, 3, 17]),
  (27, 36, 151, 157, [2, 2, 2, 3, 7, 11]),
  (28, 62, 293, 307, [2, 2, 2, 2, 3, 5, 5, 7]),
  (29, 55, 257, 263, [2, 2, 2, 2, 3, 5, 13]),
  (30, 21, 73, 79, [2, 2, 2, 2, 3, 19]),
  (31, 39, 167, 173, [2, 2, 2, 3, 5, 17]),
  (32, 19, 67, 71, [2, 2, 2, 3, 23]),
  (33, 72, 359, 367, [2, 2, 2, 2, 3, 11, 11]),
  (34, 100, 541, 547, [2, 2, 2, 2, 2, 2, 2, 3, 17]),
  (35, 56, 263, 269, [2, 2, 2, 3, 7, 19]),
  (36, 68, 337, 347, [2, 2, 2, 3, 3, 5, 19]),
  (37, 141, 811, 821, [2, 2, 2, 2, 2, 2, 3, 5, 17]),
  (38, 127, 709, 719, [2, 2, 2, 3, 5, 7, 17]),
  (39, 172, 1021, 1031, [2, 2, 2, 3, 3, 3, 5, 19]),
  (40, 69, 347, 349, [2, 2, 2, 2, 3, 29]),
  (41, 92, 479, 487, [2, 2, 2, 2, 3, 7, 23]),
  (42, 24, 89, 97, [2, 2, 2, 2, 3, 31]),
  (43, 59, 277, 281, [2, 2, 2, 3, 3, 31]),
  (44, 204, 1249, 1259, [2, 2, 2, 3, 5, 11, 19]),
  (45, 42, 181, 191, [2, 2, 2, 3, 5, 31])]


theorem check : T.all good = true := by decide +kernel

theorem cover : ∀ m, m < 46 → 2 ≤ m → m ∉ excluded → ∃ e ∈ T, e.1 = m := by decide +kernel

theorem good_sound (e : ℕ × ℕ × ℕ × ℕ × List ℕ) (h : good e = true) :
    ∃ n, 1 ≤ n ∧ sopfr (a n) = e.1 := by
  obtain ⟨m, n, p, q, F⟩ := e
  simp only [good, Bool.and_eq_true, Nat.ble_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, hp⟩, hq⟩, hcp⟩, hcq⟩, hprod⟩, hF⟩, hsum⟩ := h
  refine ⟨n, h1, ?_⟩
  have ep : prime n = p := by
    have := prime_eq (n - 1) p hp hcp
    rwa [Nat.sub_add_cancel h1] at this
  have eq : prime (n + 1) = q := prime_eq n q hq hcq
  have ea : a n = q ^ 2 - p ^ 2 := by unfold a; rw [ep, eq]
  rw [ea, sopfr_eq _ F hprod hF, hsum]

end OMA.Aoeis_a069482Tab

theorem OMA.solution : OMA.R_oeis_a069482_R1.H1 := by
  intro m h2 h45 hex
  obtain ⟨e, he, rfl⟩ := OMA.Aoeis_a069482Tab.cover m (by omega) h2 hex
  exact OMA.Aoeis_a069482Tab.good_sound e
    (List.all_eq_true.mp OMA.Aoeis_a069482Tab.check e he)
