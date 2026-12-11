import OMAReductions.R_mo_44865_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
import Mathlib

/-!
# mo-44865.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H3: the exceptional `n ∈ {25200, 35280, 39600, 100800}`

Suppose `a ^ M ≤ n ^ D` (`D = d n`, `M = d a ≥ D + 4`, `4 ∣ M`). As before, `n ≤ 2a` (since
`d (2a) > d a`) gives `a ^ (M - D) ≤ 2 ^ D`, so `m (M - D) ≤ D` whenever `2 ^ (m+1) ≤ n`. This pins `M`
(96, or 132 for `n = 100800`). Then `a ^ M ≤ n ^ D` caps `a`, and `a` lies in a window of at most 9308
integers above `n / 2`. There `d a ≤ 2 · #{k ≤ s : k ∣ a}` with `(s+1)² > a` (`d_le_cntS`: every
divisor `k > s` pairs with `a / k ≤ s`). Kernel tables over the windows show this is below `D + 4`.
-/

namespace OMA.S_mo_44865_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_proof

open OMA.S_mo_44865

theorem d_cop {a b : ℕ} (h : Nat.Coprime a b) : d (a * b) = d a * d b := by
  unfold d; exact Nat.Coprime.card_divisors_mul h

theorem d_ppow {p : ℕ} (hp : p.Prime) (k : ℕ) : d (p ^ k) = k + 1 := by
  unfold d; rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]

theorem d_prime {p : ℕ} (hp : p.Prime) : d p = 2 := by
  have := d_ppow hp 1; simpa using this

theorem d25200 : d 25200 = 90 := by
  rw [show (25200 : ℕ) = 2 ^ 4 * (3 ^ 2 * (5 ^ 2 * 7)) by norm_num, d_cop (by norm_num), d_cop (by norm_num),
    d_cop (by norm_num), d_ppow Nat.prime_two, d_ppow Nat.prime_three, d_ppow (by norm_num),
    d_prime (by norm_num)]

theorem d100800 : d 100800 = 126 := by
  rw [show (100800 : ℕ) = 2 ^ 6 * (3 ^ 2 * (5 ^ 2 * 7)) by norm_num, d_cop (by norm_num), d_cop (by norm_num),
    d_cop (by norm_num), d_ppow Nat.prime_two, d_ppow Nat.prime_three, d_ppow (by norm_num),
    d_prime (by norm_num)]

theorem d35280 : d 35280 = 90 := by
  rw [show (35280 : ℕ) = 2 ^ 4 * (3 ^ 2 * (5 * 7 ^ 2)) by norm_num, d_cop (by norm_num), d_cop (by norm_num),
    d_cop (by norm_num), d_ppow Nat.prime_two, d_ppow Nat.prime_three, d_prime (by norm_num),
    d_ppow (by norm_num)]

theorem d39600 : d 39600 = 90 := by
  rw [show (39600 : ℕ) = 2 ^ 4 * (3 ^ 2 * (5 ^ 2 * 11)) by norm_num, d_cop (by norm_num), d_cop (by norm_num),
    d_cop (by norm_num), d_ppow Nat.prime_two, d_ppow Nat.prime_three, d_ppow (by norm_num),
    d_prime (by norm_num)]

theorem d_two_mul {a : ℕ} (ha : 0 < a) : d a < d (2 * a) := by
  unfold d
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset (Nat.divisors_subset_of_dvd (by omega) (Dvd.intro_left 2 rfl))]
  refine ⟨2 * a, Nat.mem_divisors_self _ (by omega), fun h => ?_⟩
  have := Nat.divisor_le h
  omega

/-! ### The four exceptional `n`: divisor counts through divisors below `√a` -/

/-- Number of divisors of `a` in `[1, s]`. -/
def cntS (s a : ℕ) : ℕ := ((List.range (s + 1)).filter (fun k => a % k == 0)).length

theorem d_le_cntS {a s : ℕ} (ha : 0 < a) (hs : a < (s + 1) * (s + 1)) : d a ≤ 2 * cntS s a := by
  classical
  set S := (Finset.range (s + 1)).filter (· ∣ a) with hS
  have hcard : S.card = cntS s a := by
    rw [hS, Finset.card_def, Finset.filter_val]
    simp only [Finset.range_val, Multiset.range, Multiset.filter_coe, Multiset.coe_card]
    unfold cntS
    congr 1
    apply List.filter_congr
    intro k _
    cases h : a % k == 0 <;> simp_all [Nat.dvd_iff_mod_eq_zero]
  have hsub : a.divisors ⊆ S ∪ S.image (fun k => a / k) := by
    intro k hk
    have hka : k ∣ a := Nat.dvd_of_mem_divisors hk
    rcases Nat.lt_or_ge s k with hks | hks
    · apply Finset.mem_union_right
      refine Finset.mem_image.mpr ⟨a / k, ?_, Nat.div_div_self hka ha.ne'⟩
      have hk0 : 0 < k := Nat.pos_of_mem_divisors hk
      have hq : a / k ≤ s := by
        by_contra hq
        push Not at hq
        have : (s + 1) * (s + 1) ≤ k * (a / k) := Nat.mul_le_mul hks hq
        rw [Nat.mul_div_cancel' hka] at this
        omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.div_dvd_of_dvd hka⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hka⟩)
  unfold d
  calc a.divisors.card ≤ (S ∪ S.image (fun k => a / k)).card := Finset.card_le_card hsub
    _ ≤ S.card + (S.image (fun k => a / k)).card := Finset.card_union_le _ _
    _ ≤ S.card + S.card := Nat.add_le_add_left Finset.card_image_le _
    _ = 2 * cntS s a := by rw [hcard]; ring

set_option maxHeartbeats 0 in
theorem W1 : ∀ a ∈ List.range' 12600 776, 2 * cntS 115 a < 94 := by decide +kernel

set_option maxHeartbeats 0 in
theorem W2 : ∀ a ∈ List.range' 17640 697, 2 * cntS 135 a < 94 := by decide +kernel

set_option maxHeartbeats 0 in
theorem W3 : ∀ a ∈ List.range' 19800 634, 2 * cntS 142 a < 94 := by decide +kernel

set_option maxHeartbeats 0 in
theorem W4a : ∀ a ∈ List.range' 50400 2327, 2 * cntS 244 a < 130 := by decide +kernel

set_option maxHeartbeats 0 in
theorem W4b : ∀ a ∈ List.range' 52727 2327, 2 * cntS 244 a < 130 := by decide +kernel

set_option maxHeartbeats 0 in
theorem W4c : ∀ a ∈ List.range' 55054 2327, 2 * cntS 244 a < 130 := by decide +kernel

set_option maxHeartbeats 0 in
theorem W4d : ∀ a ∈ List.range' 57381 2327, 2 * cntS 244 a < 130 := by decide +kernel

theorem upper {a n D M hi : ℕ} (hge : a ^ M ≤ n ^ D) (hhi : n ^ D < (hi + 1) ^ M) : a ≤ hi := by
  by_contra h
  have := Nat.pow_le_pow_left (show hi + 1 ≤ a by omega) M
  omega

theorem H3proof : ∀ a n : ℕ, 0 < a → a < n →
    (∀ j, 0 < j → j < n → d j ≤ d a) → (∀ j, 0 < j → j < n → d j = d a → j ≤ a) →
    d n + 4 ≤ d a → 4 ∣ d a → (n = 25200 ∨ n = 35280 ∨ n = 39600 ∨ n = 100800) →
    n ^ d n < a ^ d a := by
  intro a n ha han hcount hlast hdef h4 hx
  by_contra! hge
  have hn2a : n ≤ 2 * a := by
    by_contra h
    have := hcount (2 * a) (by omega) (by omega)
    have := d_two_mul ha
    omega
  have hak : a ^ (d a - d n) ≤ 2 ^ d n := by
    have h1 : a ^ d a = a ^ d n * a ^ (d a - d n) := by rw [← pow_add]; congr 1; omega
    have h2 : n ^ d n ≤ 2 ^ d n * a ^ d n := by
      rw [← mul_pow]; exact Nat.pow_le_pow_left hn2a _
    have h3 : a ^ d n * a ^ (d a - d n) ≤ a ^ d n * 2 ^ d n := by
      rw [← h1, mul_comm (a ^ d n)]; exact hge.trans h2
    exact Nat.le_of_mul_le_mul_left h3 (pow_pos ha _)
  have hkey : ∀ m, 2 ^ (m + 1) ≤ n → m * (d a - d n) ≤ d n := by
    intro m hm
    have h2m : 2 ^ m ≤ a := by
      have : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
      omega
    have : 2 ^ (m * (d a - d n)) ≤ 2 ^ d n := by
      rw [pow_mul]; exact (Nat.pow_le_pow_left h2m _).trans hak
    exact (Nat.pow_le_pow_iff_right (by norm_num)).mp this
  rcases hx with rfl | rfl | rfl | rfl
  · have hk := hkey 13 (by norm_num)
    rw [d25200] at hk hdef hge
    have hM : d a = 96 := by omega
    rw [hM] at hge
    have hhi := upper hge (by norm_num : (25200 : ℕ) ^ 90 < (13375 + 1) ^ 96)
    have hw := W1 a (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
    have := d_le_cntS ha (s := 115) (by omega)
    omega
  · have hk := hkey 14 (by norm_num)
    rw [d35280] at hk hdef hge
    have hM : d a = 96 := by omega
    rw [hM] at hge
    have hhi := upper hge (by norm_num : (35280 : ℕ) ^ 90 < (18336 + 1) ^ 96)
    have hw := W2 a (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
    have := d_le_cntS ha (s := 135) (by omega)
    omega
  · have hk := hkey 14 (by norm_num)
    rw [d39600] at hk hdef hge
    have hM : d a = 96 := by omega
    rw [hM] at hge
    have hhi := upper hge (by norm_num : (39600 : ℕ) ^ 90 < (20433 + 1) ^ 96)
    have hw := W3 a (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
    have := d_le_cntS ha (s := 142) (by omega)
    omega
  · have hk := hkey 15 (by norm_num)
    rw [d100800] at hk hdef hge
    have hM : d a = 132 := by omega
    rw [hM] at hge
    have hhi := upper hge (by norm_num : (100800 : ℕ) ^ 126 < (59707 + 1) ^ 132)
    have := d_le_cntS ha (s := 244) (by omega)
    have hw : 2 * cntS 244 a < 130 := by
      rcases Nat.lt_or_ge a 52727 with h1 | h1
      · exact W4a a (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
      rcases Nat.lt_or_ge a 55054 with h2 | h2
      · exact W4b a (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
      rcases Nat.lt_or_ge a 57381 with h3 | h3
      · exact W4c a (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
      · exact W4d a (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
    omega

end OMA.S_mo_44865_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_proof

theorem OMA.solution : OMA.R_mo_44865_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H3 :=
  OMA.S_mo_44865_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_proof.H3proof
