import OMAReductions.R_oeis_a254617_R1

namespace OMA.P254617

open OMA.S_oeis_a254617

def Q (z : ℕ) : ℕ := z * (3 * z - 1) / 2

def cand (R : ℕ) : ℕ := (Nat.sqrt (24 * R + 1) + 1) / 6

lemma Q_succ (w : ℕ) : ∃ k, 2 * k = w * (w + 1) ∧ Q (w + 1) = (w + 1) * (w + 1) + k := by
  obtain ⟨k, hk⟩ := Nat.even_mul_succ_self w
  refine ⟨k, by omega, ?_⟩
  unfold Q
  have h3 : 3 * (w + 1) - 1 = 3 * w + 2 := by omega
  rw [h3]
  have : (w + 1) * (3 * w + 2) = 2 * ((w + 1) * (w + 1) + k) := by nlinarith [hk]
  rw [this]
  omega

lemma le_Q (z : ℕ) : z ≤ Q z := by
  cases z with
  | zero => simp
  | succ w =>
    obtain ⟨k, -, hQ⟩ := Q_succ w
    rw [hQ]; nlinarith

lemma cand_Q (z : ℕ) : cand (Q z) = z := by
  cases z with
  | zero => simp [Q, cand]
  | succ w =>
    obtain ⟨k, hk, hQ⟩ := Q_succ w
    rw [hQ]
    unfold cand
    have : 24 * ((w + 1) * (w + 1) + k) + 1 = (6 * w + 5) * (6 * w + 5) := by nlinarith [hk]
    rw [this, Nat.sqrt_eq]
    omega

lemma card_z (m s : ℕ) :
    ((Finset.range (m + 1)).filter (fun z => s + z * (3 * z - 1) / 2 = m)).card =
      if s ≤ m ∧ Q (cand (m - s)) = m - s then 1 else 0 := by
  split_ifs with h
  · rw [Finset.card_eq_one]
    refine ⟨cand (m - s), ?_⟩
    ext z
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨-, hz⟩
      have : Q z = m - s := by unfold Q; omega
      rw [← this, cand_Q]
    · rintro rfl
      have h1 := le_Q (cand (m - s))
      refine ⟨by omega, ?_⟩
      have h2 := h.2
      unfold Q at h2
      omega
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro z _ hz
    apply h
    have : Q z = m - s := by unfold Q; omega
    refine ⟨by omega, ?_⟩
    rw [← this, cand_Q]

def g (m x y : ℕ) : ℕ :=
  if x * (x + 1) / 2 + y * (3 * y + 1) / 2 ≤ m ∧
    Q (cand (m - (x * (x + 1) / 2 + y * (3 * y + 1) / 2))) =
      m - (x * (x + 1) / 2 + y * (3 * y + 1) / 2) then 1 else 0

def inner (m x : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => inner m x k + g m x k

def outer (m B : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => outer m B k + inner m k B

lemma inner_eq (m x B : ℕ) : inner m x B = ∑ y ∈ Finset.range B, g m x y := by
  induction B with
  | zero => rfl
  | succ k ih => rw [inner, Finset.sum_range_succ, ih]

lemma outer_eq (m A B : ℕ) : outer m B A = ∑ x ∈ Finset.range A, ∑ y ∈ Finset.range B, g m x y := by
  induction A with
  | zero => rfl
  | succ k ih => rw [outer, Finset.sum_range_succ, ih, inner_eq]

lemma r_eq_sum (m : ℕ) : r m = ∑ x ∈ Finset.range (m + 1), ∑ y ∈ Finset.range (m + 1), g m x y := by
  unfold r
  rw [Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [← Finset.card_filter]
  simp only
  rw [card_z m (x * (x + 1) / 2 + y * (3 * y + 1) / 2)]
  rfl

lemma g_zero (m x y : ℕ) (h : m < x * (x + 1) / 2 + y * (3 * y + 1) / 2) : g m x y = 0 := by
  unfold g
  rw [if_neg]
  omega

lemma r_eq (m A B : ℕ) (hA : m < A * (A + 1) / 2) (hB : m < B * (3 * B + 1) / 2)
    (hA' : A ≤ m + 1) (hB' : B ≤ m + 1) : r m = outer m B A := by
  rw [r_eq_sum, outer_eq]
  symm
  apply Finset.sum_subset_zero_on_sdiff
  · exact Finset.range_subset_range.mpr hA'
  · intro x hx
    simp only [Finset.mem_sdiff, Finset.mem_range] at hx
    apply Finset.sum_eq_zero
    intro y _
    apply g_zero
    have : A * (A + 1) / 2 ≤ x * (x + 1) / 2 :=
      Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))
    omega
  · intro x _
    apply Finset.sum_subset_zero_on_sdiff
    · exact Finset.range_subset_range.mpr hB'
    · intro y hy
      simp only [Finset.mem_sdiff, Finset.mem_range] at hy
      apply g_zero
      have : B * (3 * B + 1) / 2 ≤ y * (3 * y + 1) / 2 :=
        Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))
      omega
    · intro y _
      rfl


theorem w1 : ∃ m : ℕ, 0 < m ∧ r m = 1 :=
  ⟨49, by norm_num, (r_eq 49 10 6 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

theorem w2 : ∃ m : ℕ, 0 < m ∧ r m = 2 :=
  ⟨1, by norm_num, (r_eq 1 2 1 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

theorem w3 : ∃ m : ℕ, 0 < m ∧ r m = 3 :=
  ⟨3, by norm_num, (r_eq 3 3 2 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

theorem w4 : ∃ m : ℕ, 0 < m ∧ r m = 4 :=
  ⟨20, by norm_num, (r_eq 20 6 4 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

theorem w5 : ∃ m : ℕ, 0 < m ∧ r m = 5 :=
  ⟨8, by norm_num, (r_eq 8 4 3 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

theorem w6 : ∃ m : ℕ, 0 < m ∧ r m = 6 :=
  ⟨15, by norm_num, (r_eq 15 6 4 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

theorem w7 : ∃ m : ℕ, 0 < m ∧ r m = 7 :=
  ⟨30, by norm_num, (r_eq 30 8 5 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

theorem w8 : ∃ m : ℕ, 0 < m ∧ r m = 8 :=
  ⟨22, by norm_num, (r_eq 22 7 4 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

theorem w9 : ∃ m : ℕ, 0 < m ∧ r m = 9 :=
  ⟨58, by norm_num, (r_eq 58 11 7 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

theorem w10 : ∃ m : ℕ, 0 < m ∧ r m = 10 :=
  ⟨48, by norm_num, (r_eq 48 10 6 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

theorem w11 : ∃ m : ℕ, 0 < m ∧ r m = 11 :=
  ⟨93, by norm_num, (r_eq 93 14 8 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

theorem w12 : ∃ m : ℕ, 0 < m ∧ r m = 12 :=
  ⟨78, by norm_num, (r_eq 78 13 8 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

theorem w13 : ∃ m : ℕ, 0 < m ∧ r m = 13 :=
  ⟨92, by norm_num, (r_eq 92 14 8 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

theorem w14 : ∃ m : ℕ, 0 < m ∧ r m = 14 :=
  ⟨148, by norm_num, (r_eq 148 17 10 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

theorem w15 : ∃ m : ℕ, 0 < m ∧ r m = 15 :=
  ⟨113, by norm_num, (r_eq 113 15 9 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

theorem w16 : ∃ m : ℕ, 0 < m ∧ r m = 16 :=
  ⟨127, by norm_num, (r_eq 127 16 10 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

theorem w17 : ∃ m : ℕ, 0 < m ∧ r m = 17 :=
  ⟨155, by norm_num, (r_eq 155 18 11 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

theorem w18 : ∃ m : ℕ, 0 < m ∧ r m = 18 :=
  ⟨198, by norm_num, (r_eq 198 20 12 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

theorem w19 : ∃ m : ℕ, 0 < m ∧ r m = 19 :=
  ⟨197, by norm_num, (r_eq 197 20 12 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

theorem w20 : ∃ m : ℕ, 0 < m ∧ r m = 20 :=
  ⟨323, by norm_num, (r_eq 323 25 15 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

theorem w21 : ∃ m : ℕ, 0 < m ∧ r m = 21 :=
  ⟨268, by norm_num, (r_eq 268 23 14 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

theorem w22 : ∃ m : ℕ, 0 < m ∧ r m = 22 :=
  ⟨272, by norm_num, (r_eq 272 23 14 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

theorem w23 : ∃ m : ℕ, 0 < m ∧ r m = 23 :=
  ⟨288, by norm_num, (r_eq 288 24 14 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

theorem w24 : ∃ m : ℕ, 0 < m ∧ r m = 24 :=
  ⟨345, by norm_num, (r_eq 345 26 16 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

theorem w25 : ∃ m : ℕ, 0 < m ∧ r m = 25 :=
  ⟨358, by norm_num, (r_eq 358 27 16 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

theorem w26 : ∃ m : ℕ, 0 < m ∧ r m = 26 :=
  ⟨338, by norm_num, (r_eq 338 26 15 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

theorem w27 : ∃ m : ℕ, 0 < m ∧ r m = 27 :=
  ⟨555, by norm_num, (r_eq 555 33 20 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

theorem w28 : ∃ m : ℕ, 0 < m ∧ r m = 28 :=
  ⟨568, by norm_num, (r_eq 568 34 20 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

theorem w29 : ∃ m : ℕ, 0 < m ∧ r m = 29 :=
  ⟨443, by norm_num, (r_eq 443 30 18 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

theorem w30 : ∃ m : ℕ, 0 < m ∧ r m = 30 :=
  ⟨498, by norm_num, (r_eq 498 32 19 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

theorem w31 : ∃ m : ℕ, 0 < m ∧ r m = 31 :=
  ⟨612, by norm_num, (r_eq 612 35 21 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

theorem w32 : ∃ m : ℕ, 0 < m ∧ r m = 32 :=
  ⟨547, by norm_num, (r_eq 547 33 19 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

theorem w33 : ∃ m : ℕ, 0 < m ∧ r m = 33 :=
  ⟨653, by norm_num, (r_eq 653 36 21 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

theorem w34 : ∃ m : ℕ, 0 < m ∧ r m = 34 :=
  ⟨730, by norm_num, (r_eq 730 38 22 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

theorem w35 : ∃ m : ℕ, 0 < m ∧ r m = 35 :=
  ⟨708, by norm_num, (r_eq 708 38 22 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

theorem w36 : ∃ m : ℕ, 0 < m ∧ r m = 36 :=
  ⟨687, by norm_num, (r_eq 687 37 22 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

theorem w37 : ∃ m : ℕ, 0 < m ∧ r m = 37 :=
  ⟨722, by norm_num, (r_eq 722 38 22 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

theorem w38 : ∃ m : ℕ, 0 < m ∧ r m = 38 :=
  ⟨778, by norm_num, (r_eq 778 39 23 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

theorem w39 : ∃ m : ℕ, 0 < m ∧ r m = 39 :=
  ⟨1002, by norm_num, (r_eq 1002 45 26 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

theorem w40 : ∃ m : ℕ, 0 < m ∧ r m = 40 :=
  ⟨897, by norm_num, (r_eq 897 42 25 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

theorem w41 : ∃ m : ℕ, 0 < m ∧ r m = 41 :=
  ⟨1107, by norm_num, (r_eq 1107 47 28 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

theorem w42 : ∃ m : ℕ, 0 < m ∧ r m = 42 :=
  ⟨1030, by norm_num, (r_eq 1030 45 27 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

theorem w43 : ∃ m : ℕ, 0 < m ∧ r m = 43 :=
  ⟨1112, by norm_num, (r_eq 1112 47 28 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

theorem w44 : ∃ m : ℕ, 0 < m ∧ r m = 44 :=
  ⟨1205, by norm_num, (r_eq 1205 49 29 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

theorem w45 : ∃ m : ℕ, 0 < m ∧ r m = 45 :=
  ⟨1535, by norm_num, (r_eq 1535 55 32 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

theorem w46 : ∃ m : ℕ, 0 < m ∧ r m = 46 :=
  ⟨1343, by norm_num, (r_eq 1343 52 30 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

theorem w47 : ∃ m : ℕ, 0 < m ∧ r m = 47 :=
  ⟨1458, by norm_num, (r_eq 1458 54 32 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

theorem w48 : ∃ m : ℕ, 0 < m ∧ r m = 48 :=
  ⟨1093, by norm_num, (r_eq 1093 47 27 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

theorem w49 : ∃ m : ℕ, 0 < m ∧ r m = 49 :=
  ⟨1203, by norm_num, (r_eq 1203 49 29 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

theorem w50 : ∃ m : ℕ, 0 < m ∧ r m = 50 :=
  ⟨1588, by norm_num, (r_eq 1588 56 33 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

theorem w51 : ∃ m : ℕ, 0 < m ∧ r m = 51 :=
  ⟨1548, by norm_num, (r_eq 1548 56 32 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

theorem w52 : ∃ m : ℕ, 0 < m ∧ r m = 52 :=
  ⟨1822, by norm_num, (r_eq 1822 60 35 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

theorem w53 : ∃ m : ℕ, 0 < m ∧ r m = 53 :=
  ⟨1623, by norm_num, (r_eq 1623 57 33 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

theorem w54 : ∃ m : ℕ, 0 < m ∧ r m = 54 :=
  ⟨2162, by norm_num, (r_eq 2162 66 38 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

theorem w55 : ∃ m : ℕ, 0 < m ∧ r m = 55 :=
  ⟨2208, by norm_num, (r_eq 2208 66 39 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

theorem w56 : ∃ m : ℕ, 0 < m ∧ r m = 56 :=
  ⟨1577, by norm_num, (r_eq 1577 56 33 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

theorem w57 : ∃ m : ℕ, 0 < m ∧ r m = 57 :=
  ⟨1497, by norm_num, (r_eq 1497 55 32 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

theorem w58 : ∃ m : ℕ, 0 < m ∧ r m = 58 :=
  ⟨1948, by norm_num, (r_eq 1948 62 36 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

theorem w59 : ∃ m : ℕ, 0 < m ∧ r m = 59 :=
  ⟨2228, by norm_num, (r_eq 2228 67 39 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

theorem w60 : ∃ m : ℕ, 0 < m ∧ r m = 60 :=
  ⟨2473, by norm_num, (r_eq 2473 70 41 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

theorem w61 : ∃ m : ℕ, 0 < m ∧ r m = 61 :=
  ⟨2207, by norm_num, (r_eq 2207 66 39 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

theorem w62 : ∃ m : ℕ, 0 < m ∧ r m = 62 :=
  ⟨2193, by norm_num, (r_eq 2193 66 39 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

theorem w63 : ∃ m : ℕ, 0 < m ∧ r m = 63 :=
  ⟨2302, by norm_num, (r_eq 2302 68 40 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

theorem w64 : ∃ m : ℕ, 0 < m ∧ r m = 64 :=
  ⟨2017, by norm_num, (r_eq 2017 64 37 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

theorem w65 : ∃ m : ℕ, 0 < m ∧ r m = 65 :=
  ⟨2283, by norm_num, (r_eq 2283 68 39 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

theorem w66 : ∃ m : ℕ, 0 < m ∧ r m = 66 :=
  ⟨2087, by norm_num, (r_eq 2087 65 38 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

theorem w67 : ∃ m : ℕ, 0 < m ∧ r m = 67 :=
  ⟨2542, by norm_num, (r_eq 2542 71 42 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

theorem w68 : ∃ m : ℕ, 0 < m ∧ r m = 68 :=
  ⟨2708, by norm_num, (r_eq 2708 74 43 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

theorem w69 : ∃ m : ℕ, 0 < m ∧ r m = 69 :=
  ⟨2438, by norm_num, (r_eq 2438 70 41 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

theorem w70 : ∃ m : ℕ, 0 < m ∧ r m = 70 :=
  ⟨2512, by norm_num, (r_eq 2512 71 41 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

theorem w71 : ∃ m : ℕ, 0 < m ∧ r m = 71 :=
  ⟨3282, by norm_num, (r_eq 3282 81 47 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

theorem w72 : ∃ m : ℕ, 0 < m ∧ r m = 72 :=
  ⟨3733, by norm_num, (r_eq 3733 86 50 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

theorem w73 : ∃ m : ℕ, 0 < m ∧ r m = 73 :=
  ⟨3348, by norm_num, (r_eq 3348 82 48 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

theorem w74 : ∃ m : ℕ, 0 < m ∧ r m = 74 :=
  ⟨2967, by norm_num, (r_eq 2967 77 45 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

theorem w75 : ∃ m : ℕ, 0 < m ∧ r m = 75 :=
  ⟨3417, by norm_num, (r_eq 3417 83 48 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

theorem w76 : ∃ m : ℕ, 0 < m ∧ r m = 76 :=
  ⟨2988, by norm_num, (r_eq 2988 77 45 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

theorem w77 : ∃ m : ℕ, 0 < m ∧ r m = 77 :=
  ⟨3018, by norm_num, (r_eq 3018 78 45 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

theorem w78 : ∃ m : ℕ, 0 < m ∧ r m = 78 :=
  ⟨3257, by norm_num, (r_eq 3257 81 47 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

theorem w79 : ∃ m : ℕ, 0 < m ∧ r m = 79 :=
  ⟨4005, by norm_num, (r_eq 4005 90 52 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

theorem w80 : ∃ m : ℕ, 0 < m ∧ r m = 80 :=
  ⟨3513, by norm_num, (r_eq 3513 84 49 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

theorem w81 : ∃ m : ℕ, 0 < m ∧ r m = 81 :=
  ⟨3732, by norm_num, (r_eq 3732 86 50 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

theorem w82 : ∃ m : ℕ, 0 < m ∧ r m = 82 :=
  ⟨3373, by norm_num, (r_eq 3373 82 48 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

theorem w83 : ∃ m : ℕ, 0 < m ∧ r m = 83 :=
  ⟨3473, by norm_num, (r_eq 3473 83 48 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

theorem w84 : ∃ m : ℕ, 0 < m ∧ r m = 84 :=
  ⟨4357, by norm_num, (r_eq 4357 93 54 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

theorem w85 : ∃ m : ℕ, 0 < m ∧ r m = 85 :=
  ⟨3667, by norm_num, (r_eq 3667 86 50 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

theorem w86 : ∃ m : ℕ, 0 < m ∧ r m = 86 :=
  ⟨4223, by norm_num, (r_eq 4223 92 53 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

theorem w87 : ∃ m : ℕ, 0 < m ∧ r m = 87 :=
  ⟨4192, by norm_num, (r_eq 4192 92 53 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

theorem w88 : ∃ m : ℕ, 0 < m ∧ r m = 88 :=
  ⟨5228, by norm_num, (r_eq 5228 102 59 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

theorem w89 : ∃ m : ℕ, 0 < m ∧ r m = 89 :=
  ⟨4122, by norm_num, (r_eq 4122 91 53 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

theorem w90 : ∃ m : ℕ, 0 < m ∧ r m = 90 :=
  ⟨4397, by norm_num, (r_eq 4397 94 54 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

theorem w91 : ∃ m : ℕ, 0 < m ∧ r m = 91 :=
  ⟨4318, by norm_num, (r_eq 4318 93 54 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

theorem w92 : ∃ m : ℕ, 0 < m ∧ r m = 92 :=
  ⟨4682, by norm_num, (r_eq 4682 97 56 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

theorem w93 : ∃ m : ℕ, 0 < m ∧ r m = 93 :=
  ⟨4747, by norm_num, (r_eq 4747 97 57 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

theorem w94 : ∃ m : ℕ, 0 < m ∧ r m = 94 :=
  ⟨5438, by norm_num, (r_eq 5438 104 61 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

theorem w95 : ∃ m : ℕ, 0 < m ∧ r m = 95 :=
  ⟨5088, by norm_num, (r_eq 5088 101 59 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

theorem w96 : ∃ m : ℕ, 0 < m ∧ r m = 96 :=
  ⟨5097, by norm_num, (r_eq 5097 101 59 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

theorem w97 : ∃ m : ℕ, 0 < m ∧ r m = 97 :=
  ⟨4943, by norm_num, (r_eq 4943 99 58 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

theorem w98 : ∃ m : ℕ, 0 < m ∧ r m = 98 :=
  ⟨5662, by norm_num, (r_eq 5662 106 62 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

theorem w99 : ∃ m : ℕ, 0 < m ∧ r m = 99 :=
  ⟨5237, by norm_num, (r_eq 5237 102 59 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

theorem w100 : ∃ m : ℕ, 0 < m ∧ r m = 100 :=
  ⟨5077, by norm_num, (r_eq 5077 101 59 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

end OMA.P254617


theorem OMA.solution : OMA.R_oeis_a254617_R1.H1 := by
  intro n hn hpos
  interval_cases n
  · exact OMA.P254617.w1
  · exact OMA.P254617.w2
  · exact OMA.P254617.w3
  · exact OMA.P254617.w4
  · exact OMA.P254617.w5
  · exact OMA.P254617.w6
  · exact OMA.P254617.w7
  · exact OMA.P254617.w8
  · exact OMA.P254617.w9
  · exact OMA.P254617.w10
  · exact OMA.P254617.w11
  · exact OMA.P254617.w12
  · exact OMA.P254617.w13
  · exact OMA.P254617.w14
  · exact OMA.P254617.w15
  · exact OMA.P254617.w16
  · exact OMA.P254617.w17
  · exact OMA.P254617.w18
  · exact OMA.P254617.w19
  · exact OMA.P254617.w20
  · exact OMA.P254617.w21
  · exact OMA.P254617.w22
  · exact OMA.P254617.w23
  · exact OMA.P254617.w24
  · exact OMA.P254617.w25
  · exact OMA.P254617.w26
  · exact OMA.P254617.w27
  · exact OMA.P254617.w28
  · exact OMA.P254617.w29
  · exact OMA.P254617.w30
  · exact OMA.P254617.w31
  · exact OMA.P254617.w32
  · exact OMA.P254617.w33
  · exact OMA.P254617.w34
  · exact OMA.P254617.w35
  · exact OMA.P254617.w36
  · exact OMA.P254617.w37
  · exact OMA.P254617.w38
  · exact OMA.P254617.w39
  · exact OMA.P254617.w40
  · exact OMA.P254617.w41
  · exact OMA.P254617.w42
  · exact OMA.P254617.w43
  · exact OMA.P254617.w44
  · exact OMA.P254617.w45
  · exact OMA.P254617.w46
  · exact OMA.P254617.w47
  · exact OMA.P254617.w48
  · exact OMA.P254617.w49
  · exact OMA.P254617.w50
  · exact OMA.P254617.w51
  · exact OMA.P254617.w52
  · exact OMA.P254617.w53
  · exact OMA.P254617.w54
  · exact OMA.P254617.w55
  · exact OMA.P254617.w56
  · exact OMA.P254617.w57
  · exact OMA.P254617.w58
  · exact OMA.P254617.w59
  · exact OMA.P254617.w60
  · exact OMA.P254617.w61
  · exact OMA.P254617.w62
  · exact OMA.P254617.w63
  · exact OMA.P254617.w64
  · exact OMA.P254617.w65
  · exact OMA.P254617.w66
  · exact OMA.P254617.w67
  · exact OMA.P254617.w68
  · exact OMA.P254617.w69
  · exact OMA.P254617.w70
  · exact OMA.P254617.w71
  · exact OMA.P254617.w72
  · exact OMA.P254617.w73
  · exact OMA.P254617.w74
  · exact OMA.P254617.w75
  · exact OMA.P254617.w76
  · exact OMA.P254617.w77
  · exact OMA.P254617.w78
  · exact OMA.P254617.w79
  · exact OMA.P254617.w80
  · exact OMA.P254617.w81
  · exact OMA.P254617.w82
  · exact OMA.P254617.w83
  · exact OMA.P254617.w84
  · exact OMA.P254617.w85
  · exact OMA.P254617.w86
  · exact OMA.P254617.w87
  · exact OMA.P254617.w88
  · exact OMA.P254617.w89
  · exact OMA.P254617.w90
  · exact OMA.P254617.w91
  · exact OMA.P254617.w92
  · exact OMA.P254617.w93
  · exact OMA.P254617.w94
  · exact OMA.P254617.w95
  · exact OMA.P254617.w96
  · exact OMA.P254617.w97
  · exact OMA.P254617.w98
  · exact OMA.P254617.w99
  · exact OMA.P254617.w100
