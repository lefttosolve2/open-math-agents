import OMAReductions.R_oeis_a254680_R1

namespace OMA.P254680

open OMA.S_oeis_a254680

def T (x : ℕ) : ℕ := x * (x + 1) / 2

def cand (R : ℕ) : ℕ := (Nat.sqrt (8 * R + 1) - 1) / 2

lemma T_two (x : ℕ) : 2 * T x = x * (x + 1) := by
  obtain ⟨k, hk⟩ := Nat.even_mul_succ_self x
  unfold T
  omega

lemma le_T (x : ℕ) : x ≤ T x := by
  rcases x with _ | w
  · simp [T]
  · have h := T_two (w + 1)
    nlinarith

lemma cand_T (x : ℕ) : cand (T x) = x := by
  have h := T_two x
  unfold cand
  have : 8 * T x + 1 = (2 * x + 1) * (2 * x + 1) := by nlinarith [h]
  rw [this, Nat.sqrt_eq]
  omega

lemma card_x (m b c : ℕ) :
    ((Finset.range (m + 1)).filter (fun x => x * (x + 1) / 2 + b + c = m)).card =
      if b + c ≤ m ∧ T (cand (m - (b + c))) = m - (b + c) then 1 else 0 := by
  split_ifs with h
  · rw [Finset.card_eq_one]
    refine ⟨cand (m - (b + c)), ?_⟩
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨-, hx⟩
      have : T x = m - (b + c) := by unfold T; omega
      rw [← this, cand_T]
    · rintro rfl
      have h1 := le_T (cand (m - (b + c)))
      refine ⟨by omega, ?_⟩
      have h2 := h.2
      unfold T at h2
      omega
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _ hx
    apply h
    have : T x = m - (b + c) := by unfold T; omega
    refine ⟨by omega, ?_⟩
    rw [← this, cand_T]

def g (m y z : ℕ) : ℕ :=
  if (2 * y) ^ 2 + z * (3 * z + 1) / 2 ≤ m ∧
    T (cand (m - ((2 * y) ^ 2 + z * (3 * z + 1) / 2))) =
      m - ((2 * y) ^ 2 + z * (3 * z + 1) / 2) then 1 else 0

def inner (m y : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => inner m y k + g m y k

def outer (m C : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => outer m C k + inner m k C

lemma inner_eq (m y C : ℕ) : inner m y C = ∑ z ∈ Finset.range C, g m y z := by
  induction C with
  | zero => rfl
  | succ k ih => rw [inner, Finset.sum_range_succ, ih]

lemma outer_eq (m B C : ℕ) :
    outer m C B = ∑ y ∈ Finset.range B, ∑ z ∈ Finset.range C, g m y z := by
  induction B with
  | zero => rfl
  | succ k ih => rw [outer, Finset.sum_range_succ, ih, inner_eq]

lemma r_eq_sum (m : ℕ) :
    r m = ∑ y ∈ Finset.range (m + 1), ∑ z ∈ Finset.range (m + 1), g m y z := by
  unfold r
  rw [Finset.card_filter, Finset.sum_product, Finset.sum_comm, Finset.sum_product]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  refine Finset.sum_congr rfl (fun z _ => ?_)
  rw [← Finset.card_filter]
  rw [card_x m ((2 * y) ^ 2) (z * (3 * z + 1) / 2)]
  rfl

lemma g_zero (m y z : ℕ) (h : m < (2 * y) ^ 2 + z * (3 * z + 1) / 2) : g m y z = 0 := by
  unfold g
  rw [if_neg]
  omega

lemma r_eq (m B C : ℕ) (hB : m < (2 * B) ^ 2) (hC : m < C * (3 * C + 1) / 2)
    (hB' : B ≤ m + 1) (hC' : C ≤ m + 1) : r m = outer m C B := by
  rw [r_eq_sum, outer_eq]
  symm
  apply Finset.sum_subset_zero_on_sdiff
  · exact Finset.range_subset_range.mpr hB'
  · intro y hy
    simp only [Finset.mem_sdiff, Finset.mem_range] at hy
    apply Finset.sum_eq_zero
    intro z _
    apply g_zero
    have : (2 * B) ^ 2 ≤ (2 * y) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  · intro y _
    apply Finset.sum_subset_zero_on_sdiff
    · exact Finset.range_subset_range.mpr hC'
    · intro z hz
      simp only [Finset.mem_sdiff, Finset.mem_range] at hz
      apply g_zero
      have : C * (3 * C + 1) / 2 ≤ z * (3 * z + 1) / 2 :=
        Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))
      omega
    · intro z _
      rfl

def w1 : ∃ m : ℕ, 0 < m ∧ r m = 1 :=
  ⟨1, by norm_num, (r_eq 1 1 1 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

def w2 : ∃ m : ℕ, 0 < m ∧ r m = 2 :=
  ⟨3, by norm_num, (r_eq 3 1 2 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

def w3 : ∃ m : ℕ, 0 < m ∧ r m = 3 :=
  ⟨7, by norm_num, (r_eq 7 2 3 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

def w4 : ∃ m : ℕ, 0 < m ∧ r m = 4 :=
  ⟨17, by norm_num, (r_eq 17 3 4 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

def w5 : ∃ m : ℕ, 0 < m ∧ r m = 5 :=
  ⟨21, by norm_num, (r_eq 21 3 4 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

def w6 : ∃ m : ℕ, 0 < m ∧ r m = 6 :=
  ⟨51, by norm_num, (r_eq 51 4 6 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

def w7 : ∃ m : ℕ, 0 < m ∧ r m = 7 :=
  ⟨66, by norm_num, (r_eq 66 5 7 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

def w8 : ∃ m : ℕ, 0 < m ∧ r m = 8 :=
  ⟨72, by norm_num, (r_eq 72 5 7 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

def w9 : ∃ m : ℕ, 0 < m ∧ r m = 9 :=
  ⟨157, by norm_num, (r_eq 157 7 11 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

def w10 : ∃ m : ℕ, 0 < m ∧ r m = 10 :=
  ⟨147, by norm_num, (r_eq 147 7 10 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

def w11 : ∃ m : ℕ, 0 < m ∧ r m = 11 :=
  ⟨121, by norm_num, (r_eq 121 6 9 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

def w12 : ∃ m : ℕ, 0 < m ∧ r m = 12 :=
  ⟨136, by norm_num, (r_eq 136 6 10 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

def w13 : ∃ m : ℕ, 0 < m ∧ r m = 13 :=
  ⟨246, by norm_num, (r_eq 246 8 13 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

def w14 : ∃ m : ℕ, 0 < m ∧ r m = 14 :=
  ⟨297, by norm_num, (r_eq 297 9 14 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

def w15 : ∃ m : ℕ, 0 < m ∧ r m = 15 :=
  ⟨332, by norm_num, (r_eq 332 10 15 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

def w16 : ∃ m : ℕ, 0 < m ∧ r m = 16 :=
  ⟨367, by norm_num, (r_eq 367 10 16 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

def w17 : ∃ m : ℕ, 0 < m ∧ r m = 17 :=
  ⟨402, by norm_num, (r_eq 402 11 17 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

def w18 : ∃ m : ℕ, 0 < m ∧ r m = 18 :=
  ⟨506, by norm_num, (r_eq 506 12 19 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

def w19 : ∃ m : ℕ, 0 < m ∧ r m = 19 :=
  ⟨547, by norm_num, (r_eq 547 12 19 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

def w20 : ∃ m : ℕ, 0 < m ∧ r m = 20 :=
  ⟨577, by norm_num, (r_eq 577 13 20 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

def w21 : ∃ m : ℕ, 0 < m ∧ r m = 21 :=
  ⟨677, by norm_num, (r_eq 677 14 22 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

def w22 : ∃ m : ℕ, 0 < m ∧ r m = 22 :=
  ⟨796, by norm_num, (r_eq 796 15 23 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

def w23 : ∃ m : ℕ, 0 < m ∧ r m = 23 :=
  ⟨892, by norm_num, (r_eq 892 15 25 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

def w24 : ∃ m : ℕ, 0 < m ∧ r m = 24 :=
  ⟨731, by norm_num, (r_eq 731 14 22 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

def w25 : ∃ m : ℕ, 0 < m ∧ r m = 25 :=
  ⟨926, by norm_num, (r_eq 926 16 25 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

def w26 : ∃ m : ℕ, 0 < m ∧ r m = 26 :=
  ⟨1216, by norm_num, (r_eq 1216 18 29 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

def w27 : ∃ m : ℕ, 0 < m ∧ r m = 27 :=
  ⟨1116, by norm_num, (r_eq 1116 17 28 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

def w28 : ∃ m : ℕ, 0 < m ∧ r m = 28 :=
  ⟨976, by norm_num, (r_eq 976 16 26 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

def w29 : ∃ m : ℕ, 0 < m ∧ r m = 29 :=
  ⟨1181, by norm_num, (r_eq 1181 18 28 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

def w30 : ∃ m : ℕ, 0 < m ∧ r m = 30 :=
  ⟨1402, by norm_num, (r_eq 1402 19 31 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

def w31 : ∃ m : ℕ, 0 < m ∧ r m = 31 :=
  ⟨1556, by norm_num, (r_eq 1556 20 33 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

def w32 : ∃ m : ℕ, 0 < m ∧ r m = 32 :=
  ⟨1416, by norm_num, (r_eq 1416 19 31 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

def w33 : ∃ m : ℕ, 0 < m ∧ r m = 33 :=
  ⟨1507, by norm_num, (r_eq 1507 20 32 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

def w34 : ∃ m : ℕ, 0 < m ∧ r m = 34 :=
  ⟨1496, by norm_num, (r_eq 1496 20 32 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

def w35 : ∃ m : ℕ, 0 < m ∧ r m = 35 :=
  ⟨2287, by norm_num, (r_eq 2287 24 39 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

def w36 : ∃ m : ℕ, 0 < m ∧ r m = 36 :=
  ⟨1622, by norm_num, (r_eq 1622 21 33 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

def w37 : ∃ m : ℕ, 0 < m ∧ r m = 37 :=
  ⟨1977, by norm_num, (r_eq 1977 23 37 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

def w38 : ∃ m : ℕ, 0 < m ∧ r m = 38 :=
  ⟨2112, by norm_num, (r_eq 2112 23 38 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

def w39 : ∃ m : ℕ, 0 < m ∧ r m = 39 :=
  ⟨1942, by norm_num, (r_eq 1942 23 36 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

def w40 : ∃ m : ℕ, 0 < m ∧ r m = 40 :=
  ⟨2131, by norm_num, (r_eq 2131 24 38 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

def w41 : ∃ m : ℕ, 0 < m ∧ r m = 41 :=
  ⟨2017, by norm_num, (r_eq 2017 23 37 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

def w42 : ∃ m : ℕ, 0 < m ∧ r m = 42 :=
  ⟨2882, by norm_num, (r_eq 2882 27 44 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

def w43 : ∃ m : ℕ, 0 < m ∧ r m = 43 :=
  ⟨2767, by norm_num, (r_eq 2767 27 43 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

def w44 : ∃ m : ℕ, 0 < m ∧ r m = 44 :=
  ⟨2501, by norm_num, (r_eq 2501 26 41 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

def w45 : ∃ m : ℕ, 0 < m ∧ r m = 45 :=
  ⟨3162, by norm_num, (r_eq 3162 29 46 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

def w46 : ∃ m : ℕ, 0 < m ∧ r m = 46 :=
  ⟨3671, by norm_num, (r_eq 3671 31 50 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

def w47 : ∃ m : ℕ, 0 < m ∧ r m = 47 :=
  ⟨3097, by norm_num, (r_eq 3097 28 46 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

def w48 : ∃ m : ℕ, 0 < m ∧ r m = 48 :=
  ⟨3187, by norm_num, (r_eq 3187 29 46 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

def w49 : ∃ m : ℕ, 0 < m ∧ r m = 49 :=
  ⟨3047, by norm_num, (r_eq 3047 28 45 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

def w50 : ∃ m : ℕ, 0 < m ∧ r m = 50 :=
  ⟨3762, by norm_num, (r_eq 3762 31 50 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

def w51 : ∃ m : ℕ, 0 < m ∧ r m = 51 :=
  ⟨3867, by norm_num, (r_eq 3867 32 51 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

def w52 : ∃ m : ℕ, 0 < m ∧ r m = 52 :=
  ⟨2952, by norm_num, (r_eq 2952 28 45 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

def w53 : ∃ m : ℕ, 0 < m ∧ r m = 53 :=
  ⟨4356, by norm_num, (r_eq 4356 34 54 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

def w54 : ∃ m : ℕ, 0 < m ∧ r m = 54 :=
  ⟨4111, by norm_num, (r_eq 4111 33 53 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

def w55 : ∃ m : ℕ, 0 < m ∧ r m = 55 :=
  ⟨4826, by norm_num, (r_eq 4826 35 57 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

def w56 : ∃ m : ℕ, 0 < m ∧ r m = 56 :=
  ⟨5112, by norm_num, (r_eq 5112 36 59 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

def w57 : ∃ m : ℕ, 0 < m ∧ r m = 57 :=
  ⟨5211, by norm_num, (r_eq 5211 37 59 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

def w58 : ∃ m : ℕ, 0 < m ∧ r m = 58 :=
  ⟨4811, by norm_num, (r_eq 4811 35 57 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

def w59 : ∃ m : ℕ, 0 < m ∧ r m = 59 :=
  ⟨4686, by norm_num, (r_eq 4686 35 56 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

def w60 : ∃ m : ℕ, 0 < m ∧ r m = 60 :=
  ⟨5461, by norm_num, (r_eq 5461 37 61 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

def w61 : ∃ m : ℕ, 0 < m ∧ r m = 61 :=
  ⟨4917, by norm_num, (r_eq 4917 36 58 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

def w62 : ∃ m : ℕ, 0 < m ∧ r m = 62 :=
  ⟨5596, by norm_num, (r_eq 5596 38 61 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

def w63 : ∃ m : ℕ, 0 < m ∧ r m = 63 :=
  ⟨5406, by norm_num, (r_eq 5406 37 60 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

def w64 : ∃ m : ℕ, 0 < m ∧ r m = 64 :=
  ⟨5372, by norm_num, (r_eq 5372 37 60 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

def w65 : ∃ m : ℕ, 0 < m ∧ r m = 65 :=
  ⟨6256, by norm_num, (r_eq 6256 40 65 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

def w66 : ∃ m : ℕ, 0 < m ∧ r m = 66 :=
  ⟨5346, by norm_num, (r_eq 5346 37 60 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

def w67 : ∃ m : ℕ, 0 < m ∧ r m = 67 :=
  ⟨6267, by norm_num, (r_eq 6267 40 65 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

def w68 : ∃ m : ℕ, 0 < m ∧ r m = 68 :=
  ⟨5882, by norm_num, (r_eq 5882 39 63 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

def w69 : ∃ m : ℕ, 0 < m ∧ r m = 69 :=
  ⟨5176, by norm_num, (r_eq 5176 36 59 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

def w70 : ∃ m : ℕ, 0 < m ∧ r m = 70 :=
  ⟨7166, by norm_num, (r_eq 7166 43 69 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

def w71 : ∃ m : ℕ, 0 < m ∧ r m = 71 :=
  ⟨7572, by norm_num, (r_eq 7572 44 71 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

def w72 : ∃ m : ℕ, 0 < m ∧ r m = 72 :=
  ⟨8657, by norm_num, (r_eq 8657 47 76 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

def w73 : ∃ m : ℕ, 0 < m ∧ r m = 73 :=
  ⟨7607, by norm_num, (r_eq 7607 44 72 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

def w74 : ∃ m : ℕ, 0 < m ∧ r m = 74 :=
  ⟨8146, by norm_num, (r_eq 8146 46 74 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

def w75 : ∃ m : ℕ, 0 < m ∧ r m = 75 :=
  ⟨8137, by norm_num, (r_eq 8137 46 74 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

def w76 : ∃ m : ℕ, 0 < m ∧ r m = 76 :=
  ⟨9207, by norm_num, (r_eq 9207 48 79 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

def w77 : ∃ m : ℕ, 0 < m ∧ r m = 77 :=
  ⟨6802, by norm_num, (r_eq 6802 42 68 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

def w78 : ∃ m : ℕ, 0 < m ∧ r m = 78 :=
  ⟨8976, by norm_num, (r_eq 8976 48 78 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

def w79 : ∃ m : ℕ, 0 < m ∧ r m = 79 :=
  ⟨8881, by norm_num, (r_eq 8881 48 77 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

def w80 : ∃ m : ℕ, 0 < m ∧ r m = 80 :=
  ⟨9431, by norm_num, (r_eq 9431 49 80 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

def w81 : ∃ m : ℕ, 0 < m ∧ r m = 81 :=
  ⟨8916, by norm_num, (r_eq 8916 48 77 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

def w82 : ∃ m : ℕ, 0 < m ∧ r m = 82 :=
  ⟨8661, by norm_num, (r_eq 8661 47 76 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

def w83 : ∃ m : ℕ, 0 < m ∧ r m = 83 :=
  ⟨9046, by norm_num, (r_eq 9046 48 78 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

def w84 : ∃ m : ℕ, 0 < m ∧ r m = 84 :=
  ⟨9257, by norm_num, (r_eq 9257 49 79 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

def w85 : ∃ m : ℕ, 0 < m ∧ r m = 85 :=
  ⟨9376, by norm_num, (r_eq 9376 49 79 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

def w86 : ∃ m : ℕ, 0 < m ∧ r m = 86 :=
  ⟨10307, by norm_num, (r_eq 10307 51 83 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

def w87 : ∃ m : ℕ, 0 < m ∧ r m = 87 :=
  ⟨10652, by norm_num, (r_eq 10652 52 85 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

def w88 : ∃ m : ℕ, 0 < m ∧ r m = 88 :=
  ⟨10432, by norm_num, (r_eq 10432 52 84 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

def w89 : ∃ m : ℕ, 0 < m ∧ r m = 89 :=
  ⟨10806, by norm_num, (r_eq 10806 52 85 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

def w90 : ∃ m : ℕ, 0 < m ∧ r m = 90 :=
  ⟨11686, by norm_num, (r_eq 11686 55 89 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

def w91 : ∃ m : ℕ, 0 < m ∧ r m = 91 :=
  ⟨10377, by norm_num, (r_eq 10377 51 84 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

def w92 : ∃ m : ℕ, 0 < m ∧ r m = 92 :=
  ⟨10986, by norm_num, (r_eq 10986 53 86 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

def w93 : ∃ m : ℕ, 0 < m ∧ r m = 93 :=
  ⟨13116, by norm_num, (r_eq 13116 58 94 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

def w94 : ∃ m : ℕ, 0 < m ∧ r m = 94 :=
  ⟨12427, by norm_num, (r_eq 12427 56 91 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

def w95 : ∃ m : ℕ, 0 < m ∧ r m = 95 :=
  ⟨13492, by norm_num, (r_eq 13492 59 95 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

def w96 : ∃ m : ℕ, 0 < m ∧ r m = 96 :=
  ⟨14212, by norm_num, (r_eq 14212 60 98 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

def w97 : ∃ m : ℕ, 0 < m ∧ r m = 97 :=
  ⟨12941, by norm_num, (r_eq 12941 57 93 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

def w98 : ∃ m : ℕ, 0 < m ∧ r m = 98 :=
  ⟨13162, by norm_num, (r_eq 13162 58 94 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

def w99 : ∃ m : ℕ, 0 < m ∧ r m = 99 :=
  ⟨15122, by norm_num, (r_eq 15122 62 101 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

def w100 : ∃ m : ℕ, 0 < m ∧ r m = 100 :=
  ⟨15676, by norm_num, (r_eq 15676 63 103 (by decide) (by decide) (by decide) (by decide)).trans (by decide +kernel)⟩

end OMA.P254680

theorem OMA.solution : OMA.R_oeis_a254680_R1.H1 := by
  intro n hn hpos
  interval_cases n
  · exact OMA.P254680.w1
  · exact OMA.P254680.w2
  · exact OMA.P254680.w3
  · exact OMA.P254680.w4
  · exact OMA.P254680.w5
  · exact OMA.P254680.w6
  · exact OMA.P254680.w7
  · exact OMA.P254680.w8
  · exact OMA.P254680.w9
  · exact OMA.P254680.w10
  · exact OMA.P254680.w11
  · exact OMA.P254680.w12
  · exact OMA.P254680.w13
  · exact OMA.P254680.w14
  · exact OMA.P254680.w15
  · exact OMA.P254680.w16
  · exact OMA.P254680.w17
  · exact OMA.P254680.w18
  · exact OMA.P254680.w19
  · exact OMA.P254680.w20
  · exact OMA.P254680.w21
  · exact OMA.P254680.w22
  · exact OMA.P254680.w23
  · exact OMA.P254680.w24
  · exact OMA.P254680.w25
  · exact OMA.P254680.w26
  · exact OMA.P254680.w27
  · exact OMA.P254680.w28
  · exact OMA.P254680.w29
  · exact OMA.P254680.w30
  · exact OMA.P254680.w31
  · exact OMA.P254680.w32
  · exact OMA.P254680.w33
  · exact OMA.P254680.w34
  · exact OMA.P254680.w35
  · exact OMA.P254680.w36
  · exact OMA.P254680.w37
  · exact OMA.P254680.w38
  · exact OMA.P254680.w39
  · exact OMA.P254680.w40
  · exact OMA.P254680.w41
  · exact OMA.P254680.w42
  · exact OMA.P254680.w43
  · exact OMA.P254680.w44
  · exact OMA.P254680.w45
  · exact OMA.P254680.w46
  · exact OMA.P254680.w47
  · exact OMA.P254680.w48
  · exact OMA.P254680.w49
  · exact OMA.P254680.w50
  · exact OMA.P254680.w51
  · exact OMA.P254680.w52
  · exact OMA.P254680.w53
  · exact OMA.P254680.w54
  · exact OMA.P254680.w55
  · exact OMA.P254680.w56
  · exact OMA.P254680.w57
  · exact OMA.P254680.w58
  · exact OMA.P254680.w59
  · exact OMA.P254680.w60
  · exact OMA.P254680.w61
  · exact OMA.P254680.w62
  · exact OMA.P254680.w63
  · exact OMA.P254680.w64
  · exact OMA.P254680.w65
  · exact OMA.P254680.w66
  · exact OMA.P254680.w67
  · exact OMA.P254680.w68
  · exact OMA.P254680.w69
  · exact OMA.P254680.w70
  · exact OMA.P254680.w71
  · exact OMA.P254680.w72
  · exact OMA.P254680.w73
  · exact OMA.P254680.w74
  · exact OMA.P254680.w75
  · exact OMA.P254680.w76
  · exact OMA.P254680.w77
  · exact OMA.P254680.w78
  · exact OMA.P254680.w79
  · exact OMA.P254680.w80
  · exact OMA.P254680.w81
  · exact OMA.P254680.w82
  · exact OMA.P254680.w83
  · exact OMA.P254680.w84
  · exact OMA.P254680.w85
  · exact OMA.P254680.w86
  · exact OMA.P254680.w87
  · exact OMA.P254680.w88
  · exact OMA.P254680.w89
  · exact OMA.P254680.w90
  · exact OMA.P254680.w91
  · exact OMA.P254680.w92
  · exact OMA.P254680.w93
  · exact OMA.P254680.w94
  · exact OMA.P254680.w95
  · exact OMA.P254680.w96
  · exact OMA.P254680.w97
  · exact OMA.P254680.w98
  · exact OMA.P254680.w99
  · exact OMA.P254680.w100
