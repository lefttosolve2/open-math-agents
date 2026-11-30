import OMAStatements.S_mo_208707
import Mathlib

namespace OMA.P_mo_208707

open OMA.S_mo_208707 Filter Topology Finset

lemma choose_le_add (a b k : ℕ) : a.choose b ≤ (a + k).choose (b + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, ← add_assoc, Nat.choose_succ_succ]
    exact le_trans ih (Nat.le_add_right _ _)

lemma vandermonde (L W M : ℕ) (hM : M ≤ L) :
    ∑ j ∈ range (W + 1), ways L W M j = L.choose W := by
  have h := Nat.add_choose_eq M (L - M) W
  rw [Nat.add_sub_cancel' hM] at h
  rw [h, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => M.choose i * (L - M).choose j)]
  rfl

lemma notP_bound (L W M : ℕ) (P : ℕ → Prop) [DecidablePred P] (hM1 : 1 ≤ M) (hML : M ≤ L)
    (hP : ∀ j, j < M → P j) :
    (∑ j ∈ (range (W + 1)).filter (fun j => ¬ P j), ways L W M j) * L ≤ W * L.choose W := by
  have h1 : ∑ j ∈ (range (W + 1)).filter (fun j => ¬ P j), ways L W M j
      ≤ ∑ j ∈ range (W + 1), if j = M then (L - M).choose (W - M) else 0 := by
    rw [Finset.sum_filter]
    apply Finset.sum_le_sum
    intro j hj
    by_cases hPj : P j
    · simp [hPj]
    · simp only [hPj, not_false_eq_true, if_true]
      have hjM : M ≤ j := by
        by_contra hlt
        exact hPj (hP j (not_le.mp hlt))
      rcases hjM.eq_or_lt with h | h
      · subst h
        simp [ways]
      · have hne : j ≠ M := h.ne'
        simp [ways, Nat.choose_eq_zero_of_lt h, hne]
  simp only [Finset.sum_ite_eq', mem_range] at h1
  by_cases hMW : M ≤ W
  · rw [if_pos (by omega)] at h1
    have h2 : (L - M).choose (W - M) ≤ (L - 1).choose (W - 1) := by
      have h := choose_le_add (L - M) (W - M) (M - 1)
      have e1 : L - M + (M - 1) = L - 1 := by omega
      have e2 : W - M + (M - 1) = W - 1 := by omega
      rwa [e1, e2] at h
    have h3 : (L - 1).choose (W - 1) * L = W * L.choose W := by
      obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
      obtain ⟨W', rfl⟩ : ∃ W', W = W' + 1 := ⟨W - 1, by omega⟩
      have h := Nat.add_one_mul_choose_eq L' W'
      simp only [Nat.add_sub_cancel]
      linarith
    calc _ ≤ (L - 1).choose (W - 1) * L := Nat.mul_le_mul_right _ (h1.trans h2)
      _ = _ := h3
  · rw [if_neg (by omega)] at h1
    rw [Nat.le_zero.mp h1]
    simp

lemma one_sub_singleProb (L W M : ℕ) (P : ℕ → Prop) (hM1 : 1 ≤ M) (hML : M ≤ L)
    (hWL : W ≤ L) (hP : ∀ j, j < M → P j) :
    0 ≤ 1 - singleProb L W M P ∧ 1 - singleProb L W M P ≤ 1 ∧
      1 - singleProb L W M P ≤ (W : ℝ) / L := by
  classical
  have hC : 0 < L.choose W := Nat.choose_pos hWL
  have hL : 0 < L := by omega
  have hsum := Finset.sum_filter_add_sum_filter_not (range (W + 1)) P (fun j => ways L W M j)
  rw [vandermonde L W M hML] at hsum
  have hb := notP_bound L W M P hM1 hML hP
  have hsp : singleProb L W M P
      = (∑ j ∈ (range (W + 1)).filter P, (ways L W M j : ℝ)) / L.choose W := by
    unfold singleProb
    congr
  have hsumR : (∑ j ∈ (range (W + 1)).filter P, (ways L W M j : ℝ))
      + (∑ j ∈ (range (W + 1)).filter (fun j => ¬ P j), (ways L W M j : ℝ))
      = (L.choose W : ℝ) := by
    exact_mod_cast hsum
  have hbR : (∑ j ∈ (range (W + 1)).filter (fun j => ¬ P j), (ways L W M j : ℝ)) * L
      ≤ W * L.choose W := by
    exact_mod_cast hb
  have hA0 : (0 : ℝ) ≤ ∑ j ∈ (range (W + 1)).filter P, (ways L W M j : ℝ) :=
    Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  have hB0 : (0 : ℝ) ≤ ∑ j ∈ (range (W + 1)).filter (fun j => ¬ P j), (ways L W M j : ℝ) :=
    Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  have hCR : (0 : ℝ) < L.choose W := by exact_mod_cast hC
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL
  have e : 1 - singleProb L W M P
      = (∑ j ∈ (range (W + 1)).filter (fun j => ¬ P j), (ways L W M j : ℝ)) / L.choose W := by
    rw [hsp, eq_div_iff hCR.ne', sub_mul, div_mul_cancel₀ _ hCR.ne']
    linarith
  rw [e]
  refine ⟨div_nonneg hB0 hCR.le, ?_, ?_⟩
  · rw [div_le_one hCR]
    linarith
  · rw [div_le_div_iff₀ hCR hLR]
    exact hbR

lemma P_of_lt (n : ℕ) (c : ℝ) (hn : 0 < n) (hc : 1 < c) (j : ℕ) (hj : j < block n c) :
    ∃ d : ℝ, 1 < d ∧ (j : ℝ) < threshold n c d := by
  have hc0 : 0 < c := by linarith
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have ha : 0 < (n : ℝ) / c := by positivity
  have hjlt : (j : ℝ) < 2 ^ ((n : ℝ) / c) := by
    have h1 : ((block n c : ℕ) : ℝ) ≤ 2 ^ ((n : ℝ) / c) := Nat.floor_le (by positivity)
    have h2 : (j : ℝ) < (block n c : ℝ) := by exact_mod_cast hj
    linarith
  rcases Nat.eq_zero_or_pos j with h0 | hpos
  · subst h0
    refine ⟨2, by norm_num, ?_⟩
    simp only [Nat.cast_zero]
    unfold threshold
    positivity
  · have hjR : (0 : ℝ) < j := by exact_mod_cast hpos
    have hl0 : 0 ≤ Real.log j := Real.log_nonneg (by exact_mod_cast hpos)
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlA : Real.log j < (n : ℝ) / c * Real.log 2 :=
      (Real.lt_rpow_iff_log_lt hjR (by norm_num)).mp hjlt
    have e1 : ∀ d : ℝ, (n : ℝ) / (c * d) * Real.log 2 = (n : ℝ) / c * Real.log 2 / d := by
      intro d
      ring
    obtain ⟨A, hA⟩ : ∃ A : ℝ, A = (n : ℝ) / c * Real.log 2 := ⟨_, rfl⟩
    rw [← hA] at hlA
    have hApos : 0 < A := by linarith
    have hAl : 0 < A + Real.log j := by linarith
    have hd : A / (2 * A / (A + Real.log j)) = (A + Real.log j) / 2 := by
      field_simp
    refine ⟨2 * A / (A + Real.log j), ?_, ?_⟩
    · rw [lt_div_iff₀ hAl]
      linarith
    · unfold threshold
      rw [Real.lt_rpow_iff_log_lt hjR (by norm_num), e1, ← hA, hd]
      linarith

end OMA.P_mo_208707

open OMA.S_mo_208707 OMA.P_mo_208707 Filter Topology Finset in
theorem OMA.solution : type_of% @OMA.S_mo_208707.main := by
  intro s t c hs0 hs1 ht0 ht1 hc
  have hc0 : 0 < c := by linarith
  have hlim : Tendsto (fun n : ℕ => ((1 : ℝ) / 2) ^ ((n : ℝ) ^ s)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) ^ s) atTop atTop :=
      (tendsto_rpow_atTop hs0).comp tendsto_natCast_atTop_atTop
    exact (tendsto_rpow_atTop_of_base_lt_one (1 / 2) (by norm_num) (by norm_num)).comp h1
  have hbound : ∀ᶠ n : ℕ in atTop,
      1 - ((1 : ℝ) / 2) ^ ((n : ℝ) ^ s)
        ≤ anyProb (2 ^ n) (weight n s) (block n c) (draws n t)
          (fun j ↦ ∃ d : ℝ, 1 < d ∧ (j : ℝ) < threshold n c d) ∧
      anyProb (2 ^ n) (weight n s) (block n c) (draws n t)
          (fun j ↦ ∃ d : ℝ, 1 < d ∧ (j : ℝ) < threshold n c d) ≤ 1 := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hns : 0 ≤ (n : ℝ) ^ s := by positivity
    have hM1 : 1 ≤ block n c := by
      unfold block
      apply Nat.le_floor
      simp only [Nat.cast_one]
      exact Real.one_le_rpow (by norm_num) (by positivity)
    have hML : block n c ≤ 2 ^ n := by
      unfold block
      apply Nat.floor_le_of_le
      push_cast
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (div_le_self (by positivity) hc.le)
    have hWL : weight n s ≤ 2 ^ n := by
      unfold weight
      apply Nat.floor_le_of_le
      push_cast
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hr : 1 ≤ draws n t := by
      unfold draws
      apply Nat.le_floor
      simp only [Nat.cast_one]
      exact Real.one_le_rpow (by norm_num) (by positivity)
    obtain ⟨h0, hle1, h1⟩ := one_sub_singleProb (2 ^ n) (weight n s) (block n c)
      (fun j ↦ ∃ d : ℝ, 1 < d ∧ (j : ℝ) < threshold n c d) hM1 hML hWL (P_of_lt n c hn hc)
    have hWb : ((weight n s : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ) ≤ ((1 : ℝ) / 2) ^ ((n : ℝ) ^ s) := by
      have hw : (weight n s : ℝ) ≤ 2 ^ ((n : ℝ) - (n : ℝ) ^ s) := Nat.floor_le (by positivity)
      have e : (2 : ℝ) ^ ((n : ℝ) - (n : ℝ) ^ s) = 2 ^ n * ((1 : ℝ) / 2) ^ ((n : ℝ) ^ s) := by
        rw [Real.rpow_sub (by norm_num), Real.rpow_natCast, one_div,
          Real.inv_rpow (by norm_num), div_eq_mul_inv]
      rw [div_le_iff₀ (by positivity)]
      push_cast
      rw [e] at hw
      linarith
    unfold anyProb
    have hp1 := pow_le_of_le_one h0 hle1 (by omega : draws n t ≠ 0)
    have hp0 := pow_nonneg h0 (draws n t)
    constructor <;> linarith
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun n : ℕ => 1 - ((1 : ℝ) / 2) ^ ((n : ℝ) ^ s))
    (h := fun _ => (1 : ℝ)) ?_ tendsto_const_nhds
    (hbound.mono fun n h => h.1) (hbound.mono fun n h => h.2)
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hlim
