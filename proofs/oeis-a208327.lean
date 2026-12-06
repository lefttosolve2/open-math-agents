import OMAStatements.S_oeis_a208327

/-!
# Proof of OEIS A208327

Because `π` is irrational (`irrational_pi`), for every positive integer `n`:
`0 < |cos n| < 1`, `0 < |sin n| < 1`, and `cos (2n) ≠ 0`.
Hence `j < f j < j + 1` and `k < g k < k + 1` for all positive indices `j, k`,
which isolates `{j > 0 | f j < f n} = Ioo 0 n`, sets `{k > 0 | g k < f n}` to
`Ioc 0 n` when `0 < cos (2n)` and `Ioo 0 n` otherwise, and equates
`g n < f n` with `0 < cos (2n)`.
-/

namespace OMA.P_oeis_a208327

open OMA.S_oeis_a208327

private lemma pi_mul_rat_ne_nat {m : ℤ} {a : ℤ} {b : ℕ}
    (hm : m ≠ 0) (hb : 0 < b) : (m : ℝ) ≠ (a : ℝ) * Real.pi / (b : ℝ) := by
  intro heq
  have ha : a ≠ 0 := by
    rintro rfl
    simp at heq
    exact hm heq
  have hpi : Real.pi = (((m * (b : ℤ) : ℤ) / a : ℚ) : ℝ) := by
    push_cast
    have ha_r : (a : ℝ) ≠ 0 := Int.cast_ne_zero.mpr ha
    have hb_r : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
    field_simp [ha_r, hb_r] at heq ⊢
    linarith
  exact irrational_pi ⟨((m * (b : ℤ) : ℤ) / a : ℚ), hpi.symm⟩

private lemma abs_cos_lt_one_of_pos {j : ℕ} (hj : 0 < j) : |Real.cos j| < 1 := by
  refine lt_of_le_of_ne (Real.abs_cos_le_one j) ?_
  intro habs
  have hsq : Real.cos j ^ 2 = 1 := by
    calc
      Real.cos j ^ 2 = |Real.cos j| ^ 2 := (sq_abs _).symm
      _ = 1 := by rw [habs, one_pow]
  have hsin0 : Real.sin j = 0 := by
    nlinarith [Real.sin_sq_add_cos_sq j]
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin0
  exact pi_mul_rat_ne_nat (m := (j : ℤ)) (a := k) (b := 1) (Int.ofNat_ne_zero.mpr hj.ne')
    zero_lt_one (by simpa using hk.symm)

private lemma abs_cos_pos_of_pos {j : ℕ} (hj : 0 < j) : 0 < |Real.cos j| := by
  refine abs_pos.mpr ?_
  intro hcos0
  obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.mp hcos0
  have hpi : (j : ℝ) = ((2 * k + 1 : ℤ) : ℝ) * Real.pi / 2 := by
    push_cast
    linarith [hk]
  exact pi_mul_rat_ne_nat (a := 2 * k + 1) (b := 2) (by omega) (by norm_num) hpi

private lemma abs_sin_lt_one_of_pos {k : ℕ} (hk : 0 < k) : |Real.sin k| < 1 := by
  refine lt_of_le_of_ne (Real.abs_sin_le_one k) ?_
  intro habs
  have hsq : Real.sin k ^ 2 = 1 := by
    calc
      Real.sin k ^ 2 = |Real.sin k| ^ 2 := (sq_abs _).symm
      _ = 1 := by rw [habs, one_pow]
  have hcos0 : Real.cos k = 0 := by
    nlinarith [Real.sin_sq_add_cos_sq k]
  exact (abs_cos_pos_of_pos hk).ne' (abs_eq_zero.mpr hcos0)

private lemma abs_sin_pos_of_pos {k : ℕ} (hk : 0 < k) : 0 < |Real.sin k| := by
  refine abs_pos.mpr ?_
  intro hsin0
  obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hsin0
  exact pi_mul_rat_ne_nat (m := (k : ℤ)) (a := m) (b := 1) (Int.ofNat_ne_zero.mpr hk.ne')
    zero_lt_one (by simpa using hm.symm)

private lemma cos_two_mul_ne_zero {n : ℕ} (hn : 0 < n) : Real.cos (2 * (n : ℝ)) ≠ 0 := by
  intro h0
  obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.mp h0
  have hpi : ((2 * n : ℤ) : ℝ) = ((2 * k + 1 : ℤ) : ℝ) * Real.pi / 2 := by
    push_cast
    linarith [hk]
  exact pi_mul_rat_ne_nat (a := 2 * k + 1) (b := 2) (by omega) (by norm_num) hpi

private lemma f_bounds {j : ℕ} (hj : 0 < j) : (j : ℝ) < f j ∧ f j < (j : ℝ) + 1 := by
  have h1 := abs_cos_pos_of_pos hj
  have h2 := abs_cos_lt_one_of_pos hj
  exact ⟨by dsimp [f]; linarith, by dsimp [f]; linarith⟩

private lemma g_bounds {k : ℕ} (hk : 0 < k) : (k : ℝ) < g k ∧ g k < (k : ℝ) + 1 := by
  have h1 := abs_sin_pos_of_pos hk
  have h2 := abs_sin_lt_one_of_pos hk
  exact ⟨by dsimp [g]; linarith, by dsimp [g]; linarith⟩

end OMA.P_oeis_a208327

open OMA.S_oeis_a208327 OMA.P_oeis_a208327

theorem OMA.solution : type_of% @OMA.S_oeis_a208327.main := by
  intro n hn
  have hcos2 : Real.cos (2 * (n : ℝ)) = Real.cos n ^ 2 - Real.sin n ^ 2 :=
    Real.cos_two_mul' (n : ℝ)
  have hcos_ne : Real.cos (2 * (n : ℝ)) ≠ 0 := cos_two_mul_ne_zero hn
  have hgn_ne : g n ≠ f n := by
    intro heq
    have habs : |Real.sin n| = |Real.cos n| := by
      dsimp [f, g] at heq
      linarith
    have hsq : Real.sin n ^ 2 = Real.cos n ^ 2 := by
      calc
        Real.sin n ^ 2 = |Real.sin n| ^ 2 := (sq_abs _).symm
        _ = |Real.cos n| ^ 2 := by rw [habs]
        _ = Real.cos n ^ 2 := sq_abs _
    exact hcos_ne (by linarith)
  refine ⟨hgn_ne, ?_⟩
  have hf_set : {j : ℕ | 0 < j ∧ f j < f n} = ((Finset.Ioo 0 n : Finset ℕ) : Set ℕ) := by
    ext j
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_Ioo]
    constructor
    · rintro ⟨hj, hlt⟩
      refine ⟨hj, ?_⟩
      by_contra hle
      push Not at hle
      rcases eq_or_lt_of_le hle with rfl | hgt
      · exact lt_irrefl _ hlt
      · have hfn := (f_bounds hn).2
        have hfj := (f_bounds hj).1
        have hnat : (n : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hgt
        linarith
    · rintro ⟨hj, hjn⟩
      refine ⟨hj, ?_⟩
      have hfj := (f_bounds hj).2
      have hfn := (f_bounds hn).1
      have hnat : (j : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hjn
      linarith
  have hf_card : {j : ℕ | 0 < j ∧ f j < f n}.ncard = n - 1 := by
    rw [hf_set, Set.ncard_coe_finset, Nat.card_Ioo]
    omega
  have hlt_iff : g n < f n ↔ 0 < Real.cos (2 * (n : ℝ)) := by
    have hdiff : Real.cos (2 * (n : ℝ)) =
        (|Real.cos n| - |Real.sin n|) * (|Real.cos n| + |Real.sin n|) := by
      rw [hcos2, ← sq_abs (Real.cos n), ← sq_abs (Real.sin n)]
      ring
    have hsum_pos : 0 < |Real.cos n| + |Real.sin n| :=
      add_pos (abs_cos_pos_of_pos hn) (abs_sin_pos_of_pos hn)
    have hlt_abs : g n < f n ↔ |Real.sin n| < |Real.cos n| := by
      dsimp [f, g]
      constructor <;> intro h <;> linarith
    rw [hlt_abs, hdiff]
    constructor
    · intro h
      exact mul_pos (sub_pos.mpr h) hsum_pos
    · intro h
      exact sub_pos.mp (pos_of_mul_pos_left h hsum_pos.le)
  by_cases hpos : 0 < Real.cos (2 * (n : ℝ))
  · rw [if_pos hpos]
    have hg_set : {k : ℕ | 0 < k ∧ g k < f n} = ((Finset.Ioc 0 n : Finset ℕ) : Set ℕ) := by
      ext k
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_Ioc]
      constructor
      · rintro ⟨hk, hlt⟩
        refine ⟨hk, ?_⟩
        by_contra hgt
        push Not at hgt
        have hfn := (f_bounds hn).2
        have hgk := (g_bounds hk).1
        have hnat : (n : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hgt
        linarith
      · rintro ⟨hk, hkn⟩
        refine ⟨hk, ?_⟩
        rcases eq_or_lt_of_le hkn with rfl | hlt
        · exact hlt_iff.mpr hpos
        · have hgk := (g_bounds hk).2
          have hfn := (f_bounds hn).1
          have hnat : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hlt
          linarith
    have hg_card : {k : ℕ | 0 < k ∧ g k < f n}.ncard = n := by
      rw [hg_set, Set.ncard_coe_finset, Nat.card_Ioc]
      omega
    rw [hf_card, hg_card]
    omega
  · rw [if_neg hpos]
    have hg_set : {k : ℕ | 0 < k ∧ g k < f n} = ((Finset.Ioo 0 n : Finset ℕ) : Set ℕ) := by
      ext k
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_Ioo]
      constructor
      · rintro ⟨hk, hlt⟩
        refine ⟨hk, ?_⟩
        by_contra hle
        push Not at hle
        rcases eq_or_lt_of_le hle with rfl | hgt
        · exact hpos (hlt_iff.mp hlt)
        · have hfn := (f_bounds hn).2
          have hgk := (g_bounds hk).1
          have hnat : (n : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hgt
          linarith
      · rintro ⟨hk, hkn⟩
        refine ⟨hk, ?_⟩
        have hgk := (g_bounds hk).2
        have hfn := (f_bounds hn).1
        have hnat : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hkn
        linarith
    have hg_card : {k : ℕ | 0 < k ∧ g k < f n}.ncard = n - 1 := by
      rw [hg_set, Set.ncard_coe_finset, Nat.card_Ioo]
      omega
    rw [hf_card, hg_card]
    omega
