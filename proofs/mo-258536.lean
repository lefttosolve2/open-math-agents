import OMAStatements.S_mo_258536

open scoped BigOperators
open Finset

namespace Test258

lemma piFinset_fin1 (s : Finset ℕ) :
    Fintype.piFinset (fun _ : Fin 1 => s) = s.image (fun a => fun _ : Fin 1 => a) := by
  ext f
  constructor
  · intro hf
    refine mem_image.mpr ⟨f 0, ?_, ?_⟩
    · exact (Fintype.mem_piFinset.mp hf) 0
    · funext i
      rw [Subsingleton.elim i 0]
  · intro hf
    rw [Fintype.mem_piFinset]
    rcases mem_image.mp hf with ⟨a, ha, rfl⟩
    intro i
    exact ha

lemma K_one_eq (n : ℕ) :
    OMA.S_mo_258536.K 1 n =
      ∏ l ∈ Finset.Icc 1 n, 4 * Real.cos (Real.pi * (l : ℝ) / (2 * n + 1)) ^ 2 := by
  unfold OMA.S_mo_258536.K
  rw [piFinset_fin1]
  rw [Finset.prod_image (fun a _ b _ h => congrFun h 0)]
  apply Finset.prod_congr rfl
  intro l hl
  simp


lemma icc_one_eq_image_succ_range (n : ℕ) :
    Finset.Icc 1 n = (Finset.range n).image Nat.succ := by
  ext x
  simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨h1, hxn⟩
    exact ⟨x - 1, by omega, by omega⟩
  · rintro ⟨k, hk, rfl⟩
    omega

lemma K_one_range_eq (n : ℕ) :
    OMA.S_mo_258536.K 1 n =
      ∏ k ∈ Finset.range n,
        4 * Real.cos (Real.pi * ((k + 1 : ℕ) : ℝ) / (2 * n + 1)) ^ 2 := by
  rw [K_one_eq, icc_one_eq_image_succ_range]
  rw [Finset.prod_image Nat.succ_injective.injOn]

noncomputable def cterm (n k : ℕ) : ℝ :=
  Real.cos (Real.pi * ((k + 1 : ℕ) : ℝ) / (2 * n + 1))

lemma cterm_shift_eq_neg_reflect (n k : ℕ) (hk : k ∈ Finset.range n) :
    cterm n (n + k) = -cterm n (n - 1 - k) := by
  unfold cterm
  have hklt : k < n := Finset.mem_range.mp hk
  have hden : (2 * n + 1 : ℝ) ≠ 0 := by positivity
  have hnat : 2 * n + 1 - (n - 1 - k + 1) = n + k + 1 := by omega
  rw [← Real.cos_pi_sub (Real.pi * ((n - 1 - k + 1 : ℕ) : ℝ) / (2 * n + 1))]
  congr 1
  have hcast : (((2 * n + 1) - (n - 1 - k + 1) : ℕ) : ℝ) = ((n + k + 1 : ℕ) : ℝ) := by
    exact_mod_cast hnat
  calc
    Real.pi * ((n + k + 1 : ℕ) : ℝ) / (2 * n + 1)
        = Real.pi * (((2 * n + 1) - (n - 1 - k + 1) : ℕ) : ℝ) / (2 * n + 1) := by
          rw [hcast]
    _ = Real.pi - Real.pi * ((n - 1 - k + 1 : ℕ) : ℝ) / (2 * n + 1) := by
          have ha_le : n - 1 - k + 1 ≤ 2 * n + 1 := by omega
          rw [Nat.cast_sub ha_le]
          field_simp
          push_cast
          ring_nf

lemma second_half_prod (n : ℕ) :
    (∏ k ∈ Finset.range n, cterm n (n + k)) =
      (-1) ^ n * ∏ k ∈ Finset.range n, cterm n k := by
  calc
    (∏ k ∈ Finset.range n, cterm n (n + k))
        = ∏ k ∈ Finset.range n, (-cterm n (n - 1 - k)) := by
          apply Finset.prod_congr rfl
          intro k hk
          exact cterm_shift_eq_neg_reflect n k hk
    _ = (-1) ^ n * ∏ k ∈ Finset.range n, cterm n (n - 1 - k) := by
          rw [Finset.prod_neg, Finset.card_range]
    _ = (-1) ^ n * ∏ k ∈ Finset.range n, cterm n k := by
          rw [Finset.prod_range_reflect]

lemma full_prod_eq (n : ℕ) :
    (∏ k ∈ Finset.range (2 * n), cterm n k) =
      (-1) ^ n * (∏ k ∈ Finset.range n, cterm n k) ^ 2 := by
  rw [show 2 * n = n + n by omega, Finset.prod_range_add]
  rw [second_half_prod]
  ring


open Polynomial.Chebyshev

lemma splits_U_real_test (m : ℕ) : (U ℝ m).Splits := by
  rw [Polynomial.splits_iff_card_roots, roots_U_real]
  change #((Finset.range m).image
    (fun k : ℕ => Real.cos ((k + 1 : ℝ) * Real.pi / ((m : ℝ) + 1)))) = (U ℝ m).natDegree
  rw [Finset.card_image_of_injOn]
  · simp [natDegree_U_natCast]
  · exact (Finset.range m).nodup_map_iff_injOn.mp (roots_U_real_nodup m)

lemma roots_prod_eq_full (n : ℕ) :
    (U ℝ (((2 * n : ℕ) : ℤ))).roots.prod = ∏ k ∈ Finset.range (2 * n), cterm n k := by
  classical
  rw [roots_U_real (2 * n)]
  rw [Finset.image_val_of_injOn <|
    (Finset.range (2 * n)).nodup_map_iff_injOn.mp (roots_U_real_nodup (2 * n))]
  apply Finset.prod_congr rfl
  intro k hk
  unfold cterm
  congr 1
  push_cast
  ring

lemma vieta_U_even (n : ℕ) :
    (-1 : ℝ) ^ n =
      2 ^ (2 * n) * (U ℝ (((2 * n : ℕ) : ℤ))).roots.prod := by
  have hs := splits_U_real_test (2 * n)
  have hv := hs.coeff_zero_eq_leadingCoeff_mul_prod_roots
  have hz : (((2 * n : ℕ) : ℤ)) = 2 * (n : ℤ) := by norm_num
  have hzero := U_eval_two_mul_zero ℝ (n : ℤ)
  rw [← hz] at hzero
  rw [Polynomial.coeff_zero_eq_eval_zero, natDegree_U_natCast ℝ (2 * n),
    leadingCoeff_U_natCast ℝ (2 * n), hzero] at hv
  simpa using hv

lemma cos_product_formula (n : ℕ) :
    (∏ k ∈ Finset.range n,
      4 * Real.cos (Real.pi * ((k + 1 : ℕ) : ℝ) / (2 * n + 1)) ^ 2) = 1 := by
  by_cases hn : n = 0
  · simp [hn]
  have hv := vieta_U_even n
  rw [roots_prod_eq_full, full_prod_eq] at hv
  set A := ∏ k ∈ Finset.range n, cterm n k
  have hsign : ((-1 : ℝ) ^ n) ≠ 0 := by simp
  have hrw : 2 ^ (2 * n) * ((-1 : ℝ) ^ n * A ^ 2) =
      (-1 : ℝ) ^ n * (2 ^ (2 * n) * A ^ 2) := by ring
  rw [hrw] at hv
  have hv1 : (-1 : ℝ) ^ n * 1 = (-1 : ℝ) ^ n * (2 ^ (2 * n) * A ^ 2) := by
    simpa using hv
  have hmain : 2 ^ (2 * n) * A ^ 2 = 1 :=
    (mul_left_cancel₀ hsign hv1).symm
  calc
    (∏ k ∈ Finset.range n,
        4 * Real.cos (Real.pi * ((k + 1 : ℕ) : ℝ) / (2 * n + 1)) ^ 2)
        = (∏ k ∈ Finset.range n, 4 * cterm n k ^ 2) := by
          apply Finset.prod_congr rfl
          intro k hk
          rfl
    _ = 4 ^ n * A ^ 2 := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, Finset.prod_pow]
    _ = 2 ^ (2 * n) * A ^ 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
    _ = 1 := hmain

theorem test_main : ∀ n : ℕ, OMA.S_mo_258536.K 1 n = 1 := by
  intro n
  rw [K_one_range_eq]
  exact cos_product_formula n

end Test258

theorem OMA.solution : type_of% @OMA.S_mo_258536.main := Test258.test_main
