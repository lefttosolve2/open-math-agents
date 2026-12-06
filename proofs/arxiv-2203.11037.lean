import OMAStatements.S_arxiv_2203_11037
import Mathlib

open OMA.S_arxiv_2203_11037

private lemma octant_pos (w Z : ℕ → ℕ → ℝ)
    (hw : ∀ i j, 0 < w i j)
    (hZ11 : 0 < Z 1 1)
    (hZ0 : ∀ n m, ¬ (1 ≤ m ∧ m ≤ n) → Z n m = 0)
    (hrec : ∀ n m, 1 ≤ m → m ≤ n → (n, m) ≠ (1, 1) →
      Z n m = w n m * (Z (n - 1) m + Z n (m - 1))) :
    ∀ n m, 1 ≤ m → m ≤ n → 0 < Z n m := by
  intro n
  induction n with
  | zero =>
    intro m hm1 hm0
    omega
  | succ k ihk =>
    intro m
    induction m with
    | zero =>
      intro hm1 _
      omega
    | succ j ihj =>
      intro _ hjk
      by_cases hkj : k = 0 ∧ j = 0
      · rcases hkj with ⟨rfl, rfl⟩
        exact hZ11
      · have hne : (k + 1, j + 1) ≠ (1, 1) := by
          intro heq
          have h1 : k + 1 = 1 := congrArg Prod.fst heq
          have h2 : j + 1 = 1 := congrArg Prod.snd heq
          exact hkj ⟨by omega, by omega⟩
        rw [hrec (k + 1) (j + 1) (by omega) hjk hne]
        simp only [Nat.add_sub_cancel]
        have hA : 0 ≤ Z k (j + 1) := by
          by_cases h : j + 1 ≤ k
          · exact le_of_lt (ihk (j + 1) (by omega) h)
          · rw [hZ0 k (j + 1) (by omega)]
        have hB : 0 ≤ Z (k + 1) j := by
          by_cases h : 1 ≤ j
          · exact le_of_lt (ihj h (by omega))
          · rw [hZ0 (k + 1) j (by omega)]
        have hsum : 0 < Z k (j + 1) + Z (k + 1) j := by
          by_cases hj : j = 0
          · subst hj
            have hk : 1 ≤ k := by omega
            have hA' : 0 < Z k 1 := ihk 1 (by omega) hk
            linarith
          · have hB' : 0 < Z (k + 1) j := ihj (by omega) (by omega)
            linarith
        exact mul_pos (hw (k + 1) (j + 1)) hsum

private lemma row1_formula (w Z : ℕ → ℕ → ℝ)
    (hZ0 : ∀ n m, ¬ (1 ≤ m ∧ m ≤ n) → Z n m = 0)
    (hrec : ∀ n m, 1 ≤ m → m ≤ n → (n, m) ≠ (1, 1) →
      Z n m = w n m * (Z (n - 1) m + Z n (m - 1))) :
    ∀ k : ℕ, Z (2 + k) 1 = Z 2 1 * ∏ i ∈ Finset.Icc 3 (k + 2), w i 1 := by
  intro k
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have hne : (2 + (k + 1), 1) ≠ (1, 1) := by
      intro heq
      have h1 : 2 + (k + 1) = 1 := congrArg Prod.fst heq
      omega
    rw [hrec (2 + (k + 1)) 1 (by omega) (by omega) hne]
    have h0 : Z (2 + (k + 1)) 0 = 0 := hZ0 (2 + (k + 1)) 0 (by omega)
    have hsub1 : 2 + (k + 1) - 1 = 2 + k := by omega
    rw [hsub1, show (1 - 1 : ℕ) = 0 by omega, h0, add_zero, ih]
    have hIcc : k + 1 + 2 = (k + 2) + 1 := by omega
    rw [hIcc, Finset.prod_Icc_succ_top (by omega : 3 ≤ (k + 2) + 1)]
    have heq : 2 + (k + 1) = k + 2 + 1 := by omega
    rw [heq]
    ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2203_11037.main := by
  intro w Z hw hZ11 hZ0 hrec
  have hpos : ∀ n m, 1 ≤ m → m ≤ n → 0 < Z n m :=
    octant_pos w Z hw hZ11 hZ0 hrec
  refine ⟨hpos, ?_, ?_⟩
  · intro n m hm2 hmn
    have hne : (n, m) ≠ (1, 1) := by
      intro heq
      have h2 : m = 1 := congrArg Prod.snd heq
      omega
    have hZnm := hrec n m (by omega) (by omega) hne
    have h1 : Z (n - 1) m ≠ 0 := ne_of_gt (hpos (n - 1) m (by omega) (by omega))
    have h2 : Z n (m - 1) ≠ 0 := ne_of_gt (hpos n (m - 1) (by omega) (by omega))
    have h3 : Z (n - 1) (m - 1) ≠ 0 := ne_of_gt (hpos (n - 1) (m - 1) (by omega) (by omega))
    unfold U V
    rw [hZnm]
    constructor
    · field_simp
    · field_simp
      ring
  · have hZ22_eq : Z 2 2 = w 2 2 * Z 2 1 := by
      have hne : (2, 2) ≠ (1, 1) := by decide
      rw [hrec 2 2 (by omega) (by omega) hne]
      have h12 : Z 1 2 = 0 := hZ0 1 2 (by omega)
      simp [h12]
    have hZ22_ne : Z 2 2 ≠ 0 := ne_of_gt (hpos 2 2 (by omega) (by omega))
    have hZ21_ne : Z 2 1 ≠ 0 := ne_of_gt (hpos 2 1 (by omega) (by omega))
    have hw22_ne : w 2 2 ≠ 0 := ne_of_gt (hw 2 2)
    intro k
    induction k with
    | zero =>
      simp [div_self hZ22_ne, hw22_ne]
    | succ k ih =>
      have hne : (2 + (k + 1), 2) ≠ (1, 1) := by
        intro heq
        have h1 : 2 + (k + 1) = 1 := congrArg Prod.fst heq
        omega
      rw [hrec (2 + (k + 1)) 2 (by omega) (by omega) hne]
      have hsub : 2 + (k + 1) - 1 = 2 + k := by omega
      rw [hsub, show (2 - 1 : ℕ) = 1 by omega]
      rw [mul_add, add_div, mul_div_assoc, mul_div_assoc, ih]
      have hrow1 : Z (2 + (k + 1)) 1 / Z 2 2 =
          1 / w 2 2 * ∏ i ∈ Finset.Icc 3 (k + 1 + 2), w i 1 := by
        rw [row1_formula w Z hZ0 hrec (k + 1), hZ22_eq]
        field_simp
      rw [hrow1]
      have hIcc : k + 1 + 2 = (k + 2) + 1 := by omega
      rw [hIcc, Finset.sum_Icc_succ_top (by omega : 2 ≤ (k + 2) + 1)]
      have heq_idx : 2 + (k + 1) = k + 2 + 1 := by omega
      rw [heq_idx]
      rw [mul_add]
      congr 1
      · rw [← mul_assoc, mul_comm (w (k + 2 + 1) 2) (1 / w 2 2), mul_assoc,
          Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl ?_
        intro l hl
        have hl_le : l ≤ k + 2 := (Finset.mem_Icc.mp hl).2
        rw [Finset.prod_Icc_succ_top (by omega : l ≤ k + 2 + 1)]
        ring
      · rw [Finset.Icc_self, Finset.prod_singleton]
        ring
