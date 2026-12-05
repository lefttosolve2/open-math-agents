import OMAStatements.S_arxiv_2005_07581
import Mathlib

theorem OMA.aux1 (a : ℤ → ℝ) (b : ℤ → ℂ) (C : ℝ) (L R : ℤ)
    (hb : ∀ m n, L ≤ m → m ≤ n → n ≤ R → ‖∑ k ∈ Finset.Icc m n, b k‖ ≤ C)
    (hmono : ∀ k, L ≤ k → k + 1 ≤ R → a (k + 1) ≤ a k) (K1 : ℤ) (hK1 : L ≤ K1) :
    ∀ K2, K1 ≤ K2 → K2 ≤ R →
      ‖∑ k ∈ Finset.Icc K1 K2, (a k : ℂ) * b k -
        (a K2 : ℂ) * ∑ k ∈ Finset.Icc K1 K2, b k‖ ≤ C * (a K1 - a K2) := by
  intro K2 hK
  induction K2, hK using Int.leInduction with
  | base => intro _; simp
  | succ K2 hK ih =>
    intro hR
    have ih' := ih (by linarith)
    have hB := hb K1 K2 hK1 hK (by linarith)
    have hm := hmono K2 (by linarith) hR
    rw [← Finset.insert_Icc_right_eq_Icc_add_one (by linarith),
      Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    have key : (a (K2 + 1) : ℂ) * b (K2 + 1) + ∑ k ∈ Finset.Icc K1 K2, (a k : ℂ) * b k -
        (a (K2 + 1) : ℂ) * (b (K2 + 1) + ∑ k ∈ Finset.Icc K1 K2, b k) =
        (∑ k ∈ Finset.Icc K1 K2, (a k : ℂ) * b k -
          (a K2 : ℂ) * ∑ k ∈ Finset.Icc K1 K2, b k) +
        ((a K2 - a (K2 + 1) : ℝ) : ℂ) * ∑ k ∈ Finset.Icc K1 K2, b k := by
      push_cast
      ring
    have h2 : ‖((a K2 - a (K2 + 1) : ℝ) : ℂ) * ∑ k ∈ Finset.Icc K1 K2, b k‖ ≤
        (a K2 - a (K2 + 1)) * C := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      exact mul_le_mul_of_nonneg_left hB (by linarith)
    rw [key]
    calc _ ≤ _ := norm_add_le _ _
      _ ≤ C * (a K1 - a K2) + (a K2 - a (K2 + 1)) * C := add_le_add ih' h2
      _ = C * (a K1 - a (K2 + 1)) := by ring

theorem OMA.aux2 (a : ℤ → ℝ) (b : ℤ → ℂ) (C : ℝ) (L R : ℤ)
    (hb : ∀ m n, L ≤ m → m ≤ n → n ≤ R → ‖∑ k ∈ Finset.Icc m n, b k‖ ≤ C)
    (hmono : ∀ k, L ≤ k → k + 1 ≤ R → a k ≤ a (k + 1)) (K2 : ℤ) (hK2 : K2 ≤ R) :
    ∀ K1, K1 ≤ K2 → L ≤ K1 →
      ‖∑ k ∈ Finset.Icc K1 K2, (a k : ℂ) * b k -
        (a K1 : ℂ) * ∑ k ∈ Finset.Icc K1 K2, b k‖ ≤ C * (a K2 - a K1) := by
  intro K1 hK
  induction K1, hK using Int.leInductionDown with
  | base => intro _; simp
  | pred K1 hK ih =>
    intro hL
    have ih' := ih (by linarith)
    have hB := hb K1 K2 (by linarith) hK hK2
    have hm := hmono (K1 - 1) hL (by linarith)
    rw [sub_add_cancel] at hm
    rw [← Finset.insert_Icc_left_eq_Icc_sub_one (by linarith),
      Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    have key : (a (K1 - 1) : ℂ) * b (K1 - 1) + ∑ k ∈ Finset.Icc K1 K2, (a k : ℂ) * b k -
        (a (K1 - 1) : ℂ) * (b (K1 - 1) + ∑ k ∈ Finset.Icc K1 K2, b k) =
        (∑ k ∈ Finset.Icc K1 K2, (a k : ℂ) * b k -
          (a K1 : ℂ) * ∑ k ∈ Finset.Icc K1 K2, b k) +
        ((a K1 - a (K1 - 1) : ℝ) : ℂ) * ∑ k ∈ Finset.Icc K1 K2, b k := by
      push_cast
      ring
    have h2 : ‖((a K1 - a (K1 - 1) : ℝ) : ℂ) * ∑ k ∈ Finset.Icc K1 K2, b k‖ ≤
        (a K1 - a (K1 - 1)) * C := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      exact mul_le_mul_of_nonneg_left hB (by linarith)
    rw [key]
    calc _ ≤ _ := norm_add_le _ _
      _ ≤ C * (a K2 - a K1) + (a K1 - a (K1 - 1)) * C := add_le_add ih' h2
      _ = C * (a K2 - a (K1 - 1)) := by ring

theorem OMA.aux3 (S B : ℂ) (x y C : ℝ) (hx : 0 ≤ x) (hB : ‖B‖ ≤ C)
    (h : ‖S - (x : ℂ) * B‖ ≤ C * (y - x)) : ‖S‖ ≤ C * y := by
  have h2 : ‖(x : ℂ) * B‖ ≤ x * C := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx]
    exact mul_le_mul_of_nonneg_left hB hx
  have h3 : S = (S - (x : ℂ) * B) + (x : ℂ) * B := by ring
  calc ‖S‖ = ‖(S - (x : ℂ) * B) + (x : ℂ) * B‖ := by rw [← h3]
    _ ≤ ‖S - (x : ℂ) * B‖ + ‖(x : ℂ) * B‖ := norm_add_le _ _
    _ ≤ C * (y - x) + x * C := add_le_add h h2
    _ = C * y := by ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2005_07581.main := by
  intro a b C L R ha hb
  constructor
  · intro hmono K1 K2 h1 h12 h2
    exact OMA.aux3 _ _ _ _ _ (ha K2 (by linarith) h2) (hb K1 K2 h1 h12 h2)
      (OMA.aux1 a b C L R hb hmono K1 h1 K2 h12 h2)
  · intro hmono K1 K2 h1 h12 h2
    exact OMA.aux3 _ _ _ _ _ (ha K1 h1 (by linarith)) (hb K1 K2 h1 h12 h2)
      (OMA.aux2 a b C L R hb hmono K2 h2 K1 h12 h1)
