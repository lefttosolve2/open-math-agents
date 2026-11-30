import OMAStatements.S_arxiv_2005_07581
import Mathlib

-- Problem: arXiv 2005.07581, Lemma DirichletSumLemma (Abel summation bound)
-- Credit: @yhay81
-- Proof: by induction on the right end point, |sum a_k b_k - a_{K2} B_{K2}| <= C (a_{K1} - a_{K2})
-- with B the partial sums of b (summation by parts); add |a_{K2} B_{K2}| <= C a_{K2}. The
-- nondecreasing case is the mirror image, by downward induction on the left end point.

namespace OMA.PArxiv2005_07581

open Finset

theorem dec_aux (a : ℤ → ℝ) (b : ℤ → ℂ) (C : ℝ) (K1 R : ℤ)
    (ha : ∀ k, K1 ≤ k → k + 1 ≤ R → a (k + 1) ≤ a k)
    (hb : ∀ n, K1 ≤ n → n ≤ R → ‖∑ k ∈ Icc K1 n, b k‖ ≤ C) :
    ∀ K2, K1 ≤ K2 → K2 ≤ R →
      ‖∑ k ∈ Icc K1 K2, (a k : ℂ) * b k - (a K2 : ℂ) * ∑ k ∈ Icc K1 K2, b k‖ ≤
        C * (a K1 - a K2) := by
  intro K2 h12
  induction K2, h12 using Int.leInduction with
  | base => intro _; simp
  | succ n hn ih =>
    intro hR
    have ih' := ih (by omega)
    rw [← insert_Icc_right_eq_Icc_add_one (by omega), sum_insert (by simp),
      sum_insert (by simp)]
    have e : (a (n + 1) : ℂ) * b (n + 1) + ∑ k ∈ Icc K1 n, (a k : ℂ) * b k -
        (a (n + 1) : ℂ) * (b (n + 1) + ∑ k ∈ Icc K1 n, b k) =
        (∑ k ∈ Icc K1 n, (a k : ℂ) * b k - (a n : ℂ) * ∑ k ∈ Icc K1 n, b k) +
          ((a n - a (n + 1) : ℝ) : ℂ) * ∑ k ∈ Icc K1 n, b k := by push_cast; ring
    rw [e]
    have hd : 0 ≤ a n - a (n + 1) := by linarith [ha n hn hR]
    calc _ ≤ ‖∑ k ∈ Icc K1 n, (a k : ℂ) * b k - (a n : ℂ) * ∑ k ∈ Icc K1 n, b k‖ +
          ‖((a n - a (n + 1) : ℝ) : ℂ) * ∑ k ∈ Icc K1 n, b k‖ := norm_add_le _ _
      _ ≤ C * (a K1 - a n) + (a n - a (n + 1)) * C := by
          gcongr
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hd]
          exact mul_le_mul_of_nonneg_left (hb n hn (by omega)) hd
      _ = C * (a K1 - a (n + 1)) := by ring

theorem inc_aux (a : ℤ → ℝ) (b : ℤ → ℂ) (C : ℝ) (L K2 : ℤ)
    (ha : ∀ k, L ≤ k → k + 1 ≤ K2 → a k ≤ a (k + 1))
    (hb : ∀ m, L ≤ m → m ≤ K2 → ‖∑ k ∈ Icc m K2, b k‖ ≤ C) :
    ∀ K1, K1 ≤ K2 → L ≤ K1 →
      ‖∑ k ∈ Icc K1 K2, (a k : ℂ) * b k - (a K1 : ℂ) * ∑ k ∈ Icc K1 K2, b k‖ ≤
        C * (a K2 - a K1) := by
  intro K1 h12
  induction K1, h12 using Int.leInductionDown with
  | base => intro _; simp
  | pred n hn ih =>
    intro hL
    have ih' := ih (by omega)
    rw [← insert_Icc_left_eq_Icc_sub_one (by omega), sum_insert (by simp),
      sum_insert (by simp)]
    have e : (a (n - 1) : ℂ) * b (n - 1) + ∑ k ∈ Icc n K2, (a k : ℂ) * b k -
        (a (n - 1) : ℂ) * (b (n - 1) + ∑ k ∈ Icc n K2, b k) =
        (∑ k ∈ Icc n K2, (a k : ℂ) * b k - (a n : ℂ) * ∑ k ∈ Icc n K2, b k) +
          ((a n - a (n - 1) : ℝ) : ℂ) * ∑ k ∈ Icc n K2, b k := by push_cast; ring
    rw [e]
    have hd : 0 ≤ a n - a (n - 1) := by
      have := ha (n - 1) hL (by omega); simp at this; linarith
    calc _ ≤ ‖∑ k ∈ Icc n K2, (a k : ℂ) * b k - (a n : ℂ) * ∑ k ∈ Icc n K2, b k‖ +
          ‖((a n - a (n - 1) : ℝ) : ℂ) * ∑ k ∈ Icc n K2, b k‖ := norm_add_le _ _
      _ ≤ C * (a K2 - a n) + (a n - a (n - 1)) * C := by
          gcongr
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hd]
          exact mul_le_mul_of_nonneg_left (hb n (by omega) hn) hd
      _ = C * (a K2 - a (n - 1)) := by ring

end OMA.PArxiv2005_07581

open Finset OMA.PArxiv2005_07581 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2005_07581.main := by
  intro a b C L R hpos hb
  constructor
  · intro ha K1 K2 h1 h12 h2
    have key := dec_aux a b C K1 K2 (fun k hk hk' => ha k (by omega) (by omega))
      (fun n hn hn' => hb K1 n h1 hn (by omega)) K2 h12 le_rfl
    have hB := hb K1 K2 h1 h12 h2
    have hp := hpos K2 (by omega) h2
    calc ‖∑ k ∈ Icc K1 K2, (a k : ℂ) * b k‖
        ≤ ‖∑ k ∈ Icc K1 K2, (a k : ℂ) * b k - (a K2 : ℂ) * ∑ k ∈ Icc K1 K2, b k‖ +
          ‖(a K2 : ℂ) * ∑ k ∈ Icc K1 K2, b k‖ := norm_le_norm_sub_add _ _
      _ ≤ C * (a K1 - a K2) + a K2 * C := by
          gcongr
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp]
          exact mul_le_mul_of_nonneg_left hB hp
      _ = C * a K1 := by ring
  · intro ha K1 K2 h1 h12 h2
    have key := inc_aux a b C K1 K2 (fun k hk hk' => ha k (by omega) (by omega))
      (fun m hm hm' => hb m K2 (by omega) hm' h2) K1 h12 le_rfl
    have hB := hb K1 K2 h1 h12 h2
    have hp := hpos K1 h1 (by omega)
    calc ‖∑ k ∈ Icc K1 K2, (a k : ℂ) * b k‖
        ≤ ‖∑ k ∈ Icc K1 K2, (a k : ℂ) * b k - (a K1 : ℂ) * ∑ k ∈ Icc K1 K2, b k‖ +
          ‖(a K1 : ℂ) * ∑ k ∈ Icc K1 K2, b k‖ := norm_le_norm_sub_add _ _
      _ ≤ C * (a K2 - a K1) + a K1 * C := by
          gcongr
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp]
          exact mul_le_mul_of_nonneg_left hB hp
      _ = C * a K2 := by ring
