import OMAReductions.R_CollatzConjecture_collatz_conjecture_R4_H1_R2
import Mathlib

/-!
Let `K = log₂ X`, so `2 ^ K ≤ X < 2 ^ (K + 1)`.

* Halving: every even element `2 k` of `S` below `2 ^ L` comes from the element `k` of `S`, so
  the even part of the reciprocal sum of `S ∩ [1, 2 ^ L)` is at most half of the whole sum.
  Hence that sum is at most twice the sum over its odd elements.
* On the dyadic block `[2 ^ j, 2 ^ (j + 1))` every reciprocal is at most `1 / 2 ^ j`, so the odd
  part is at most `∑ j ≤ K, |odd S ∩ block j| / 2 ^ j`, which the hypothesis (with `8 d`) bounds
  by `(K + 1) / (8 d)`.
* Each block has `2 ^ j` terms of size at least `1 / 2 ^ (j + 1)`, so the full reciprocal sum up
  to `X` is at least `(K + 1) / 2`.
-/

namespace OMA.P_CollatzConjecture_collatz_conjecture_R4_H1_R2_H1

open Finset

lemma card_block (j : ℕ) : (Ico (2 ^ j : ℕ) (2 ^ (j + 1))).card = 2 ^ j := by
  rw [Nat.card_Ico, pow_succ]
  omega

lemma pow_le_succ (j : ℕ) : 2 ^ j ≤ 2 ^ (j + 1) :=
  Nat.pow_le_pow_right (by norm_num) (by omega)

lemma block_lower (j : ℕ) :
    (1 : ℚ) / 2 ≤ ∑ n ∈ Ico (2 ^ j : ℕ) (2 ^ (j + 1)), (1 : ℚ) / (n : ℚ) := by
  have h : ∀ n ∈ Ico (2 ^ j : ℕ) (2 ^ (j + 1)), (1 : ℚ) / 2 ^ (j + 1) ≤ (1 : ℚ) / (n : ℚ) := by
    intro n hn
    rw [mem_Ico] at hn
    have h0 : 0 < 2 ^ j := by positivity
    have hpos : (0 : ℚ) < n := by exact_mod_cast (show 0 < n by omega)
    apply one_div_le_one_div_of_le hpos
    exact_mod_cast hn.2.le
  have := Finset.card_nsmul_le_sum _ _ _ h
  rw [card_block, nsmul_eq_mul] at this
  refine le_trans (le_of_eq ?_) this
  push_cast
  rw [pow_succ]
  have h2 : (2 : ℚ) ^ j ≠ 0 := by positivity
  field_simp

lemma harmonic_lower (K : ℕ) :
    ((K : ℚ) + 2) / 2 ≤ ∑ n ∈ Ico (1 : ℕ) (2 ^ (K + 1)), (1 : ℚ) / (n : ℚ) := by
  induction K with
  | zero =>
    rw [show Ico (1 : ℕ) (2 ^ (0 + 1)) = {1} from by decide]
    norm_num
  | succ K ih =>
    rw [← Finset.sum_Ico_consecutive _ (Nat.one_le_two_pow) (pow_le_succ (K + 1))]
    have := block_lower (K + 1)
    push_cast
    linarith

lemma filtered_upper (P : ℕ → Prop) [DecidablePred P] (K : ℕ) :
    ∑ n ∈ (Ico (1 : ℕ) (2 ^ K)).filter P, (1 : ℚ) / (n : ℚ) ≤
      ∑ j ∈ range K, (((Ico (2 ^ j : ℕ) (2 ^ (j + 1))).filter P).card : ℚ) / 2 ^ j := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ← Finset.Ico_union_Ico_eq_Ico (Nat.one_le_two_pow) (pow_le_succ K),
      Finset.filter_union, Finset.sum_union (Finset.disjoint_filter_filter
        (Finset.Ico_disjoint_Ico_consecutive _ _ _))]
    have hb : ∑ n ∈ (Ico (2 ^ K : ℕ) (2 ^ (K + 1))).filter P, (1 : ℚ) / (n : ℚ) ≤
        (((Ico (2 ^ K : ℕ) (2 ^ (K + 1))).filter P).card : ℚ) / 2 ^ K := by
      have h : ∀ n ∈ (Ico (2 ^ K : ℕ) (2 ^ (K + 1))).filter P, (1 : ℚ) / (n : ℚ) ≤ 1 / 2 ^ K := by
        intro n hn
        rw [mem_filter, mem_Ico] at hn
        apply one_div_le_one_div_of_le (by positivity)
        exact_mod_cast hn.1.1
      have := Finset.sum_le_card_nsmul _ _ _ h
      rw [nsmul_eq_mul] at this
      calc _ ≤ _ := this
        _ = _ := by ring
    linarith

lemma halving_bound (S : ℕ → Prop) [DecidablePred S] (hS : ∀ n : ℕ, 1 ≤ n → S (2 * n) → S n)
    (L : ℕ) :
    ∑ n ∈ (Ico (1 : ℕ) (2 ^ L)).filter S, (1 : ℚ) / (n : ℚ) ≤
      2 * ∑ n ∈ (Ico (1 : ℕ) (2 ^ L)).filter (fun m => Odd m ∧ S m), (1 : ℚ) / (n : ℚ) := by
  set A := (Ico (1 : ℕ) (2 ^ L)).filter S with hA
  have hsplit := Finset.sum_filter_add_sum_filter_not A (fun m => Odd m) (fun n => (1 : ℚ) / n)
  have hodd : A.filter (fun m => Odd m) = (Ico (1 : ℕ) (2 ^ L)).filter (fun m => Odd m ∧ S m) := by
    ext n
    simp only [hA, Finset.mem_filter]
    tauto
  have hsub : A.filter (fun m => ¬ Odd m) ⊆ A.image (fun n : ℕ => 2 * n) := by
    intro n hn
    simp only [hA, Finset.mem_filter, Finset.mem_Ico, Finset.mem_image] at hn ⊢
    obtain ⟨⟨⟨h1, h2⟩, hSn⟩, hev⟩ := hn
    rw [Nat.not_odd_iff_even] at hev
    obtain ⟨k, rfl⟩ := hev
    refine ⟨k, ⟨⟨by omega, by omega⟩, hS k (by omega) (by rw [two_mul]; exact hSn)⟩, by ring⟩
  have heven : ∑ n ∈ A.filter (fun m => ¬ Odd m), (1 : ℚ) / n ≤
      (1 / 2) * ∑ n ∈ A, (1 : ℚ) / n := by
    calc ∑ n ∈ A.filter (fun m => ¬ Odd m), (1 : ℚ) / n
        ≤ ∑ n ∈ A.image (fun n : ℕ => 2 * n), (1 : ℚ) / (n : ℚ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => by positivity)
      _ = ∑ n ∈ A, (1 : ℚ) / (↑(2 * n) : ℚ) := by
          rw [Finset.sum_image]
          intro x _ y _ h
          exact Nat.eq_of_mul_eq_mul_left (by norm_num) h
      _ = (1 / 2) * ∑ n ∈ A, (1 : ℚ) / n := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro n _
          push_cast
          ring
  rw [← hodd]
  linarith [hsplit, heven]

end OMA.P_CollatzConjecture_collatz_conjecture_R4_H1_R2_H1

open Classical OMA.P_CollatzConjecture_collatz_conjecture_R4_H1_R2_H1 in
theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R4_H1_R2.H1 := by
  intro S hS hdens d hd
  obtain ⟨K₀, hK₀⟩ := hdens (8 * d) (by omega)
  refine ⟨2 ^ (K₀ + 1), fun X hX => ?_⟩
  have hX0 : X ≠ 0 := by
    have := Nat.one_le_two_pow (n := K₀ + 1)
    omega
  have hlow : 2 ^ Nat.log 2 X ≤ X := Nat.pow_log_le_self 2 hX0
  have hhigh : X < 2 ^ (Nat.log 2 X + 1) := Nat.lt_pow_succ_log_self (by norm_num) X
  have hKge : K₀ + 1 ≤ Nat.log 2 X := Nat.le_log_of_pow_le (by norm_num) hX
  obtain ⟨K', hK'⟩ : ∃ K', Nat.log 2 X = K' + 1 := ⟨Nat.log 2 X - 1, by omega⟩
  have hB := harmonic_lower K'
  have hH : ((K' : ℚ) + 2) / 2 ≤ ∑ n ∈ Finset.Ico 1 X, (1 : ℚ) / n := by
    refine hB.trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Ico_subset_Ico le_rfl (hK' ▸ hlow)) ?_)
    intro i _ _
    positivity
  have h1 : ∑ n ∈ (Finset.Ico 2 X).filter S, (1 : ℚ) / n ≤
      ∑ n ∈ (Finset.Ico 1 (2 ^ (Nat.log 2 X + 1))).filter S, (1 : ℚ) / n := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · exact Finset.filter_subset_filter _ (Finset.Ico_subset_Ico (by norm_num) hhigh.le)
    · intro i _ _
      positivity
  have h2 := halving_bound S hS (Nat.log 2 X + 1)
  have h3 := filtered_upper (fun m => Odd m ∧ S m) (Nat.log 2 X + 1)
  have h4 := hK₀ (Nat.log 2 X + 1) (by omega)
  have hd' : (0 : ℚ) < d := by exact_mod_cast hd
  have hFS : ∑ n ∈ (Finset.Ico 2 X).filter S, (1 : ℚ) / n ≤
      2 * ∑ j ∈ Finset.range (Nat.log 2 X + 1),
        (((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (fun m => Odd m ∧ S m)).card : ℚ) /
          (2 ^ j : ℚ) := by
    linarith [h1, h2, h3]
  have h5 := mul_le_mul_of_nonneg_left hFS hd'.le
  have hKq : ((Nat.log 2 X : ℕ) : ℚ) = (K' : ℚ) + 1 := by exact_mod_cast hK'
  push_cast at h4
  have hK'0 : (0 : ℚ) ≤ K' := by positivity
  linarith [h4, h5, hH, hKq]
