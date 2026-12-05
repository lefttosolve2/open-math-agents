import OMAReductions.R_CollatzConjecture_collatz_conjecture_R4_H2_R2
import Mathlib

/-!
Split `[1, 2 ^ K)` into the dyadic blocks `[2 ^ j, 2 ^ (j + 1))`.

* On a block every reciprocal is at most `1 / 2 ^ j`, so the reciprocal sum over `S` is at most
  `∑ j < K, |S ∩ block j| / 2 ^ j`, which the hypothesis bounds by `K / (2 * d)`.
* On a block every reciprocal is at least `1 / 2 ^ (j + 1)` and there are `2 ^ j` terms, so each
  block contributes at least `1 / 2`; the first block `{1}` contributes `1`. Hence the full sum
  is at least `(K + 1) / 2 > K / 2`.
-/

namespace OMA.P_CollatzConjecture_collatz_conjecture_R4_H2_R2_H1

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

lemma filtered_upper (S : ℕ → Prop) [DecidablePred S] (K : ℕ) :
    ∑ n ∈ (Ico (1 : ℕ) (2 ^ K)).filter S, (1 : ℚ) / (n : ℚ) ≤
      ∑ j ∈ range K, (((Ico (2 ^ j : ℕ) (2 ^ (j + 1))).filter S).card : ℚ) / 2 ^ j := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ← Finset.Ico_union_Ico_eq_Ico (Nat.one_le_two_pow) (pow_le_succ K),
      Finset.filter_union, Finset.sum_union (Finset.disjoint_filter_filter
        (Finset.Ico_disjoint_Ico_consecutive _ _ _))]
    have hb : ∑ n ∈ (Ico (2 ^ K : ℕ) (2 ^ (K + 1))).filter S, (1 : ℚ) / (n : ℚ) ≤
        (((Ico (2 ^ K : ℕ) (2 ^ (K + 1))).filter S).card : ℚ) / 2 ^ K := by
      have h : ∀ n ∈ (Ico (2 ^ K : ℕ) (2 ^ (K + 1))).filter S, (1 : ℚ) / (n : ℚ) ≤ 1 / 2 ^ K := by
        intro n hn
        rw [mem_filter, mem_Ico] at hn
        apply one_div_le_one_div_of_le (by positivity)
        exact_mod_cast hn.1.1
      have := Finset.sum_le_card_nsmul _ _ _ h
      rw [nsmul_eq_mul] at this
      calc _ ≤ _ := this
        _ = _ := by ring
    linarith

end OMA.P_CollatzConjecture_collatz_conjecture_R4_H2_R2_H1

open OMA.P_CollatzConjecture_collatz_conjecture_R4_H2_R2_H1 in
theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R4_H2_R2.H1 := by
  intro S d K hd hK hsum
  have hA := @filtered_upper S (fun _ => Classical.propDecidable _) K
  obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
  have hB := harmonic_lower K'
  have hd' : (0 : ℚ) < d := by exact_mod_cast hd
  have hC := mul_le_mul_of_nonneg_left hA hd'.le
  push_cast at hsum hC hB ⊢
  linarith [hsum, hC, hB]
