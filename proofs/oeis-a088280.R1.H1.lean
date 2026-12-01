import OMAReductions.R_oeis_a088280_R1
import Mathlib

namespace A088280H1

lemma pow_bound : ∀ k : ℕ, 1 ≤ k → 2 * (k + 1) ≤ 10 ^ k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have : 1 ≤ 10 ^ k := Nat.one_le_pow _ _ (by norm_num)
    rw [pow_succ]; omega

lemma two_len (n : ℕ) (hn : 2 ≤ n) : 2 * (Nat.digits 10 n).length ≤ n := by
  rw [Nat.length_digits 10 n (by norm_num) (by omega)]
  have h1 := Nat.pow_log_le_self 10 (show n ≠ 0 by omega)
  rcases Nat.eq_zero_or_pos (Nat.log 10 n) with h | h
  · rw [h]; omega
  · have := pow_bound _ h; omega

lemma mem (n : ℕ) (hn : 2 ≤ n) :
    let D := Nat.digits 10 n
    let W := D.reverse ++ List.replicate (n - 2 * D.length) 0 ++ D
    Nat.digits 10 (Nat.ofDigits 10 W) = W := by
  intro D W
  have hD : D ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (by omega)
  apply Nat.digits_ofDigits 10 (by norm_num)
  · intro l hl
    simp only [W, List.mem_append, List.mem_reverse, List.mem_replicate] at hl
    rcases hl with (hl | hl) | hl
    · exact Nat.digits_lt_base (by norm_num) hl
    · omega
    · exact Nat.digits_lt_base (by norm_num) hl
  · intro h
    have := Nat.getLast_digit_ne_zero 10 (show n ≠ 0 by omega)
    simpa [W, List.getLast_append, hD] using this

lemma val (n : ℕ) (hn : 2 ≤ n) :
    let D := Nat.digits 10 n
    let W := D.reverse ++ List.replicate (n - 2 * D.length) 0 ++ D
    Nat.ofDigits 10 W = n * 10 ^ (n - D.length) + Nat.ofDigits 10 D.reverse := by
  intro D W
  have h2 := two_len n hn
  simp only [W, Nat.ofDigits_append, Nat.ofDigits_replicate_zero, List.length_append,
    List.length_reverse, List.length_replicate, Nat.ofDigits_digits, D]
  have : n - (Nat.digits 10 n).length = (Nat.digits 10 n).length +
      (n - 2 * (Nat.digits 10 n).length) := by omega
  rw [this, pow_add]
  ring

lemma minimal (n : ℕ) (hn : 2 ≤ n) (m : ℕ)
    (h1 : (Nat.digits 10 m).length = n)
    (h2 : (Nat.digits 10 m).reverse.take (Nat.digits 10 n).length = (Nat.digits 10 n).reverse)
    (h3 : (Nat.digits 10 m).reverse = Nat.digits 10 m) :
    n * 10 ^ (n - (Nat.digits 10 n).length) + Nat.ofDigits 10 (Nat.digits 10 n).reverse ≤ m := by
  have hL := two_len n hn
  set D := Nat.digits 10 n with hDdef
  set M := Nat.digits 10 m with hM
  set L := D.length
  have hdrop : M.drop (n - L) = D := by
    have := h2
    rw [List.take_reverse, h1] at this
    have := congrArg List.reverse this
    simpa using this
  have htake : M.take L = D.reverse := by
    rw [← h2, h3]
  have hm : m = Nat.ofDigits 10 (M.take (n - L)) + 10 ^ (n - L) * n := by
    conv_lhs => rw [← Nat.ofDigits_digits 10 m, ← hM, ← List.take_append_drop (n - L) M]
    rw [Nat.ofDigits_append, hdrop, hDdef, Nat.ofDigits_digits, List.length_take, h1,
      min_eq_left (by omega)]
  have ht2 : (M.take (n - L)).take L = D.reverse := by
    rw [List.take_take, min_eq_left (by omega), htake]
  have hge : Nat.ofDigits 10 D.reverse ≤ Nat.ofDigits 10 (M.take (n - L)) := by
    conv_rhs => rw [← List.take_append_drop L (M.take (n - L)), ht2]
    rw [Nat.ofDigits_append]
    omega
  rw [hm]
  nlinarith

end A088280H1

theorem OMA.solution : OMA.R_oeis_a088280_R1.H1 := by
  intro n hn
  set v := n * 10 ^ (n - (Nat.digits 10 n).length) + Nat.ofDigits 10 (Nat.digits 10 n).reverse
  have hW := A088280H1.mem n hn
  have hval := A088280H1.val n hn
  simp only at hW hval
  have hL := A088280H1.two_len n hn
  have hv : v ∈ {m : ℕ | (Nat.digits 10 m).length = n ∧
      (Nat.digits 10 m).reverse.take (Nat.digits 10 n).length = (Nat.digits 10 n).reverse ∧
      (Nat.digits 10 m).reverse = Nat.digits 10 m} := by
    simp only [Set.mem_ofPred_eq, v]
    rw [← hval, hW]
    refine ⟨?_, ?_, ?_⟩
    · simp only [List.length_append, List.length_reverse, List.length_replicate]
      omega
    · simp [List.reverse_append, List.reverse_replicate]
    · simp [List.reverse_append, List.reverse_replicate]
  unfold OMA.S_oeis_a088280.a
  apply le_antisymm (Nat.sInf_le hv)
  obtain ⟨h1, h2, h3⟩ := Nat.sInf_mem ⟨v, hv⟩
  exact A088280H1.minimal n hn _ h1 h2 h3
