import OMAStatements.S_oeis_a373321
import Mathlib

namespace OMA.S_oeis_a373321.Pf
open OMA.S_oeis_a373321

theorem three_le : ∀ n < 1000, ∀ b : Bool, (threeDigits n b).sum ≤ 401 := by
  decide +kernel

theorem fin_check : ∀ n < 1000,
    ((List.range ((threeDigits n true).length + 1)).any (fun i =>
      Nat.dist ((threeDigits n true).take i).sum ((threeDigits n true).drop i).sum == n))
      = (0 < n → n ∈ listed : Bool) := by
  decide +kernel

theorem letters_le (s : String) : (letters s).sum ≤ 26 * s.length := by
  unfold letters
  have h := List.sum_le_card_nsmul (s.toList.map fun c => min 26 (c.toNat - 64)) 26
    (by intro x hx; simp only [List.mem_map] at hx; obtain ⟨c, -, rfl⟩ := hx; exact min_le_left _ _)
  simp only [List.length_map, smul_eq_mul, String.length_toList] at h
  rw [mul_comm]; exact h

theorem group_le (scale : ℕ → String) (hs : ∀ k ≥ 2, (scale k).length ≤ 20 * (k + 1))
    (n k : ℕ) (hn : n < 1000) : (group scale n k).sum ≤ 1000 * (k + 1) := by
  unfold group
  by_cases h0 : n = 0
  · simp [h0]
  · rw [if_neg h0]
    have h1 := three_le n hn true
    have h2 := three_le n hn false
    match k with
    | 0 => simp only; omega
    | 1 =>
      simp only [List.sum_append, mille]
      split_ifs <;> simp only [List.sum_nil, List.sum_cons] <;> omega
    | k + 2 =>
      have h3 := letters_le (scale (k + 2))
      have h4 := hs (k + 2) (by omega)
      simp only [List.sum_append]
      split_ifs <;> simp only [List.sum_nil, List.sum_cons] <;> nlinarith

theorem spelling_le (scale : ℕ → String) (hs : ∀ k ≥ 2, (scale k).length ≤ 20 * (k + 1)) :
    ∀ m n k, n < 1000 ^ m → (spelling scale n k).sum ≤ 1000 * m * (k + m) := by
  intro m
  induction m with
  | zero => intro n k h; simp at h; subst h; rw [spelling]; simp
  | succ m ih =>
    intro n k h
    rw [spelling]
    split_ifs with h0
    · simp
    · simp only [List.sum_append]
      have a := ih (n / 1000) (k + 1) (by rw [pow_succ] at h; omega)
      have b := group_le scale hs (n % 1000) k (Nat.mod_lt _ (by norm_num))
      nlinarith

theorem pow_big : ∀ L ≥ 2, 1000 * (L + 1) * (0 + (L + 1)) < 1000 ^ L := by
  intro L hL
  induction L, hL using Nat.le_induction with
  | base => norm_num
  | succ L hL ih =>
    rw [pow_succ]; nlinarith

end OMA.S_oeis_a373321.Pf

open OMA.S_oeis_a373321 OMA.S_oeis_a373321.Pf in
theorem OMA.solution : type_of% @OMA.S_oeis_a373321.main := by
  intro scale hs n hn
  by_cases h1 : n < 1000
  · have e : spelling scale n 0 = threeDigits n true := by
      rw [spelling, if_neg (by omega), Nat.div_eq_of_lt h1, spelling, if_pos rfl,
        Nat.mod_eq_of_lt h1]
      simp [group, hn.ne']
    rw [e]
    have := fin_check n h1
    simp [hn] at this
    rw [← decide_eq_true_iff (p := n ∈ listed), ← this, List.any_eq_true]
    simp only [List.mem_range, beq_iff_eq]
    constructor
    · rintro ⟨i, hi, h⟩; exact ⟨i, by omega, h⟩
    · rintro ⟨i, hi, h⟩; exact ⟨i, by omega, h⟩
  · have hsum : (spelling scale n 0).sum < n := by
      by_cases h2 : n < 1000000
      · rw [spelling, if_neg (by omega), spelling, if_neg (by omega), spelling,
          if_pos (by omega)]
        simp only [List.nil_append, List.sum_append]
        have a := three_le (n % 1000) (Nat.mod_lt _ (by norm_num)) true
        have b := three_le (n / 1000 % 1000) (Nat.mod_lt _ (by norm_num)) false
        have c := three_le (n / 1000 % 1000) (Nat.mod_lt _ (by norm_num)) true
        simp only [group]
        split_ifs <;> simp only [mille, List.sum_nil, List.sum_cons, List.sum_append] <;> omega
      · set L := Nat.log 1000 n with hL
        have hlt : n < 1000 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
        have hge : 1000 ^ L ≤ n := Nat.pow_log_le_self 1000 (by omega)
        have hL2 : 2 ≤ L := by
          by_contra hc
          have : 1000 ^ (L + 1) ≤ 1000 ^ 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        have := spelling_le scale hs (L + 1) n 0 hlt
        have := pow_big L hL2
        omega
    have hd : ∀ i, Nat.dist ((spelling scale n 0).take i).sum
        ((spelling scale n 0).drop i).sum < n := by
      intro i
      have := List.sum_take_add_sum_drop (spelling scale n 0) i
      unfold Nat.dist; omega
    constructor
    · rintro ⟨i, -, h⟩; exact absurd h (hd i).ne
    · intro hm; simp [listed] at hm; omega
