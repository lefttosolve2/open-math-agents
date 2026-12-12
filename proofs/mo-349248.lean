import OMAStatements.S_mo_349248

namespace OMA.S_mo_349248

def Sm (n d m : ℕ) : ℕ → ℕ
  | 0 => n ^ m
  | u + 1 => Sm n d m u + (n + (u + 1) * d) ^ m

lemma Sm_eq (n d m u : ℕ) : Sm n d m u = ∑ q ∈ Finset.range (u + 1), (n + q * d) ^ m := by
  induction u with
  | zero => simp [Sm]
  | succ u ih => rw [Finset.sum_range_succ, ← ih]; simp [Sm]

def good (m c : ℕ) : Bool :=
  (List.range 10).all fun n0 => (List.range 10).all fun u' => (List.range 20).all fun d' =>
    (decide (100 ^ m < Sm (10 * c + n0 + 1) (d' + 1) m (u' + 1)) ||
      (List.range 100).all fun a' => Sm (10 * c + n0 + 1) (d' + 1) m (u' + 1) != (a' + 1) ^ m)

lemma good_sound (m c : ℕ) (h : good m c = true) :
    ∀ n, 10 * c + 1 ≤ n → n ≤ 10 * c + 10 → ∀ u ∈ Finset.Icc 1 10, ∀ d ∈ Finset.Icc 1 20,
    ∀ a ∈ Finset.Icc 1 100, ∑ q ∈ Finset.range (u + 1), (n + q * d) ^ m ≠ a ^ m := by
  intro n hn1 hn2 u hu d hd a ha
  simp only [Finset.mem_Icc] at hu hd ha
  simp only [good, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq,
    bne_iff_ne, ne_eq] at h
  have h1 := h (n - 10 * c - 1) (by omega) (u - 1) (by omega) (d - 1) (by omega)
  have e1 : 10 * c + (n - 10 * c - 1) + 1 = n := by omega
  have e2 : u - 1 + 1 = u := by omega
  have e3 : d - 1 + 1 = d := by omega
  rw [e1, e2, e3, Sm_eq] at h1
  rcases h1 with h1 | h1
  · intro heq
    have : a ^ m ≤ 100 ^ m := Nat.pow_le_pow_left ha.2 m
    omega
  · have := h1 (a - 1) (by omega)
    rwa [Nat.sub_add_cancel ha.1] at this

lemma g4_0 : good 4 0 = true := by decide +kernel
lemma g4_1 : good 4 1 = true := by decide +kernel
lemma g4_2 : good 4 2 = true := by decide +kernel
lemma g4_3 : good 4 3 = true := by decide +kernel
lemma g4_4 : good 4 4 = true := by decide +kernel
lemma g4_5 : good 4 5 = true := by decide +kernel
lemma g5_0 : good 5 0 = true := by decide +kernel
lemma g5_1 : good 5 1 = true := by decide +kernel
lemma g5_2 : good 5 2 = true := by decide +kernel
lemma g5_3 : good 5 3 = true := by decide +kernel
lemma g5_4 : good 5 4 = true := by decide +kernel
lemma g5_5 : good 5 5 = true := by decide +kernel
lemma g6_0 : good 6 0 = true := by decide +kernel
lemma g6_1 : good 6 1 = true := by decide +kernel
lemma g6_2 : good 6 2 = true := by decide +kernel
lemma g6_3 : good 6 3 = true := by decide +kernel
lemma g6_4 : good 6 4 = true := by decide +kernel
lemma g6_5 : good 6 5 = true := by decide +kernel
lemma g7_0 : good 7 0 = true := by decide +kernel
lemma g7_1 : good 7 1 = true := by decide +kernel
lemma g7_2 : good 7 2 = true := by decide +kernel
lemma g7_3 : good 7 3 = true := by decide +kernel
lemma g7_4 : good 7 4 = true := by decide +kernel
lemma g7_5 : good 7 5 = true := by decide +kernel
lemma g8_0 : good 8 0 = true := by decide +kernel
lemma g8_1 : good 8 1 = true := by decide +kernel
lemma g8_2 : good 8 2 = true := by decide +kernel
lemma g8_3 : good 8 3 = true := by decide +kernel
lemma g8_4 : good 8 4 = true := by decide +kernel
lemma g8_5 : good 8 5 = true := by decide +kernel
lemma g9_0 : good 9 0 = true := by decide +kernel
lemma g9_1 : good 9 1 = true := by decide +kernel
lemma g9_2 : good 9 2 = true := by decide +kernel
lemma g9_3 : good 9 3 = true := by decide +kernel
lemma g9_4 : good 9 4 = true := by decide +kernel
lemma g9_5 : good 9 5 = true := by decide +kernel
lemma g10_0 : good 10 0 = true := by decide +kernel
lemma g10_1 : good 10 1 = true := by decide +kernel
lemma g10_2 : good 10 2 = true := by decide +kernel
lemma g10_3 : good 10 3 = true := by decide +kernel
lemma g10_4 : good 10 4 = true := by decide +kernel
lemma g10_5 : good 10 5 = true := by decide +kernel

lemma chunk (m : ℕ) (hm : 4 ≤ m ∧ m ≤ 10) (n : ℕ) (hn : 1 ≤ n ∧ n ≤ 60) :
    ∀ u ∈ Finset.Icc 1 10, ∀ d ∈ Finset.Icc 1 20,
    ∀ a ∈ Finset.Icc 1 100, ∑ q ∈ Finset.range (u + 1), (n + q * d) ^ m ≠ a ^ m := by
  have hc : (n - 1) / 10 < 6 := by omega
  have e1 : 10 * ((n - 1) / 10) + 1 ≤ n := by omega
  have e2 : n ≤ 10 * ((n - 1) / 10) + 10 := by omega
  generalize (n - 1) / 10 = c at hc e1 e2
  have hm' : m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 := by omega
  have hc' : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 := by omega
  rcases hm' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases hc' with rfl | rfl | rfl | rfl | rfl | rfl
  · exact good_sound 4 0 g4_0 n e1 e2
  · exact good_sound 4 1 g4_1 n e1 e2
  · exact good_sound 4 2 g4_2 n e1 e2
  · exact good_sound 4 3 g4_3 n e1 e2
  · exact good_sound 4 4 g4_4 n e1 e2
  · exact good_sound 4 5 g4_5 n e1 e2
  · exact good_sound 5 0 g5_0 n e1 e2
  · exact good_sound 5 1 g5_1 n e1 e2
  · exact good_sound 5 2 g5_2 n e1 e2
  · exact good_sound 5 3 g5_3 n e1 e2
  · exact good_sound 5 4 g5_4 n e1 e2
  · exact good_sound 5 5 g5_5 n e1 e2
  · exact good_sound 6 0 g6_0 n e1 e2
  · exact good_sound 6 1 g6_1 n e1 e2
  · exact good_sound 6 2 g6_2 n e1 e2
  · exact good_sound 6 3 g6_3 n e1 e2
  · exact good_sound 6 4 g6_4 n e1 e2
  · exact good_sound 6 5 g6_5 n e1 e2
  · exact good_sound 7 0 g7_0 n e1 e2
  · exact good_sound 7 1 g7_1 n e1 e2
  · exact good_sound 7 2 g7_2 n e1 e2
  · exact good_sound 7 3 g7_3 n e1 e2
  · exact good_sound 7 4 g7_4 n e1 e2
  · exact good_sound 7 5 g7_5 n e1 e2
  · exact good_sound 8 0 g8_0 n e1 e2
  · exact good_sound 8 1 g8_1 n e1 e2
  · exact good_sound 8 2 g8_2 n e1 e2
  · exact good_sound 8 3 g8_3 n e1 e2
  · exact good_sound 8 4 g8_4 n e1 e2
  · exact good_sound 8 5 g8_5 n e1 e2
  · exact good_sound 9 0 g9_0 n e1 e2
  · exact good_sound 9 1 g9_1 n e1 e2
  · exact good_sound 9 2 g9_2 n e1 e2
  · exact good_sound 9 3 g9_3 n e1 e2
  · exact good_sound 9 4 g9_4 n e1 e2
  · exact good_sound 9 5 g9_5 n e1 e2
  · exact good_sound 10 0 g10_0 n e1 e2
  · exact good_sound 10 1 g10_1 n e1 e2
  · exact good_sound 10 2 g10_2 n e1 e2
  · exact good_sound 10 3 g10_3 n e1 e2
  · exact good_sound 10 4 g10_4 n e1 e2
  · exact good_sound 10 5 g10_5 n e1 e2

end OMA.S_mo_349248

open OMA.S_mo_349248 in
theorem OMA.solution : type_of% @OMA.S_mo_349248.main := by
  intro n hn u hu d hd a ha m hm
  simp only [Finset.mem_Icc] at hm hn
  exact chunk m hm n hn u hu d hd a ha
