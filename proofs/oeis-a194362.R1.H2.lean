import OMAReductions.R_oeis_a194362_R1
import Mathlib

namespace OMA.Aux_oeis_a194362_R1_H2

open OMA.S_oeis_a194362

lemma lt_rpow (n P s d : ℕ) (hn : 1 ≤ n) (hd : 0 < d) (h : P ^ d < n ^ s) (c : ℝ)
    (hc : (s : ℝ) / d ≤ c) : (P : ℝ) < (n : ℝ) ^ c := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (n : ℝ) ^ ((s : ℝ) / d) ≤ (n : ℝ) ^ c := Real.rpow_le_rpow_of_exponent_le hn' hc
  have hd' : (d : ℝ) ≠ 0 := by positivity
  have h3 : ((n : ℝ) ^ ((s : ℝ) / d)) ^ d = (n : ℝ) ^ s := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), div_mul_cancel₀ _ hd',
      Real.rpow_natCast]
  have h4 : (P : ℝ) ^ d < ((n : ℝ) ^ ((s : ℝ) / d)) ^ d := by
    rw [h3]; exact_mod_cast h
  have h2 : (P : ℝ) < (n : ℝ) ^ ((s : ℝ) / d) := lt_of_pow_lt_pow_left₀ d (by positivity) h4
  linarith

lemma rpow_lt (m Q s d : ℕ) (hm : 1 ≤ m) (hd : 0 < d) (h : m ^ s < Q ^ d) (c : ℝ)
    (hc : c ≤ (s : ℝ) / d) : (m : ℝ) ^ c < (Q : ℝ) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h1 : (m : ℝ) ^ c ≤ (m : ℝ) ^ ((s : ℝ) / d) := Real.rpow_le_rpow_of_exponent_le hm' hc
  have hd' : (d : ℝ) ≠ 0 := by positivity
  have h3 : ((m : ℝ) ^ ((s : ℝ) / d)) ^ d = (m : ℝ) ^ s := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), div_mul_cancel₀ _ hd',
      Real.rpow_natCast]
  have h4 : ((m : ℝ) ^ ((s : ℝ) / d)) ^ d < (Q : ℝ) ^ d := by
    rw [h3]; exact_mod_cast h
  have h2 : (m : ℝ) ^ ((s : ℝ) / d) < (Q : ℝ) := lt_of_pow_lt_pow_left₀ d (by positivity) h4
  linarith

lemma step (n P Q : ℕ) (c : ℝ) (hc : c ∈ goodExponents) (hn : 1 ≤ n)
    (h1 : (P : ℝ) < (n : ℝ) ^ c) (h2 : ((n : ℝ) + 1) ^ c < (Q : ℝ))
    (hgap : ∀ p : ℕ, P < p → p < Q → ¬ p.Prime) : False := by
  obtain ⟨p, hp, hlo, hhi⟩ := hc n hn
  have a : (P : ℝ) < (p : ℝ) := lt_of_lt_of_le h1 hlo
  have b : (p : ℝ) < (Q : ℝ) := lt_of_le_of_lt hhi h2
  exact hgap p (by exact_mod_cast a) (by exact_mod_cast b) hp

lemma seg (n P Q s d s' d' : ℕ) (hn : 1 ≤ n) (hd : 0 < d) (hd' : 0 < d')
    (h1 : P ^ d < n ^ s) (h2 : (n + 1) ^ s' < Q ^ d')
    (hgap : ∀ p : ℕ, P < p → p < Q → ¬ p.Prime) (c : ℝ) (hc : c ∈ goodExponents)
    (hlo : (s : ℝ) / d ≤ c) (hhi : c ≤ (s' : ℝ) / d') : False := by
  have h := rpow_lt (n + 1) Q s' d' (by omega) hd' h2 c hhi
  push_cast at h
  exact step n P Q c hc hn (lt_rpow n P s d hn hd h1 c hlo) h hgap

lemma gap_7_11 : ∀ p : ℕ, 7 < p → p < 11 → ¬ p.Prime := by
  intro p h1 h2; interval_cases p <;> norm_num
lemma gap_13_17 : ∀ p : ℕ, 13 < p → p < 17 → ¬ p.Prime := by
  intro p h1 h2; interval_cases p <;> norm_num
lemma gap_23_29 : ∀ p : ℕ, 23 < p → p < 29 → ¬ p.Prime := by
  intro p h1 h2; interval_cases p <;> norm_num
lemma gap_113_127 : ∀ p : ℕ, 113 < p → p < 127 → ¬ p.Prime := by
  intro p h1 h2; interval_cases p <;> norm_num
lemma gap_211_223 : ∀ p : ℕ, 211 < p → p < 223 → ¬ p.Prime := by
  intro p h1 h2; interval_cases p <;> norm_num
lemma gap_1327_1361 : ∀ p : ℕ, 1327 < p → p < 1361 → ¬ p.Prime := by
  intro p h1 h2; interval_cases p <;> norm_num
lemma gap_1129_1151 : ∀ p : ℕ, 1129 < p → p < 1151 → ¬ p.Prime := by
  intro p h1 h2; interval_cases p <;> norm_num

end OMA.Aux_oeis_a194362_R1_H2

open OMA.S_oeis_a194362 OMA.Aux_oeis_a194362_R1_H2 in
theorem OMA.solution : OMA.R_oeis_a194362_R1.H2 := by
  intro c hc
  by_contra hlt
  rw [not_le] at hlt
  rcases lt_or_ge c 1 with h0 | h0
  · obtain ⟨p, hp, -, hhi⟩ := hc 1 le_rfl
    have e : ((1 : ℕ) : ℝ) + 1 = 2 := by norm_num
    rw [e] at hhi
    have h2 : (2 : ℝ) ^ c < 2 := by
      calc (2 : ℝ) ^ c < (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_lt_rpow_of_exponent_lt (by norm_num) h0
        _ = 2 := Real.rpow_one 2
    have h3 : (p : ℝ) < 2 := lt_of_le_of_lt hhi h2
    have h4 : p < 2 := by exact_mod_cast h3
    have := hp.two_le
    omega
  rcases le_or_gt c (109 / 100) with h1 | h1
  · exact seg 8 7 11 1 1 109 100 (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) gap_7_11 c hc (by push_cast; linarith) (by push_cast; linarith)
  rcases le_or_gt c (61 / 50) with h2 | h2
  · exact seg 6 7 11 109 100 61 50 (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) gap_7_11 c hc (by push_cast; linarith) (by push_cast; linarith)
  rcases le_or_gt c (133 / 100) with h3 | h3
  · exact seg 5 7 11 61 50 133 100 (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) gap_7_11 c hc (by push_cast; linarith) (by push_cast; linarith)
  rcases le_or_gt c (681 / 500) with h4 | h4
  · exact seg 7 13 17 133 100 681 500 (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) gap_13_17 c hc (by push_cast; linarith) (by push_cast; linarith)
  rcases le_or_gt c (351 / 250) with h5 | h5
  · exact seg 10 23 29 681 500 351 250 (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) gap_23_29 c hc (by push_cast; linarith) (by push_cast; linarith)
  rcases le_or_gt c (1489 / 1000) with h6 | h6
  · exact seg 4 7 11 351 250 1489 1000 (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) gap_7_11 c hc (by push_cast; linarith) (by push_cast; linarith)
  rcases le_or_gt c (1881 / 1250) with h7 | h7
  · exact seg 24 113 127 1489 1000 1881 1250 (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) gap_113_127 c hc (by push_cast; linarith) (by push_cast; linarith)
  rcases le_or_gt c (753 / 500) with h8 | h8
  · exact seg 119 1327 1361 1881 1250 753 500 (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) gap_1327_1361 c hc (by push_cast; linarith) (by push_cast; linarith)
  rcases le_or_gt c (3017 / 2000) with h9 | h9
  · exact seg 35 211 223 753 500 3017 2000 (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) gap_211_223 c hc (by push_cast; linarith) (by push_cast; linarith)
  rcases le_or_gt c (153 / 100) with h10 | h10
  · exact seg 8 23 29 3017 2000 153 100 (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) gap_23_29 c hc (by push_cast; linarith) (by push_cast; linarith)
  rcases le_or_gt c (3089 / 2000) with h11 | h11
  · exact seg 22 113 127 153 100 3089 2000 (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) gap_113_127 c hc (by push_cast; linarith) (by push_cast; linarith)
  rcases le_or_gt c (773 / 500) with h12 | h12
  · exact seg 32 211 223 3089 2000 773 500 (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) gap_211_223 c hc (by push_cast; linarith) (by push_cast; linarith)
  rcases le_or_gt c (967 / 625) with h13 | h13
  · exact seg 105 1327 1361 773 500 967 625 (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) gap_1327_1361 c hc (by push_cast; linarith) (by push_cast; linarith)
  have h95 : (95 : ℝ) ^ (Real.log 1151 / Real.log 95) = 1151 := by
    rw [Real.log_div_log]
    exact Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)
  have hu : (((94 : ℕ) : ℝ) + 1) ^ c < ((1151 : ℕ) : ℝ) := by
    have e : ((94 : ℕ) : ℝ) + 1 = 95 := by norm_num
    rw [e]
    push_cast
    calc (95 : ℝ) ^ c < (95 : ℝ) ^ (Real.log 1151 / Real.log 95) :=
          Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hlt
      _ = 1151 := h95
  exact step 94 1129 1151 c hc (by norm_num)
    (lt_rpow 94 1129 967 625 (by norm_num) (by norm_num) (by decide +kernel) c
      (by push_cast; linarith)) hu gap_1129_1151
