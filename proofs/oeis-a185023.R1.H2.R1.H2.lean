import OMAReductions.R_oeis_a185023_R1_H2_R1
import Mathlib

/-! Per class `n = 3^j q + r`: the first `j` iterates are linear in `q` with fixed residues mod `3`,
so `s` is explicit, and `(4n + 1) 256 ≤ 1025 n` turns `1025^s < 3^j 256^s` into the claim. -/

lemma OMA.A185023.s0 {v w : ℕ} (h : v = 3 * w) : OMA.S_oeis_a185023.f v = w := by
  subst h; unfold OMA.S_oeis_a185023.f; rw [if_pos (by omega)]; omega

lemma OMA.A185023.s1 {v w : ℕ} (h : v = 3 * w + 1) : OMA.S_oeis_a185023.f v = 4 * w + 1 := by
  subst h; unfold OMA.S_oeis_a185023.f; rw [if_neg (by omega), if_pos (by omega)]; omega

lemma OMA.A185023.s2 {v w : ℕ} (h : v = 3 * w + 2) : OMA.S_oeis_a185023.f v = 4 * w + 3 := by
  subst h; unfold OMA.S_oeis_a185023.f; rw [if_neg (by omega), if_neg (by omega)]; omega

lemma OMA.A185023.ineq (n s k : ℕ) (hn : 256 ≤ n) (h : 1025 ^ s < 3 ^ k * 256 ^ s) :
    (4 * n + 1) ^ s < 3 ^ k * n ^ s := by
  have h1 : (4 * n + 1) * 256 ≤ 1025 * n := by omega
  have h2 : ((4 * n + 1) * 256) ^ s ≤ (1025 * n) ^ s := Nat.pow_le_pow_left h1 s
  rw [mul_pow, mul_pow] at h2
  have h3 : 1025 ^ s * n ^ s < 3 ^ k * 256 ^ s * n ^ s :=
    Nat.mul_lt_mul_of_pos_right h (by positivity)
  have h4 : (4 * n + 1) ^ s * 256 ^ s < (3 ^ k * n ^ s) * 256 ^ s := by
    calc (4 * n + 1) ^ s * 256 ^ s ≤ 1025 ^ s * n ^ s := h2
      _ < 3 ^ k * 256 ^ s * n ^ s := h3
      _ = (3 ^ k * n ^ s) * 256 ^ s := by ring
  exact Nat.lt_of_mul_lt_mul_right h4


lemma OMA.A185023.c3_5 (n : ℕ) (hn : 256 ≤ n) (h : n % 27 = 5) :
    ∃ k : ℕ, 0 < k ∧
      let s := ∑ i ∈ Finset.range k, if OMA.S_oeis_a185023.f^[i] n % 3 = 0 then 0 else 1
      (4 * n + 1) ^ s < 3 ^ k * n ^ s := by
  obtain ⟨q, hq⟩ : ∃ q, n = 27 * q + 5 := ⟨n / 27, by omega⟩
  have e0 : OMA.S_oeis_a185023.f^[0] n = 27 * q + 5 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a185023.f^[1] n = 36 * q + 7 := by
    rw [Function.iterate_succ_apply', e0, OMA.A185023.s2 (v := 27 * q + 5) (w := 9 * q + 1) (by ring)]; ring
  have e2 : OMA.S_oeis_a185023.f^[2] n = 48 * q + 9 := by
    rw [Function.iterate_succ_apply', e1, OMA.A185023.s1 (v := 36 * q + 7) (w := 12 * q + 2) (by ring)]; ring
  have e3 : OMA.S_oeis_a185023.f^[3] n = 16 * q + 3 := by
    rw [Function.iterate_succ_apply', e2, OMA.A185023.s0 (v := 48 * q + 9) (w := 16 * q + 3) (by ring)]
  have m0 : OMA.S_oeis_a185023.f^[0] n % 3 = 2 := by rw [e0]; omega
  have m1 : OMA.S_oeis_a185023.f^[1] n % 3 = 1 := by rw [e1]; omega
  have m2 : OMA.S_oeis_a185023.f^[2] n % 3 = 0 := by rw [e2]; omega
  refine ⟨3, by norm_num, ?_⟩
  intro s
  have hs : s = 2 := by
    simp only [s, Finset.sum_range_succ, Finset.sum_range_zero, m0, m1, m2]
    norm_num
  rw [hs]
  exact OMA.A185023.ineq n 2 3 hn (by norm_num)

lemma OMA.A185023.c3_8 (n : ℕ) (hn : 256 ≤ n) (h : n % 27 = 8) :
    ∃ k : ℕ, 0 < k ∧
      let s := ∑ i ∈ Finset.range k, if OMA.S_oeis_a185023.f^[i] n % 3 = 0 then 0 else 1
      (4 * n + 1) ^ s < 3 ^ k * n ^ s := by
  obtain ⟨q, hq⟩ : ∃ q, n = 27 * q + 8 := ⟨n / 27, by omega⟩
  have e0 : OMA.S_oeis_a185023.f^[0] n = 27 * q + 8 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a185023.f^[1] n = 36 * q + 11 := by
    rw [Function.iterate_succ_apply', e0, OMA.A185023.s2 (v := 27 * q + 8) (w := 9 * q + 2) (by ring)]; ring
  have e2 : OMA.S_oeis_a185023.f^[2] n = 48 * q + 15 := by
    rw [Function.iterate_succ_apply', e1, OMA.A185023.s2 (v := 36 * q + 11) (w := 12 * q + 3) (by ring)]; ring
  have e3 : OMA.S_oeis_a185023.f^[3] n = 16 * q + 5 := by
    rw [Function.iterate_succ_apply', e2, OMA.A185023.s0 (v := 48 * q + 15) (w := 16 * q + 5) (by ring)]
  have m0 : OMA.S_oeis_a185023.f^[0] n % 3 = 2 := by rw [e0]; omega
  have m1 : OMA.S_oeis_a185023.f^[1] n % 3 = 2 := by rw [e1]; omega
  have m2 : OMA.S_oeis_a185023.f^[2] n % 3 = 0 := by rw [e2]; omega
  refine ⟨3, by norm_num, ?_⟩
  intro s
  have hs : s = 2 := by
    simp only [s, Finset.sum_range_succ, Finset.sum_range_zero, m0, m1, m2]
    norm_num
  rw [hs]
  exact OMA.A185023.ineq n 2 3 hn (by norm_num)

lemma OMA.A185023.c3_19 (n : ℕ) (hn : 256 ≤ n) (h : n % 27 = 19) :
    ∃ k : ℕ, 0 < k ∧
      let s := ∑ i ∈ Finset.range k, if OMA.S_oeis_a185023.f^[i] n % 3 = 0 then 0 else 1
      (4 * n + 1) ^ s < 3 ^ k * n ^ s := by
  obtain ⟨q, hq⟩ : ∃ q, n = 27 * q + 19 := ⟨n / 27, by omega⟩
  have e0 : OMA.S_oeis_a185023.f^[0] n = 27 * q + 19 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a185023.f^[1] n = 36 * q + 25 := by
    rw [Function.iterate_succ_apply', e0, OMA.A185023.s1 (v := 27 * q + 19) (w := 9 * q + 6) (by ring)]; ring
  have e2 : OMA.S_oeis_a185023.f^[2] n = 48 * q + 33 := by
    rw [Function.iterate_succ_apply', e1, OMA.A185023.s1 (v := 36 * q + 25) (w := 12 * q + 8) (by ring)]; ring
  have e3 : OMA.S_oeis_a185023.f^[3] n = 16 * q + 11 := by
    rw [Function.iterate_succ_apply', e2, OMA.A185023.s0 (v := 48 * q + 33) (w := 16 * q + 11) (by ring)]
  have m0 : OMA.S_oeis_a185023.f^[0] n % 3 = 1 := by rw [e0]; omega
  have m1 : OMA.S_oeis_a185023.f^[1] n % 3 = 1 := by rw [e1]; omega
  have m2 : OMA.S_oeis_a185023.f^[2] n % 3 = 0 := by rw [e2]; omega
  refine ⟨3, by norm_num, ?_⟩
  intro s
  have hs : s = 2 := by
    simp only [s, Finset.sum_range_succ, Finset.sum_range_zero, m0, m1, m2]
    norm_num
  rw [hs]
  exact OMA.A185023.ineq n 2 3 hn (by norm_num)

lemma OMA.A185023.c3_22 (n : ℕ) (hn : 256 ≤ n) (h : n % 27 = 22) :
    ∃ k : ℕ, 0 < k ∧
      let s := ∑ i ∈ Finset.range k, if OMA.S_oeis_a185023.f^[i] n % 3 = 0 then 0 else 1
      (4 * n + 1) ^ s < 3 ^ k * n ^ s := by
  obtain ⟨q, hq⟩ : ∃ q, n = 27 * q + 22 := ⟨n / 27, by omega⟩
  have e0 : OMA.S_oeis_a185023.f^[0] n = 27 * q + 22 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : OMA.S_oeis_a185023.f^[1] n = 36 * q + 29 := by
    rw [Function.iterate_succ_apply', e0, OMA.A185023.s1 (v := 27 * q + 22) (w := 9 * q + 7) (by ring)]; ring
  have e2 : OMA.S_oeis_a185023.f^[2] n = 48 * q + 39 := by
    rw [Function.iterate_succ_apply', e1, OMA.A185023.s2 (v := 36 * q + 29) (w := 12 * q + 9) (by ring)]; ring
  have e3 : OMA.S_oeis_a185023.f^[3] n = 16 * q + 13 := by
    rw [Function.iterate_succ_apply', e2, OMA.A185023.s0 (v := 48 * q + 39) (w := 16 * q + 13) (by ring)]
  have m0 : OMA.S_oeis_a185023.f^[0] n % 3 = 1 := by rw [e0]; omega
  have m1 : OMA.S_oeis_a185023.f^[1] n % 3 = 2 := by rw [e1]; omega
  have m2 : OMA.S_oeis_a185023.f^[2] n % 3 = 0 := by rw [e2]; omega
  refine ⟨3, by norm_num, ?_⟩
  intro s
  have hs : s = 2 := by
    simp only [s, Finset.sum_range_succ, Finset.sum_range_zero, m0, m1, m2]
    norm_num
  rw [hs]
  exact OMA.A185023.ineq n 2 3 hn (by norm_num)

theorem OMA.solution : OMA.R_oeis_a185023_R1_H2_R1.H2 := by
  intro n hn _ _ _ hr
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with h | h | h | h
  · exact OMA.A185023.c3_5 n hn h
  · exact OMA.A185023.c3_8 n hn h
  · exact OMA.A185023.c3_19 n hn h
  · exact OMA.A185023.c3_22 n hn h
