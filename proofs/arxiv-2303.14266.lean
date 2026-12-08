import OMAStatements.S_arxiv_2303_14266

open OMA.S_arxiv_2303_14266

namespace OMA.P_arxiv_2303_14266

open Polynomial

lemma key (x : ℤ) (j m : ℕ) :
    (descPochhammer ℤ j).smeval x * (descPochhammer ℤ m).smeval (x - j) =
      (descPochhammer ℤ (j + m)).smeval x := by
  rw [← descPochhammer_mul, smeval_mul, smeval_comp, smeval_sub, smeval_X,
    ← C_eq_natCast, smeval_C, npow_one, npow_zero, zsmul_one, Int.cast_natCast]

lemma fac (x : ℤ) (m : ℕ) :
    (descPochhammer ℤ m).smeval x = (m.factorial : ℤ) * Ring.choose x m := by
  rw [Ring.descPochhammer_eq_factorial_smul_choose, nsmul_eq_mul]

end OMA.P_arxiv_2303_14266

open OMA.P_arxiv_2303_14266 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2303_14266.main := by
  intro n N k r hn hN hk _
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hm : ∃ m, n * N = m + 1 := ⟨n * N - 1, by have := Nat.mul_pos hn hN; omega⟩
  obtain ⟨m, hm⟩ := hm
  simp only [Nat.add_sub_cancel, hm]
  set a : ℤ := (n : ℤ) * r - 1 with ha
  have e1 : (n : ℤ) * r - ((j + 1 : ℕ) : ℤ) = a - j := by push_cast; ring
  have e2 : (n : ℤ) * (r - (N : ℤ)) = a - m := by
    have : ((n * N : ℕ) : ℤ) = ((m + 1 : ℕ) : ℤ) := by rw [hm]
    push_cast at this
    rw [ha]; linear_combination -this
  rw [e1, e2]
  have hf : ((m.factorial : ℕ) : ℤ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  apply mul_left_cancel₀ hf
  have h1 := key a j m
  have h2 := key a m j
  rw [fac (a - j) m] at h1
  rw [fac a m, add_comm m j] at h2
  linear_combination h1 - h2
