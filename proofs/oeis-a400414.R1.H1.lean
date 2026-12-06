import OMAReductions.R_oeis_a400414_R1
import Mathlib

open OMA.S_oeis_a400414
open scoped Classical

lemma sInf_prime_eq (b q : ℕ) (hq : q.Prime) (hb : b < q)
    (hmin : ∀ r, r < q → b < r → ¬ r.Prime) : sInf {q : ℕ | q.Prime ∧ b < q} = q := by
  have hmem : q ∈ {q : ℕ | q.Prime ∧ b < q} := ⟨hq, hb⟩
  apply le_antisymm (Nat.sInf_le hmem)
  apply le_csInf ⟨q, hmem⟩
  rintro r ⟨hr, hbr⟩
  by_contra h
  push_neg at h
  exact hmin r h hbr hr

lemma adv_eq (p q : ℕ) (hq : q.Prime)
    (hb : (if Odd (Nat.count Nat.Prime p + 1) then 2 * p else p / 2) < q)
    (hmin : ∀ r, r < q → (if Odd (Nat.count Nat.Prime p + 1) then 2 * p else p / 2) < r → ¬ r.Prime) :
    advance p = q := by
  unfold advance
  exact sInf_prime_eq _ q hq hb hmin

theorem OMA.solution : OMA.R_oeis_a400414_R1.H1 := by
  have h1 : advance 11 = 23 := adv_eq _ _ (by norm_num) (by decide +kernel) (by decide +kernel)
  have h2 : advance 23 = 47 := adv_eq _ _ (by norm_num) (by decide +kernel) (by decide +kernel)
  have h3 : advance 47 = 97 := adv_eq _ _ (by norm_num) (by decide +kernel) (by decide +kernel)
  have h4 : advance 97 = 197 := adv_eq _ _ (by norm_num) (by decide +kernel) (by decide +kernel)
  have h5 : advance 197 = 397 := adv_eq _ _ (by norm_num) (by decide +kernel) (by decide +kernel)
  have h6 : advance 397 = 199 := adv_eq _ _ (by norm_num) (by decide +kernel) (by decide +kernel)
  have h7 : advance 199 = 101 := adv_eq _ _ (by norm_num) (by decide +kernel) (by decide +kernel)
  have h8 : advance 101 = 53 := adv_eq _ _ (by norm_num) (by decide +kernel) (by decide +kernel)
  have h9 : advance 53 = 29 := adv_eq _ _ (by norm_num) (by decide +kernel) (by decide +kernel)
  have h10 : advance 29 = 17 := adv_eq _ _ (by norm_num) (by decide +kernel) (by decide +kernel)
  have h11 : advance 17 = 37 := adv_eq _ _ (by norm_num) (by decide +kernel) (by decide +kernel)
  have h12 : advance 37 = 19 := adv_eq _ _ (by norm_num) (by decide +kernel) (by decide +kernel)
  have h13 : advance 19 = 11 := adv_eq _ _ (by norm_num) (by decide +kernel) (by decide +kernel)
  refine ⟨?_, ?_⟩
  · simp [Function.iterate_succ_apply', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13]
  · have e : ∀ k, advance^[k] 11 = ([11, 23, 47, 97, 197, 397, 199, 101, 53, 29, 17, 37, 19].getD k 0) ∨ 13 ≤ k := by
      intro k
      by_cases hk : 13 ≤ k
      · exact Or.inr hk
      · left
        interval_cases k <;> simp [Function.iterate_succ_apply', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13]
    ext x
    simp only [Finset.mem_image, Finset.mem_range, cycle, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨k, hk, rfl⟩
      rcases e k with h | h
      · rw [h]; interval_cases k <;> simp
      · omega
    · intro hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨0, by norm_num, by simp⟩
      · exact ⟨1, by norm_num, by simp [h1]⟩
      · exact ⟨2, by norm_num, by simp [Function.iterate_succ_apply', h1, h2]⟩
      · exact ⟨3, by norm_num, by simp [Function.iterate_succ_apply', h1, h2, h3]⟩
      · exact ⟨4, by norm_num, by simp [Function.iterate_succ_apply', h1, h2, h3, h4]⟩
      · exact ⟨5, by norm_num, by simp [Function.iterate_succ_apply', h1, h2, h3, h4, h5]⟩
      · exact ⟨6, by norm_num, by simp [Function.iterate_succ_apply', h1, h2, h3, h4, h5, h6]⟩
      · exact ⟨7, by norm_num, by simp [Function.iterate_succ_apply', h1, h2, h3, h4, h5, h6, h7]⟩
      · exact ⟨8, by norm_num, by simp [Function.iterate_succ_apply', h1, h2, h3, h4, h5, h6, h7, h8]⟩
      · exact ⟨9, by norm_num, by simp [Function.iterate_succ_apply', h1, h2, h3, h4, h5, h6, h7, h8, h9]⟩
      · exact ⟨10, by norm_num, by simp [Function.iterate_succ_apply', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]⟩
      · exact ⟨11, by norm_num, by simp [Function.iterate_succ_apply', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]⟩
      · exact ⟨12, by norm_num, by simp [Function.iterate_succ_apply', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]⟩
