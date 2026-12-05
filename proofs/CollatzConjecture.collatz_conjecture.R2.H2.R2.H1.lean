import OMAReductions.R_CollatzConjecture_collatz_conjecture_R2_H2_R2
import Mathlib

/-!
For `n = 256 k + r` with `r` in the listed residues, the first 13 iterates of `collatzStep` are
explicit linear forms in `k` whose parities do not depend on `k`. Counting the even iterates
gives `7` even steps among the first `11` (and `27 · 11 ≤ 44 · 7`) or `8` among the first `13`
(and `27 · 13 ≤ 44 · 8`).
-/

namespace OMA.P_CollatzConjecture_collatz_conjecture_R2_H2_R2_H1

open CollatzConjecture

lemma se (m : ℕ) (h : m % 2 = 0) : collatzStep m = m / 2 := by
  have he : Even m := ⟨m / 2, by omega⟩
  simp [collatzStep, he]

lemma so (m : ℕ) (h : m % 2 = 1) : collatzStep m = 3 * m + 1 := by
  have hne : ¬ Even m := by
    rintro ⟨r, hr⟩
    omega
  simp [collatzStep, hne]

end OMA.P_CollatzConjecture_collatz_conjecture_R2_H2_R2_H1

open CollatzConjecture OMA.P_CollatzConjecture_collatz_conjecture_R2_H2_R2_H1 in
theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R2.H1 := by
  intro n hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with h | h | h | h | h | h | h | h | h | h | h | h | h
  · obtain ⟨k, rfl⟩ : ∃ k, n = 256 * k + 7 := ⟨n / 256, by omega⟩
    have h0 : collatzStep^[0] (256 * k + 7) = 256 * k + 7 := rfl
    have h1 : collatzStep^[1] (256 * k + 7) = 768 * k + 22 := by
      rw [Function.iterate_succ_apply', h0, so _ (by omega)]; omega
    have h2 : collatzStep^[2] (256 * k + 7) = 384 * k + 11 := by
      rw [Function.iterate_succ_apply', h1, se _ (by omega)]; omega
    have h3 : collatzStep^[3] (256 * k + 7) = 1152 * k + 34 := by
      rw [Function.iterate_succ_apply', h2, so _ (by omega)]; omega
    have h4 : collatzStep^[4] (256 * k + 7) = 576 * k + 17 := by
      rw [Function.iterate_succ_apply', h3, se _ (by omega)]; omega
    have h5 : collatzStep^[5] (256 * k + 7) = 1728 * k + 52 := by
      rw [Function.iterate_succ_apply', h4, so _ (by omega)]; omega
    have h6 : collatzStep^[6] (256 * k + 7) = 864 * k + 26 := by
      rw [Function.iterate_succ_apply', h5, se _ (by omega)]; omega
    have h7 : collatzStep^[7] (256 * k + 7) = 432 * k + 13 := by
      rw [Function.iterate_succ_apply', h6, se _ (by omega)]; omega
    have h8 : collatzStep^[8] (256 * k + 7) = 1296 * k + 40 := by
      rw [Function.iterate_succ_apply', h7, so _ (by omega)]; omega
    have h9 : collatzStep^[9] (256 * k + 7) = 648 * k + 20 := by
      rw [Function.iterate_succ_apply', h8, se _ (by omega)]; omega
    have h10 : collatzStep^[10] (256 * k + 7) = 324 * k + 10 := by
      rw [Function.iterate_succ_apply', h9, se _ (by omega)]; omega
    refine ⟨11, by norm_num, by norm_num, ?_⟩
    have hsub : ({1, 3, 5, 6, 8, 9, 10} : Finset ℕ) ⊆ (Finset.range 11).filter
        (fun i => collatzStep^[i] (256 * k + 7) % 2 = 0) := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rw [Finset.mem_filter, Finset.mem_range]
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨by norm_num, by rw [h1]; omega⟩
      · exact ⟨by norm_num, by rw [h3]; omega⟩
      · exact ⟨by norm_num, by rw [h5]; omega⟩
      · exact ⟨by norm_num, by rw [h6]; omega⟩
      · exact ⟨by norm_num, by rw [h8]; omega⟩
      · exact ⟨by norm_num, by rw [h9]; omega⟩
      · exact ⟨by norm_num, by rw [h10]; omega⟩
    have hc := Finset.card_le_card hsub
    have hE : ({1, 3, 5, 6, 8, 9, 10} : Finset ℕ).card = 7 := by decide
    omega
  · obtain ⟨k, rfl⟩ : ∃ k, n = 256 * k + 15 := ⟨n / 256, by omega⟩
    have h0 : collatzStep^[0] (256 * k + 15) = 256 * k + 15 := rfl
    have h1 : collatzStep^[1] (256 * k + 15) = 768 * k + 46 := by
      rw [Function.iterate_succ_apply', h0, so _ (by omega)]; omega
    have h2 : collatzStep^[2] (256 * k + 15) = 384 * k + 23 := by
      rw [Function.iterate_succ_apply', h1, se _ (by omega)]; omega
    have h3 : collatzStep^[3] (256 * k + 15) = 1152 * k + 70 := by
      rw [Function.iterate_succ_apply', h2, so _ (by omega)]; omega
    have h4 : collatzStep^[4] (256 * k + 15) = 576 * k + 35 := by
      rw [Function.iterate_succ_apply', h3, se _ (by omega)]; omega
    have h5 : collatzStep^[5] (256 * k + 15) = 1728 * k + 106 := by
      rw [Function.iterate_succ_apply', h4, so _ (by omega)]; omega
    have h6 : collatzStep^[6] (256 * k + 15) = 864 * k + 53 := by
      rw [Function.iterate_succ_apply', h5, se _ (by omega)]; omega
    have h7 : collatzStep^[7] (256 * k + 15) = 2592 * k + 160 := by
      rw [Function.iterate_succ_apply', h6, so _ (by omega)]; omega
    have h8 : collatzStep^[8] (256 * k + 15) = 1296 * k + 80 := by
      rw [Function.iterate_succ_apply', h7, se _ (by omega)]; omega
    have h9 : collatzStep^[9] (256 * k + 15) = 648 * k + 40 := by
      rw [Function.iterate_succ_apply', h8, se _ (by omega)]; omega
    have h10 : collatzStep^[10] (256 * k + 15) = 324 * k + 20 := by
      rw [Function.iterate_succ_apply', h9, se _ (by omega)]; omega
    refine ⟨11, by norm_num, by norm_num, ?_⟩
    have hsub : ({1, 3, 5, 7, 8, 9, 10} : Finset ℕ) ⊆ (Finset.range 11).filter
        (fun i => collatzStep^[i] (256 * k + 15) % 2 = 0) := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rw [Finset.mem_filter, Finset.mem_range]
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨by norm_num, by rw [h1]; omega⟩
      · exact ⟨by norm_num, by rw [h3]; omega⟩
      · exact ⟨by norm_num, by rw [h5]; omega⟩
      · exact ⟨by norm_num, by rw [h7]; omega⟩
      · exact ⟨by norm_num, by rw [h8]; omega⟩
      · exact ⟨by norm_num, by rw [h9]; omega⟩
      · exact ⟨by norm_num, by rw [h10]; omega⟩
    have hc := Finset.card_le_card hsub
    have hE : ({1, 3, 5, 7, 8, 9, 10} : Finset ℕ).card = 7 := by decide
    omega
  · obtain ⟨k, rfl⟩ : ∃ k, n = 256 * k + 39 := ⟨n / 256, by omega⟩
    have h0 : collatzStep^[0] (256 * k + 39) = 256 * k + 39 := rfl
    have h1 : collatzStep^[1] (256 * k + 39) = 768 * k + 118 := by
      rw [Function.iterate_succ_apply', h0, so _ (by omega)]; omega
    have h2 : collatzStep^[2] (256 * k + 39) = 384 * k + 59 := by
      rw [Function.iterate_succ_apply', h1, se _ (by omega)]; omega
    have h3 : collatzStep^[3] (256 * k + 39) = 1152 * k + 178 := by
      rw [Function.iterate_succ_apply', h2, so _ (by omega)]; omega
    have h4 : collatzStep^[4] (256 * k + 39) = 576 * k + 89 := by
      rw [Function.iterate_succ_apply', h3, se _ (by omega)]; omega
    have h5 : collatzStep^[5] (256 * k + 39) = 1728 * k + 268 := by
      rw [Function.iterate_succ_apply', h4, so _ (by omega)]; omega
    have h6 : collatzStep^[6] (256 * k + 39) = 864 * k + 134 := by
      rw [Function.iterate_succ_apply', h5, se _ (by omega)]; omega
    have h7 : collatzStep^[7] (256 * k + 39) = 432 * k + 67 := by
      rw [Function.iterate_succ_apply', h6, se _ (by omega)]; omega
    have h8 : collatzStep^[8] (256 * k + 39) = 1296 * k + 202 := by
      rw [Function.iterate_succ_apply', h7, so _ (by omega)]; omega
    have h9 : collatzStep^[9] (256 * k + 39) = 648 * k + 101 := by
      rw [Function.iterate_succ_apply', h8, se _ (by omega)]; omega
    have h10 : collatzStep^[10] (256 * k + 39) = 1944 * k + 304 := by
      rw [Function.iterate_succ_apply', h9, so _ (by omega)]; omega
    have h11 : collatzStep^[11] (256 * k + 39) = 972 * k + 152 := by
      rw [Function.iterate_succ_apply', h10, se _ (by omega)]; omega
    have h12 : collatzStep^[12] (256 * k + 39) = 486 * k + 76 := by
      rw [Function.iterate_succ_apply', h11, se _ (by omega)]; omega
    refine ⟨13, by norm_num, by norm_num, ?_⟩
    have hsub : ({1, 3, 5, 6, 8, 10, 11, 12} : Finset ℕ) ⊆ (Finset.range 13).filter
        (fun i => collatzStep^[i] (256 * k + 39) % 2 = 0) := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rw [Finset.mem_filter, Finset.mem_range]
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨by norm_num, by rw [h1]; omega⟩
      · exact ⟨by norm_num, by rw [h3]; omega⟩
      · exact ⟨by norm_num, by rw [h5]; omega⟩
      · exact ⟨by norm_num, by rw [h6]; omega⟩
      · exact ⟨by norm_num, by rw [h8]; omega⟩
      · exact ⟨by norm_num, by rw [h10]; omega⟩
      · exact ⟨by norm_num, by rw [h11]; omega⟩
      · exact ⟨by norm_num, by rw [h12]; omega⟩
    have hc := Finset.card_le_card hsub
    have hE : ({1, 3, 5, 6, 8, 10, 11, 12} : Finset ℕ).card = 8 := by decide
    omega
  · obtain ⟨k, rfl⟩ : ∃ k, n = 256 * k + 59 := ⟨n / 256, by omega⟩
    have h0 : collatzStep^[0] (256 * k + 59) = 256 * k + 59 := rfl
    have h1 : collatzStep^[1] (256 * k + 59) = 768 * k + 178 := by
      rw [Function.iterate_succ_apply', h0, so _ (by omega)]; omega
    have h2 : collatzStep^[2] (256 * k + 59) = 384 * k + 89 := by
      rw [Function.iterate_succ_apply', h1, se _ (by omega)]; omega
    have h3 : collatzStep^[3] (256 * k + 59) = 1152 * k + 268 := by
      rw [Function.iterate_succ_apply', h2, so _ (by omega)]; omega
    have h4 : collatzStep^[4] (256 * k + 59) = 576 * k + 134 := by
      rw [Function.iterate_succ_apply', h3, se _ (by omega)]; omega
    have h5 : collatzStep^[5] (256 * k + 59) = 288 * k + 67 := by
      rw [Function.iterate_succ_apply', h4, se _ (by omega)]; omega
    have h6 : collatzStep^[6] (256 * k + 59) = 864 * k + 202 := by
      rw [Function.iterate_succ_apply', h5, so _ (by omega)]; omega
    have h7 : collatzStep^[7] (256 * k + 59) = 432 * k + 101 := by
      rw [Function.iterate_succ_apply', h6, se _ (by omega)]; omega
    have h8 : collatzStep^[8] (256 * k + 59) = 1296 * k + 304 := by
      rw [Function.iterate_succ_apply', h7, so _ (by omega)]; omega
    have h9 : collatzStep^[9] (256 * k + 59) = 648 * k + 152 := by
      rw [Function.iterate_succ_apply', h8, se _ (by omega)]; omega
    have h10 : collatzStep^[10] (256 * k + 59) = 324 * k + 76 := by
      rw [Function.iterate_succ_apply', h9, se _ (by omega)]; omega
    refine ⟨11, by norm_num, by norm_num, ?_⟩
    have hsub : ({1, 3, 4, 6, 8, 9, 10} : Finset ℕ) ⊆ (Finset.range 11).filter
        (fun i => collatzStep^[i] (256 * k + 59) % 2 = 0) := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rw [Finset.mem_filter, Finset.mem_range]
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨by norm_num, by rw [h1]; omega⟩
      · exact ⟨by norm_num, by rw [h3]; omega⟩
      · exact ⟨by norm_num, by rw [h4]; omega⟩
      · exact ⟨by norm_num, by rw [h6]; omega⟩
      · exact ⟨by norm_num, by rw [h8]; omega⟩
      · exact ⟨by norm_num, by rw [h9]; omega⟩
      · exact ⟨by norm_num, by rw [h10]; omega⟩
    have hc := Finset.card_le_card hsub
    have hE : ({1, 3, 4, 6, 8, 9, 10} : Finset ℕ).card = 7 := by decide
    omega
  · obtain ⟨k, rfl⟩ : ∃ k, n = 256 * k + 79 := ⟨n / 256, by omega⟩
    have h0 : collatzStep^[0] (256 * k + 79) = 256 * k + 79 := rfl
    have h1 : collatzStep^[1] (256 * k + 79) = 768 * k + 238 := by
      rw [Function.iterate_succ_apply', h0, so _ (by omega)]; omega
    have h2 : collatzStep^[2] (256 * k + 79) = 384 * k + 119 := by
      rw [Function.iterate_succ_apply', h1, se _ (by omega)]; omega
    have h3 : collatzStep^[3] (256 * k + 79) = 1152 * k + 358 := by
      rw [Function.iterate_succ_apply', h2, so _ (by omega)]; omega
    have h4 : collatzStep^[4] (256 * k + 79) = 576 * k + 179 := by
      rw [Function.iterate_succ_apply', h3, se _ (by omega)]; omega
    have h5 : collatzStep^[5] (256 * k + 79) = 1728 * k + 538 := by
      rw [Function.iterate_succ_apply', h4, so _ (by omega)]; omega
    have h6 : collatzStep^[6] (256 * k + 79) = 864 * k + 269 := by
      rw [Function.iterate_succ_apply', h5, se _ (by omega)]; omega
    have h7 : collatzStep^[7] (256 * k + 79) = 2592 * k + 808 := by
      rw [Function.iterate_succ_apply', h6, so _ (by omega)]; omega
    have h8 : collatzStep^[8] (256 * k + 79) = 1296 * k + 404 := by
      rw [Function.iterate_succ_apply', h7, se _ (by omega)]; omega
    have h9 : collatzStep^[9] (256 * k + 79) = 648 * k + 202 := by
      rw [Function.iterate_succ_apply', h8, se _ (by omega)]; omega
    have h10 : collatzStep^[10] (256 * k + 79) = 324 * k + 101 := by
      rw [Function.iterate_succ_apply', h9, se _ (by omega)]; omega
    have h11 : collatzStep^[11] (256 * k + 79) = 972 * k + 304 := by
      rw [Function.iterate_succ_apply', h10, so _ (by omega)]; omega
    have h12 : collatzStep^[12] (256 * k + 79) = 486 * k + 152 := by
      rw [Function.iterate_succ_apply', h11, se _ (by omega)]; omega
    refine ⟨13, by norm_num, by norm_num, ?_⟩
    have hsub : ({1, 3, 5, 7, 8, 9, 11, 12} : Finset ℕ) ⊆ (Finset.range 13).filter
        (fun i => collatzStep^[i] (256 * k + 79) % 2 = 0) := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rw [Finset.mem_filter, Finset.mem_range]
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨by norm_num, by rw [h1]; omega⟩
      · exact ⟨by norm_num, by rw [h3]; omega⟩
      · exact ⟨by norm_num, by rw [h5]; omega⟩
      · exact ⟨by norm_num, by rw [h7]; omega⟩
      · exact ⟨by norm_num, by rw [h8]; omega⟩
      · exact ⟨by norm_num, by rw [h9]; omega⟩
      · exact ⟨by norm_num, by rw [h11]; omega⟩
      · exact ⟨by norm_num, by rw [h12]; omega⟩
    have hc := Finset.card_le_card hsub
    have hE : ({1, 3, 5, 7, 8, 9, 11, 12} : Finset ℕ).card = 8 := by decide
    omega
  · obtain ⟨k, rfl⟩ : ∃ k, n = 256 * k + 95 := ⟨n / 256, by omega⟩
    have h0 : collatzStep^[0] (256 * k + 95) = 256 * k + 95 := rfl
    have h1 : collatzStep^[1] (256 * k + 95) = 768 * k + 286 := by
      rw [Function.iterate_succ_apply', h0, so _ (by omega)]; omega
    have h2 : collatzStep^[2] (256 * k + 95) = 384 * k + 143 := by
      rw [Function.iterate_succ_apply', h1, se _ (by omega)]; omega
    have h3 : collatzStep^[3] (256 * k + 95) = 1152 * k + 430 := by
      rw [Function.iterate_succ_apply', h2, so _ (by omega)]; omega
    have h4 : collatzStep^[4] (256 * k + 95) = 576 * k + 215 := by
      rw [Function.iterate_succ_apply', h3, se _ (by omega)]; omega
    have h5 : collatzStep^[5] (256 * k + 95) = 1728 * k + 646 := by
      rw [Function.iterate_succ_apply', h4, so _ (by omega)]; omega
    have h6 : collatzStep^[6] (256 * k + 95) = 864 * k + 323 := by
      rw [Function.iterate_succ_apply', h5, se _ (by omega)]; omega
    have h7 : collatzStep^[7] (256 * k + 95) = 2592 * k + 970 := by
      rw [Function.iterate_succ_apply', h6, so _ (by omega)]; omega
    have h8 : collatzStep^[8] (256 * k + 95) = 1296 * k + 485 := by
      rw [Function.iterate_succ_apply', h7, se _ (by omega)]; omega
    have h9 : collatzStep^[9] (256 * k + 95) = 3888 * k + 1456 := by
      rw [Function.iterate_succ_apply', h8, so _ (by omega)]; omega
    have h10 : collatzStep^[10] (256 * k + 95) = 1944 * k + 728 := by
      rw [Function.iterate_succ_apply', h9, se _ (by omega)]; omega
    have h11 : collatzStep^[11] (256 * k + 95) = 972 * k + 364 := by
      rw [Function.iterate_succ_apply', h10, se _ (by omega)]; omega
    have h12 : collatzStep^[12] (256 * k + 95) = 486 * k + 182 := by
      rw [Function.iterate_succ_apply', h11, se _ (by omega)]; omega
    refine ⟨13, by norm_num, by norm_num, ?_⟩
    have hsub : ({1, 3, 5, 7, 9, 10, 11, 12} : Finset ℕ) ⊆ (Finset.range 13).filter
        (fun i => collatzStep^[i] (256 * k + 95) % 2 = 0) := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rw [Finset.mem_filter, Finset.mem_range]
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨by norm_num, by rw [h1]; omega⟩
      · exact ⟨by norm_num, by rw [h3]; omega⟩
      · exact ⟨by norm_num, by rw [h5]; omega⟩
      · exact ⟨by norm_num, by rw [h7]; omega⟩
      · exact ⟨by norm_num, by rw [h9]; omega⟩
      · exact ⟨by norm_num, by rw [h10]; omega⟩
      · exact ⟨by norm_num, by rw [h11]; omega⟩
      · exact ⟨by norm_num, by rw [h12]; omega⟩
    have hc := Finset.card_le_card hsub
    have hE : ({1, 3, 5, 7, 9, 10, 11, 12} : Finset ℕ).card = 8 := by decide
    omega
  · obtain ⟨k, rfl⟩ : ∃ k, n = 256 * k + 123 := ⟨n / 256, by omega⟩
    have h0 : collatzStep^[0] (256 * k + 123) = 256 * k + 123 := rfl
    have h1 : collatzStep^[1] (256 * k + 123) = 768 * k + 370 := by
      rw [Function.iterate_succ_apply', h0, so _ (by omega)]; omega
    have h2 : collatzStep^[2] (256 * k + 123) = 384 * k + 185 := by
      rw [Function.iterate_succ_apply', h1, se _ (by omega)]; omega
    have h3 : collatzStep^[3] (256 * k + 123) = 1152 * k + 556 := by
      rw [Function.iterate_succ_apply', h2, so _ (by omega)]; omega
    have h4 : collatzStep^[4] (256 * k + 123) = 576 * k + 278 := by
      rw [Function.iterate_succ_apply', h3, se _ (by omega)]; omega
    have h5 : collatzStep^[5] (256 * k + 123) = 288 * k + 139 := by
      rw [Function.iterate_succ_apply', h4, se _ (by omega)]; omega
    have h6 : collatzStep^[6] (256 * k + 123) = 864 * k + 418 := by
      rw [Function.iterate_succ_apply', h5, so _ (by omega)]; omega
    have h7 : collatzStep^[7] (256 * k + 123) = 432 * k + 209 := by
      rw [Function.iterate_succ_apply', h6, se _ (by omega)]; omega
    have h8 : collatzStep^[8] (256 * k + 123) = 1296 * k + 628 := by
      rw [Function.iterate_succ_apply', h7, so _ (by omega)]; omega
    have h9 : collatzStep^[9] (256 * k + 123) = 648 * k + 314 := by
      rw [Function.iterate_succ_apply', h8, se _ (by omega)]; omega
    have h10 : collatzStep^[10] (256 * k + 123) = 324 * k + 157 := by
      rw [Function.iterate_succ_apply', h9, se _ (by omega)]; omega
    have h11 : collatzStep^[11] (256 * k + 123) = 972 * k + 472 := by
      rw [Function.iterate_succ_apply', h10, so _ (by omega)]; omega
    have h12 : collatzStep^[12] (256 * k + 123) = 486 * k + 236 := by
      rw [Function.iterate_succ_apply', h11, se _ (by omega)]; omega
    refine ⟨13, by norm_num, by norm_num, ?_⟩
    have hsub : ({1, 3, 4, 6, 8, 9, 11, 12} : Finset ℕ) ⊆ (Finset.range 13).filter
        (fun i => collatzStep^[i] (256 * k + 123) % 2 = 0) := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rw [Finset.mem_filter, Finset.mem_range]
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨by norm_num, by rw [h1]; omega⟩
      · exact ⟨by norm_num, by rw [h3]; omega⟩
      · exact ⟨by norm_num, by rw [h4]; omega⟩
      · exact ⟨by norm_num, by rw [h6]; omega⟩
      · exact ⟨by norm_num, by rw [h8]; omega⟩
      · exact ⟨by norm_num, by rw [h9]; omega⟩
      · exact ⟨by norm_num, by rw [h11]; omega⟩
      · exact ⟨by norm_num, by rw [h12]; omega⟩
    have hc := Finset.card_le_card hsub
    have hE : ({1, 3, 4, 6, 8, 9, 11, 12} : Finset ℕ).card = 8 := by decide
    omega
  · obtain ⟨k, rfl⟩ : ∃ k, n = 256 * k + 135 := ⟨n / 256, by omega⟩
    have h0 : collatzStep^[0] (256 * k + 135) = 256 * k + 135 := rfl
    have h1 : collatzStep^[1] (256 * k + 135) = 768 * k + 406 := by
      rw [Function.iterate_succ_apply', h0, so _ (by omega)]; omega
    have h2 : collatzStep^[2] (256 * k + 135) = 384 * k + 203 := by
      rw [Function.iterate_succ_apply', h1, se _ (by omega)]; omega
    have h3 : collatzStep^[3] (256 * k + 135) = 1152 * k + 610 := by
      rw [Function.iterate_succ_apply', h2, so _ (by omega)]; omega
    have h4 : collatzStep^[4] (256 * k + 135) = 576 * k + 305 := by
      rw [Function.iterate_succ_apply', h3, se _ (by omega)]; omega
    have h5 : collatzStep^[5] (256 * k + 135) = 1728 * k + 916 := by
      rw [Function.iterate_succ_apply', h4, so _ (by omega)]; omega
    have h6 : collatzStep^[6] (256 * k + 135) = 864 * k + 458 := by
      rw [Function.iterate_succ_apply', h5, se _ (by omega)]; omega
    have h7 : collatzStep^[7] (256 * k + 135) = 432 * k + 229 := by
      rw [Function.iterate_succ_apply', h6, se _ (by omega)]; omega
    have h8 : collatzStep^[8] (256 * k + 135) = 1296 * k + 688 := by
      rw [Function.iterate_succ_apply', h7, so _ (by omega)]; omega
    have h9 : collatzStep^[9] (256 * k + 135) = 648 * k + 344 := by
      rw [Function.iterate_succ_apply', h8, se _ (by omega)]; omega
    have h10 : collatzStep^[10] (256 * k + 135) = 324 * k + 172 := by
      rw [Function.iterate_succ_apply', h9, se _ (by omega)]; omega
    refine ⟨11, by norm_num, by norm_num, ?_⟩
    have hsub : ({1, 3, 5, 6, 8, 9, 10} : Finset ℕ) ⊆ (Finset.range 11).filter
        (fun i => collatzStep^[i] (256 * k + 135) % 2 = 0) := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rw [Finset.mem_filter, Finset.mem_range]
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨by norm_num, by rw [h1]; omega⟩
      · exact ⟨by norm_num, by rw [h3]; omega⟩
      · exact ⟨by norm_num, by rw [h5]; omega⟩
      · exact ⟨by norm_num, by rw [h6]; omega⟩
      · exact ⟨by norm_num, by rw [h8]; omega⟩
      · exact ⟨by norm_num, by rw [h9]; omega⟩
      · exact ⟨by norm_num, by rw [h10]; omega⟩
    have hc := Finset.card_le_card hsub
    have hE : ({1, 3, 5, 6, 8, 9, 10} : Finset ℕ).card = 7 := by decide
    omega
  · obtain ⟨k, rfl⟩ : ∃ k, n = 256 * k + 143 := ⟨n / 256, by omega⟩
    have h0 : collatzStep^[0] (256 * k + 143) = 256 * k + 143 := rfl
    have h1 : collatzStep^[1] (256 * k + 143) = 768 * k + 430 := by
      rw [Function.iterate_succ_apply', h0, so _ (by omega)]; omega
    have h2 : collatzStep^[2] (256 * k + 143) = 384 * k + 215 := by
      rw [Function.iterate_succ_apply', h1, se _ (by omega)]; omega
    have h3 : collatzStep^[3] (256 * k + 143) = 1152 * k + 646 := by
      rw [Function.iterate_succ_apply', h2, so _ (by omega)]; omega
    have h4 : collatzStep^[4] (256 * k + 143) = 576 * k + 323 := by
      rw [Function.iterate_succ_apply', h3, se _ (by omega)]; omega
    have h5 : collatzStep^[5] (256 * k + 143) = 1728 * k + 970 := by
      rw [Function.iterate_succ_apply', h4, so _ (by omega)]; omega
    have h6 : collatzStep^[6] (256 * k + 143) = 864 * k + 485 := by
      rw [Function.iterate_succ_apply', h5, se _ (by omega)]; omega
    have h7 : collatzStep^[7] (256 * k + 143) = 2592 * k + 1456 := by
      rw [Function.iterate_succ_apply', h6, so _ (by omega)]; omega
    have h8 : collatzStep^[8] (256 * k + 143) = 1296 * k + 728 := by
      rw [Function.iterate_succ_apply', h7, se _ (by omega)]; omega
    have h9 : collatzStep^[9] (256 * k + 143) = 648 * k + 364 := by
      rw [Function.iterate_succ_apply', h8, se _ (by omega)]; omega
    have h10 : collatzStep^[10] (256 * k + 143) = 324 * k + 182 := by
      rw [Function.iterate_succ_apply', h9, se _ (by omega)]; omega
    refine ⟨11, by norm_num, by norm_num, ?_⟩
    have hsub : ({1, 3, 5, 7, 8, 9, 10} : Finset ℕ) ⊆ (Finset.range 11).filter
        (fun i => collatzStep^[i] (256 * k + 143) % 2 = 0) := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rw [Finset.mem_filter, Finset.mem_range]
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨by norm_num, by rw [h1]; omega⟩
      · exact ⟨by norm_num, by rw [h3]; omega⟩
      · exact ⟨by norm_num, by rw [h5]; omega⟩
      · exact ⟨by norm_num, by rw [h7]; omega⟩
      · exact ⟨by norm_num, by rw [h8]; omega⟩
      · exact ⟨by norm_num, by rw [h9]; omega⟩
      · exact ⟨by norm_num, by rw [h10]; omega⟩
    have hc := Finset.card_le_card hsub
    have hE : ({1, 3, 5, 7, 8, 9, 10} : Finset ℕ).card = 7 := by decide
    omega
  · obtain ⟨k, rfl⟩ : ∃ k, n = 256 * k + 175 := ⟨n / 256, by omega⟩
    have h0 : collatzStep^[0] (256 * k + 175) = 256 * k + 175 := rfl
    have h1 : collatzStep^[1] (256 * k + 175) = 768 * k + 526 := by
      rw [Function.iterate_succ_apply', h0, so _ (by omega)]; omega
    have h2 : collatzStep^[2] (256 * k + 175) = 384 * k + 263 := by
      rw [Function.iterate_succ_apply', h1, se _ (by omega)]; omega
    have h3 : collatzStep^[3] (256 * k + 175) = 1152 * k + 790 := by
      rw [Function.iterate_succ_apply', h2, so _ (by omega)]; omega
    have h4 : collatzStep^[4] (256 * k + 175) = 576 * k + 395 := by
      rw [Function.iterate_succ_apply', h3, se _ (by omega)]; omega
    have h5 : collatzStep^[5] (256 * k + 175) = 1728 * k + 1186 := by
      rw [Function.iterate_succ_apply', h4, so _ (by omega)]; omega
    have h6 : collatzStep^[6] (256 * k + 175) = 864 * k + 593 := by
      rw [Function.iterate_succ_apply', h5, se _ (by omega)]; omega
    have h7 : collatzStep^[7] (256 * k + 175) = 2592 * k + 1780 := by
      rw [Function.iterate_succ_apply', h6, so _ (by omega)]; omega
    have h8 : collatzStep^[8] (256 * k + 175) = 1296 * k + 890 := by
      rw [Function.iterate_succ_apply', h7, se _ (by omega)]; omega
    have h9 : collatzStep^[9] (256 * k + 175) = 648 * k + 445 := by
      rw [Function.iterate_succ_apply', h8, se _ (by omega)]; omega
    have h10 : collatzStep^[10] (256 * k + 175) = 1944 * k + 1336 := by
      rw [Function.iterate_succ_apply', h9, so _ (by omega)]; omega
    have h11 : collatzStep^[11] (256 * k + 175) = 972 * k + 668 := by
      rw [Function.iterate_succ_apply', h10, se _ (by omega)]; omega
    have h12 : collatzStep^[12] (256 * k + 175) = 486 * k + 334 := by
      rw [Function.iterate_succ_apply', h11, se _ (by omega)]; omega
    refine ⟨13, by norm_num, by norm_num, ?_⟩
    have hsub : ({1, 3, 5, 7, 8, 10, 11, 12} : Finset ℕ) ⊆ (Finset.range 13).filter
        (fun i => collatzStep^[i] (256 * k + 175) % 2 = 0) := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rw [Finset.mem_filter, Finset.mem_range]
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨by norm_num, by rw [h1]; omega⟩
      · exact ⟨by norm_num, by rw [h3]; omega⟩
      · exact ⟨by norm_num, by rw [h5]; omega⟩
      · exact ⟨by norm_num, by rw [h7]; omega⟩
      · exact ⟨by norm_num, by rw [h8]; omega⟩
      · exact ⟨by norm_num, by rw [h10]; omega⟩
      · exact ⟨by norm_num, by rw [h11]; omega⟩
      · exact ⟨by norm_num, by rw [h12]; omega⟩
    have hc := Finset.card_le_card hsub
    have hE : ({1, 3, 5, 7, 8, 10, 11, 12} : Finset ℕ).card = 8 := by decide
    omega
  · obtain ⟨k, rfl⟩ : ∃ k, n = 256 * k + 187 := ⟨n / 256, by omega⟩
    have h0 : collatzStep^[0] (256 * k + 187) = 256 * k + 187 := rfl
    have h1 : collatzStep^[1] (256 * k + 187) = 768 * k + 562 := by
      rw [Function.iterate_succ_apply', h0, so _ (by omega)]; omega
    have h2 : collatzStep^[2] (256 * k + 187) = 384 * k + 281 := by
      rw [Function.iterate_succ_apply', h1, se _ (by omega)]; omega
    have h3 : collatzStep^[3] (256 * k + 187) = 1152 * k + 844 := by
      rw [Function.iterate_succ_apply', h2, so _ (by omega)]; omega
    have h4 : collatzStep^[4] (256 * k + 187) = 576 * k + 422 := by
      rw [Function.iterate_succ_apply', h3, se _ (by omega)]; omega
    have h5 : collatzStep^[5] (256 * k + 187) = 288 * k + 211 := by
      rw [Function.iterate_succ_apply', h4, se _ (by omega)]; omega
    have h6 : collatzStep^[6] (256 * k + 187) = 864 * k + 634 := by
      rw [Function.iterate_succ_apply', h5, so _ (by omega)]; omega
    have h7 : collatzStep^[7] (256 * k + 187) = 432 * k + 317 := by
      rw [Function.iterate_succ_apply', h6, se _ (by omega)]; omega
    have h8 : collatzStep^[8] (256 * k + 187) = 1296 * k + 952 := by
      rw [Function.iterate_succ_apply', h7, so _ (by omega)]; omega
    have h9 : collatzStep^[9] (256 * k + 187) = 648 * k + 476 := by
      rw [Function.iterate_succ_apply', h8, se _ (by omega)]; omega
    have h10 : collatzStep^[10] (256 * k + 187) = 324 * k + 238 := by
      rw [Function.iterate_succ_apply', h9, se _ (by omega)]; omega
    refine ⟨11, by norm_num, by norm_num, ?_⟩
    have hsub : ({1, 3, 4, 6, 8, 9, 10} : Finset ℕ) ⊆ (Finset.range 11).filter
        (fun i => collatzStep^[i] (256 * k + 187) % 2 = 0) := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rw [Finset.mem_filter, Finset.mem_range]
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨by norm_num, by rw [h1]; omega⟩
      · exact ⟨by norm_num, by rw [h3]; omega⟩
      · exact ⟨by norm_num, by rw [h4]; omega⟩
      · exact ⟨by norm_num, by rw [h6]; omega⟩
      · exact ⟨by norm_num, by rw [h8]; omega⟩
      · exact ⟨by norm_num, by rw [h9]; omega⟩
      · exact ⟨by norm_num, by rw [h10]; omega⟩
    have hc := Finset.card_le_card hsub
    have hE : ({1, 3, 4, 6, 8, 9, 10} : Finset ℕ).card = 7 := by decide
    omega
  · obtain ⟨k, rfl⟩ : ∃ k, n = 256 * k + 199 := ⟨n / 256, by omega⟩
    have h0 : collatzStep^[0] (256 * k + 199) = 256 * k + 199 := rfl
    have h1 : collatzStep^[1] (256 * k + 199) = 768 * k + 598 := by
      rw [Function.iterate_succ_apply', h0, so _ (by omega)]; omega
    have h2 : collatzStep^[2] (256 * k + 199) = 384 * k + 299 := by
      rw [Function.iterate_succ_apply', h1, se _ (by omega)]; omega
    have h3 : collatzStep^[3] (256 * k + 199) = 1152 * k + 898 := by
      rw [Function.iterate_succ_apply', h2, so _ (by omega)]; omega
    have h4 : collatzStep^[4] (256 * k + 199) = 576 * k + 449 := by
      rw [Function.iterate_succ_apply', h3, se _ (by omega)]; omega
    have h5 : collatzStep^[5] (256 * k + 199) = 1728 * k + 1348 := by
      rw [Function.iterate_succ_apply', h4, so _ (by omega)]; omega
    have h6 : collatzStep^[6] (256 * k + 199) = 864 * k + 674 := by
      rw [Function.iterate_succ_apply', h5, se _ (by omega)]; omega
    have h7 : collatzStep^[7] (256 * k + 199) = 432 * k + 337 := by
      rw [Function.iterate_succ_apply', h6, se _ (by omega)]; omega
    have h8 : collatzStep^[8] (256 * k + 199) = 1296 * k + 1012 := by
      rw [Function.iterate_succ_apply', h7, so _ (by omega)]; omega
    have h9 : collatzStep^[9] (256 * k + 199) = 648 * k + 506 := by
      rw [Function.iterate_succ_apply', h8, se _ (by omega)]; omega
    have h10 : collatzStep^[10] (256 * k + 199) = 324 * k + 253 := by
      rw [Function.iterate_succ_apply', h9, se _ (by omega)]; omega
    have h11 : collatzStep^[11] (256 * k + 199) = 972 * k + 760 := by
      rw [Function.iterate_succ_apply', h10, so _ (by omega)]; omega
    have h12 : collatzStep^[12] (256 * k + 199) = 486 * k + 380 := by
      rw [Function.iterate_succ_apply', h11, se _ (by omega)]; omega
    refine ⟨13, by norm_num, by norm_num, ?_⟩
    have hsub : ({1, 3, 5, 6, 8, 9, 11, 12} : Finset ℕ) ⊆ (Finset.range 13).filter
        (fun i => collatzStep^[i] (256 * k + 199) % 2 = 0) := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rw [Finset.mem_filter, Finset.mem_range]
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨by norm_num, by rw [h1]; omega⟩
      · exact ⟨by norm_num, by rw [h3]; omega⟩
      · exact ⟨by norm_num, by rw [h5]; omega⟩
      · exact ⟨by norm_num, by rw [h6]; omega⟩
      · exact ⟨by norm_num, by rw [h8]; omega⟩
      · exact ⟨by norm_num, by rw [h9]; omega⟩
      · exact ⟨by norm_num, by rw [h11]; omega⟩
      · exact ⟨by norm_num, by rw [h12]; omega⟩
    have hc := Finset.card_le_card hsub
    have hE : ({1, 3, 5, 6, 8, 9, 11, 12} : Finset ℕ).card = 8 := by decide
    omega
  · obtain ⟨k, rfl⟩ : ∃ k, n = 256 * k + 219 := ⟨n / 256, by omega⟩
    have h0 : collatzStep^[0] (256 * k + 219) = 256 * k + 219 := rfl
    have h1 : collatzStep^[1] (256 * k + 219) = 768 * k + 658 := by
      rw [Function.iterate_succ_apply', h0, so _ (by omega)]; omega
    have h2 : collatzStep^[2] (256 * k + 219) = 384 * k + 329 := by
      rw [Function.iterate_succ_apply', h1, se _ (by omega)]; omega
    have h3 : collatzStep^[3] (256 * k + 219) = 1152 * k + 988 := by
      rw [Function.iterate_succ_apply', h2, so _ (by omega)]; omega
    have h4 : collatzStep^[4] (256 * k + 219) = 576 * k + 494 := by
      rw [Function.iterate_succ_apply', h3, se _ (by omega)]; omega
    have h5 : collatzStep^[5] (256 * k + 219) = 288 * k + 247 := by
      rw [Function.iterate_succ_apply', h4, se _ (by omega)]; omega
    have h6 : collatzStep^[6] (256 * k + 219) = 864 * k + 742 := by
      rw [Function.iterate_succ_apply', h5, so _ (by omega)]; omega
    have h7 : collatzStep^[7] (256 * k + 219) = 432 * k + 371 := by
      rw [Function.iterate_succ_apply', h6, se _ (by omega)]; omega
    have h8 : collatzStep^[8] (256 * k + 219) = 1296 * k + 1114 := by
      rw [Function.iterate_succ_apply', h7, so _ (by omega)]; omega
    have h9 : collatzStep^[9] (256 * k + 219) = 648 * k + 557 := by
      rw [Function.iterate_succ_apply', h8, se _ (by omega)]; omega
    have h10 : collatzStep^[10] (256 * k + 219) = 1944 * k + 1672 := by
      rw [Function.iterate_succ_apply', h9, so _ (by omega)]; omega
    have h11 : collatzStep^[11] (256 * k + 219) = 972 * k + 836 := by
      rw [Function.iterate_succ_apply', h10, se _ (by omega)]; omega
    have h12 : collatzStep^[12] (256 * k + 219) = 486 * k + 418 := by
      rw [Function.iterate_succ_apply', h11, se _ (by omega)]; omega
    refine ⟨13, by norm_num, by norm_num, ?_⟩
    have hsub : ({1, 3, 4, 6, 8, 10, 11, 12} : Finset ℕ) ⊆ (Finset.range 13).filter
        (fun i => collatzStep^[i] (256 * k + 219) % 2 = 0) := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rw [Finset.mem_filter, Finset.mem_range]
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨by norm_num, by rw [h1]; omega⟩
      · exact ⟨by norm_num, by rw [h3]; omega⟩
      · exact ⟨by norm_num, by rw [h4]; omega⟩
      · exact ⟨by norm_num, by rw [h6]; omega⟩
      · exact ⟨by norm_num, by rw [h8]; omega⟩
      · exact ⟨by norm_num, by rw [h10]; omega⟩
      · exact ⟨by norm_num, by rw [h11]; omega⟩
      · exact ⟨by norm_num, by rw [h12]; omega⟩
    have hc := Finset.card_le_card hsub
    have hE : ({1, 3, 4, 6, 8, 10, 11, 12} : Finset ℕ).card = 8 := by decide
    omega
