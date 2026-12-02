import OMAReductions.R_oeis_a289194_R1
import Mathlib

-- Step oeis-a289194.R1.H1: hypothesis H1 of reduction oeis-a289194.R1
-- Credit: @mr-lock
-- Each term is pinned down by IsLeast: the claimed value is admissible (all bits checked below a
-- power of two), and every smaller candidate is an earlier term or leaves an explicit isolated 1.

namespace A289194Cert
open OMA.S_oeis_a289194

theorem noiso_of (x B : ℕ) (hB : x < 2 ^ B)
    (h : ∀ i < B, x.testBit i = true → (x.testBit (i + 1) = true ∨ (0 < i ∧ x.testBit (i - 1) = true))) :
    NoIsolatedOne x := by
  intro i hi
  by_cases hiB : i < B
  · exact h i hiB hi
  · have : x < 2 ^ i := lt_of_lt_of_le hB (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [Nat.testBit_eq_false_of_lt this] at hi
    exact absurd hi (by decide)

theorem not_noiso (x i : ℕ) (h1 : x.testBit i = true) (h2 : x.testBit (i + 1) = false)
    (h3 : i = 0 ∨ x.testBit (i - 1) = false) : ¬ NoIsolatedOne x := by
  intro h
  rcases h i h1 with h4 | ⟨h5, h6⟩
  · rw [h2] at h4; exact absurd h4 (by decide)
  · rcases h3 with h3 | h3
    · omega
    · rw [h3] at h6; exact absurd h6 (by decide)

theorem pin {S : Set ℕ} {v w : ℕ} (hv : v ∈ S) (hlt : ∀ m < v, m ∉ S) (h : IsLeast S w) : w = v :=
  h.unique ⟨hv, fun m hm => not_lt.mp (fun hl => hlt m hl hm)⟩

end A289194Cert

open OMA.S_oeis_a289194 A289194Cert in
theorem OMA.solution : OMA.R_oeis_a289194_R1.H1 := by
  intro a ⟨h0, hS⟩
  have h1 : a 1 = 3 := by
    refine pin ?_ ?_ (hS 0)
    · refine ⟨by norm_num, ?_, ?_⟩
      · intro k hk
        interval_cases k <;> simp only [h0] <;> decide
      · rw [h0]; exact noiso_of _ 3 (by norm_num) (by decide)
    · rintro m hm ⟨hpos, hdist, hno⟩
      rw [h0] at hno
      interval_cases m
      · exact hdist 0 (by norm_num) h0
      · exact not_noiso _ 1 (by decide) (by decide) (Or.inr (by decide)) hno
  have h2 : a 2 = 2 := by
    refine pin ?_ ?_ (hS 1)
    · refine ⟨by norm_num, ?_, ?_⟩
      · intro k hk
        interval_cases k <;> simp only [h0, h1] <;> decide
      · rw [h1]; exact noiso_of _ 4 (by norm_num) (by decide)
    · rintro m hm ⟨hpos, hdist, hno⟩
      rw [h1] at hno
      interval_cases m
      · exact hdist 0 (by norm_num) h0
  have h3 : a 3 = 6 := by
    refine pin ?_ ?_ (hS 2)
    · refine ⟨by norm_num, ?_, ?_⟩
      · intro k hk
        interval_cases k <;> simp only [h0, h1, h2] <;> decide
      · rw [h2]; exact noiso_of _ 5 (by norm_num) (by decide)
    · rintro m hm ⟨hpos, hdist, hno⟩
      rw [h2] at hno
      interval_cases m
      · exact hdist 0 (by norm_num) h0
      · exact hdist 2 (by norm_num) h2
      · exact hdist 1 (by norm_num) h1
      · exact not_noiso _ 3 (by decide) (by decide) (Or.inr (by decide)) hno
      · exact not_noiso _ 1 (by decide) (by decide) (Or.inr (by decide)) hno
  have h4 : a 4 = 4 := by
    refine pin ?_ ?_ (hS 3)
    · refine ⟨by norm_num, ?_, ?_⟩
      · intro k hk
        interval_cases k <;> simp only [h0, h1, h2, h3] <;> decide
      · rw [h3]; exact noiso_of _ 6 (by norm_num) (by decide)
    · rintro m hm ⟨hpos, hdist, hno⟩
      rw [h3] at hno
      interval_cases m
      · exact hdist 0 (by norm_num) h0
      · exact hdist 2 (by norm_num) h2
      · exact hdist 1 (by norm_num) h1
  have h5 : a 5 = 7 := by
    refine pin ?_ ?_ (hS 4)
    · refine ⟨by norm_num, ?_, ?_⟩
      · intro k hk
        interval_cases k <;> simp only [h0, h1, h2, h3, h4] <;> decide
      · rw [h4]; exact noiso_of _ 6 (by norm_num) (by decide)
    · rintro m hm ⟨hpos, hdist, hno⟩
      rw [h4] at hno
      interval_cases m
      · exact hdist 0 (by norm_num) h0
      · exact hdist 2 (by norm_num) h2
      · exact hdist 1 (by norm_num) h1
      · exact hdist 4 (by norm_num) h4
      · exact not_noiso _ 2 (by decide) (by decide) (Or.inr (by decide)) hno
      · exact hdist 3 (by norm_num) h3
  have h6 : a 6 = 8 := by
    refine pin ?_ ?_ (hS 5)
    · refine ⟨by norm_num, ?_, ?_⟩
      · intro k hk
        interval_cases k <;> simp only [h0, h1, h2, h3, h4, h5] <;> decide
      · rw [h5]; exact noiso_of _ 7 (by norm_num) (by decide)
    · rintro m hm ⟨hpos, hdist, hno⟩
      rw [h5] at hno
      interval_cases m
      · exact hdist 0 (by norm_num) h0
      · exact hdist 2 (by norm_num) h2
      · exact hdist 1 (by norm_num) h1
      · exact hdist 4 (by norm_num) h4
      · exact not_noiso _ 5 (by decide) (by decide) (Or.inr (by decide)) hno
      · exact hdist 3 (by norm_num) h3
      · exact hdist 5 (by norm_num) h5
  have h7 : a 7 = 12 := by
    refine pin ?_ ?_ (hS 6)
    · refine ⟨by norm_num, ?_, ?_⟩
      · intro k hk
        interval_cases k <;> simp only [h0, h1, h2, h3, h4, h5, h6] <;> decide
      · rw [h6]; exact noiso_of _ 8 (by norm_num) (by decide)
    · rintro m hm ⟨hpos, hdist, hno⟩
      rw [h6] at hno
      interval_cases m
      · exact hdist 0 (by norm_num) h0
      · exact hdist 2 (by norm_num) h2
      · exact hdist 1 (by norm_num) h1
      · exact hdist 4 (by norm_num) h4
      · exact not_noiso _ 3 (by decide) (by decide) (Or.inr (by decide)) hno
      · exact hdist 3 (by norm_num) h3
      · exact hdist 5 (by norm_num) h5
      · exact hdist 6 (by norm_num) h6
      · exact not_noiso _ 3 (by decide) (by decide) (Or.inr (by decide)) hno
      · exact not_noiso _ 4 (by decide) (by decide) (Or.inr (by decide)) hno
      · exact not_noiso _ 6 (by decide) (by decide) (Or.inr (by decide)) hno
  have h8 : a 8 = 5 := by
    refine pin ?_ ?_ (hS 7)
    · refine ⟨by norm_num, ?_, ?_⟩
      · intro k hk
        interval_cases k <;> simp only [h0, h1, h2, h3, h4, h5, h6, h7] <;> decide
      · rw [h7]; exact noiso_of _ 7 (by norm_num) (by decide)
    · rintro m hm ⟨hpos, hdist, hno⟩
      rw [h7] at hno
      interval_cases m
      · exact hdist 0 (by norm_num) h0
      · exact hdist 2 (by norm_num) h2
      · exact hdist 1 (by norm_num) h1
      · exact hdist 4 (by norm_num) h4
  have h9 : a 9 = 11 := by
    refine pin ?_ ?_ (hS 8)
    · refine ⟨by norm_num, ?_, ?_⟩
      · intro k hk
        interval_cases k <;> simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8] <;> decide
      · rw [h8]; exact noiso_of _ 7 (by norm_num) (by decide)
    · rintro m hm ⟨hpos, hdist, hno⟩
      rw [h8] at hno
      interval_cases m
      · exact hdist 0 (by norm_num) h0
      · exact hdist 2 (by norm_num) h2
      · exact hdist 1 (by norm_num) h1
      · exact hdist 4 (by norm_num) h4
      · exact hdist 8 (by norm_num) h8
      · exact hdist 3 (by norm_num) h3
      · exact hdist 5 (by norm_num) h5
      · exact hdist 6 (by norm_num) h6
      · exact not_noiso _ 0 (by decide) (by decide) (Or.inl rfl) hno
      · exact not_noiso _ 1 (by decide) (by decide) (Or.inr (by decide)) hno
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
