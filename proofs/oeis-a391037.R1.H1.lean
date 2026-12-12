import OMAReductions.R_oeis_a391037_R1
import Mathlib

open OMA.S_oeis_a391037

def L := [1, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a391037_R1.H1 := by
  have hL : ∀ x ∈ L, OneOrOddPrime x := by simp [L, OneOrOddPrime]; norm_num
  intro c hc n h1 h2
  have := (by decide +kernel : ∀ c ∈ [1, 5, 7], ∀ n < 513, 0 < n → L.any fun p => L.any fun q => L.any fun r => L.any fun s => n == c * ((p - 1) / 2) ^ 4 + (q - 1) ^ 2 / 2 + (r - 1) ^ 2 / 4 + (s + 1) ^ 2 / 4) c (by simpa using hc) n (by omega) h1
  simp only [List.any_eq_true, beq_iff_eq] at this
  obtain ⟨p, a, q, b, r, d, s, e, w⟩ := this
  exact ⟨p, q, r, s, hL p a, hL q b, hL r d, hL s e, w⟩
