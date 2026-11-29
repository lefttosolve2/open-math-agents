import OMAStatements.S_oeis_a048896
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a048896.main) := by
  intro h
  have h1 := h.2.2 1
  have ha : (OMA.S_oeis_a048896.a 1 : ℤ) = 1 := by
    simp [OMA.S_oeis_a048896.a, OMA.S_oeis_a048896.wt]
  rw [ha] at h1
  have hs : (∑ k ∈ Finset.Icc (1 : ℕ) (1 + 1),
          ((k : ℚ) ^ 2 / ((Nat.factorial (1 + 2 - k) : ℚ) * (Nat.factorial (1 + 2 + k) : ℚ))))
        = (13 / 240 : ℚ) := by
    decide +kernel
  rw [hs] at h1
  have : (13 / 240 : ℚ).num = 13 := by decide +kernel
  rw [this] at h1
  norm_num at h1
