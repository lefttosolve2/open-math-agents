import OMAStatements.S_mo_319719
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_319719.main := by
  have hnn : ∀ k : ℕ, (0 : ℚ) ≤ harmonic k := by
    intro k
    unfold harmonic
    exact Finset.sum_nonneg fun i _ => by positivity
  have hmono : StrictMono (fun k : ℕ => ((k : ℚ) + 1) * harmonic k) := by
    apply strictMono_nat_of_lt_succ
    intro k
    show ((k : ℚ) + 1) * harmonic k < (((k + 1 : ℕ) : ℚ) + 1) * harmonic (k + 1)
    rw [harmonic_succ]
    push_cast
    have e : ((k : ℚ) + 1 + 1) * (harmonic k + ((k : ℚ) + 1)⁻¹) =
        ((k : ℚ) + 1) * harmonic k + (harmonic k + ((k : ℚ) + 1 + 1) * ((k : ℚ) + 1)⁻¹) := by
      ring
    rw [e]
    have h2 : 0 < ((k : ℚ) + 1 + 1) * ((k : ℚ) + 1)⁻¹ := by positivity
    linarith [hnn k]
  refine ⟨hmono, fun c n m hn hm => ?_⟩
  have hn1 : ((n : ℚ) + 1) ≠ 0 := by positivity
  have hm1 : ((m : ℚ) + 1) ≠ 0 := by positivity
  apply hmono.injective
  show ((n : ℚ) + 1) * harmonic n = ((m : ℚ) + 1) * harmonic m
  rw [hn, hm]
  field_simp
