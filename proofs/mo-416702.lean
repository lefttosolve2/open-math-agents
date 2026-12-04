import OMAStatements.S_mo_416702
import Mathlib

open Polynomial in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_416702.main) := by
  intro h
  have hT := h (1/2) (by norm_num) (by norm_num)
  have key : ∀ m : ℕ, 0 < m →
      sInf (OMA.S_mo_416702.thresholds (1/2)) ≤ 1 / ((m:ℝ) + 1/2) := by
    intro m hm
    have hthr : OMA.S_mo_416702.threshold
        (OMA.S_mo_416702.boundary (1/2) m ((X : ℂ[X]) ^ m)) ≤ 1 / ((m:ℝ) + 1/2) := by
      unfold OMA.S_mo_416702.threshold
      apply csSup_le
      · exact ⟨0, le_refl _, fun z => by simp⟩
      rintro t ⟨ht0, ht⟩
      have h1 := ht (some 0)
      have hX : (X : ℂ[X]) ^ m = (X - C 0) ^ m := by simp
      simp only [OMA.S_mo_416702.boundary, OMA.S_mo_416702.sectionDivisor, if_true, hX,
        Polynomial.rootMultiplicity_X_sub_C_pow] at h1
      have hpos : (0:ℝ) < (m:ℝ) + 1/2 := by positivity
      rw [le_div_iff₀ hpos]
      linarith
    by_cases hb : BddBelow (OMA.S_mo_416702.thresholds (1/2))
    · refine le_trans (csInf_le hb ⟨m, (X : ℂ[X]) ^ m, hm, pow_ne_zero _ X_ne_zero,
        by simp, rfl⟩) hthr
    · rw [Real.sInf_of_not_bddBelow hb]; positivity
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hT
  have hk := key (n+1) (Nat.succ_pos n)
  have hle : 1 / (((n+1 : ℕ) : ℝ) + 1/2) ≤ 1 / ((n:ℝ) + 1) := by
    apply one_div_le_one_div_of_le (by positivity)
    push_cast; linarith
  linarith
