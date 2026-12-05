import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R1_H1_R1_H2_R1
import Mathlib

open EllipticCurveRank

theorem OMA.solution : OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro P _ H
  classical
  have hfin : {d ∈ RatEllipticCurve.twistIndexLE H | Squarefree d ∧ P d}.Finite :=
    (Set.finite_Icc (-(H:ℤ)) H).subset (fun _ h ↦ abs_le.mp h.1.2)
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard_of_injOn (fun a : ℕ ↦ ((a / 4 : ℕ) : ℤ)) ?_ ?_ hfin
  · intro a ha
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at ha
    obtain ⟨⟨h1, h2⟩, h4, hsq, -, hP⟩ := ha
    have hpos : 0 < a / 4 := by omega
    have hle : a / 4 ≤ H := by omega
    show ((a / 4 : ℕ) : ℤ) ∈ RatEllipticCurve.twistIndexLE H ∧
      Squarefree ((a / 4 : ℕ) : ℤ) ∧ P ((a / 4 : ℕ) : ℤ)
    refine ⟨?_, Int.squarefree_natCast.mpr hsq, hP⟩
    show ((a / 4 : ℕ) : ℤ) ≠ 0 ∧ |((a / 4 : ℕ) : ℤ)| ≤ (H : ℤ)
    refine ⟨?_, ?_⟩
    · exact_mod_cast hpos.ne'
    · rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast hle
  · intro a ha b hb hab
    rw [Finset.mem_coe, Finset.mem_filter] at ha hb
    have hab' : ((a / 4 : ℕ) : ℤ) = ((b / 4 : ℕ) : ℤ) := hab
    have h3 : a / 4 = b / 4 := by exact_mod_cast hab'
    omega
