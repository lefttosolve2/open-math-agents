import OMAReductions.R_oeis_a356037_R1
import Mathlib

namespace OMA.Aux_oeis_a356037_R1_H2

/-- A tetrahedral number is 0, 1, 4, 10 or at least 20. -/
lemma tet (k : ℕ) :
    k.choose 3 = 0 ∨ k.choose 3 = 1 ∨ k.choose 3 = 4 ∨ k.choose 3 = 10 ∨ 20 ≤ k.choose 3 := by
  rcases Nat.lt_or_ge k 6 with h | h
  · interval_cases k <;> simp [Nat.choose]
  · have := Nat.choose_le_choose 3 h
    have h6 : Nat.choose 6 3 = 20 := by decide
    omega

end OMA.Aux_oeis_a356037_R1_H2

open OMA.S_oeis_a356037 OMA.Aux_oeis_a356037_R1_H2 in
theorem OMA.solution : OMA.R_oeis_a356037_R1.H2 := by
  intro x hx
  by_contra hlt
  have hx4 : x < 5 := by omega
  obtain ⟨f, hf⟩ := hx 17
  interval_cases x
  · simp at hf
  · simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at hf
    have h0 := tet (f 0)
    omega
  · simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at hf
    have h0 := tet (f 0)
    have h1 := tet (f (Fin.succ 0))
    omega
  · simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at hf
    have h0 := tet (f 0)
    have h1 := tet (f (Fin.succ 0))
    have h2 := tet (f (Fin.succ (Fin.succ 0)))
    omega
  · simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at hf
    have h0 := tet (f 0)
    have h1 := tet (f (Fin.succ 0))
    have h2 := tet (f (Fin.succ (Fin.succ 0)))
    have h3 := tet (f (Fin.succ (Fin.succ (Fin.succ 0))))
    omega
