import OMAStatements.S_mo_490637
import Mathlib

open OMA.S_mo_490637 in
theorem OMA.key_mo490637 : ∀ n ∈ Finset.Icc 7 150,
    (∑ k ∈ Finset.Icc 1 (n/3), (2*k-1).descFactorial k / k.factorial * ((n-2*k).descFactorial k / k.factorial)) ≤
    2 * ∑ k ∈ Finset.Icc 1 (n/3), (2*k-1).descFactorial k / k.factorial * ((n-1-2*k).descFactorial k / k.factorial) := by
  decide +kernel

open OMA.S_mo_490637 in
theorem OMA.solution : type_of% @OMA.S_mo_490637.main := by
  intro n hn
  have hk := OMA.key_mo490637 n hn
  simp only [← Nat.choose_eq_descFactorial_div_factorial] at hk
  have hm : 1 ≤ n / 3 := by simp only [Finset.mem_Icc] at hn; omega
  have hD : (0:ℚ) < ∑ k ∈ Finset.Icc 1 (n/3), w k := by
    apply lt_of_lt_of_le (b := w 1)
    · simp [w]
    · exact Finset.single_le_sum (f := w) (fun i _ => by simp [w]) (by simp [hm])
  unfold E
  rw [ge_iff_le, ← mul_div_assoc, div_le_div_iff_of_pos_right hD]
  have := (Nat.cast_le (α := ℚ)).mpr hk
  push_cast at this
  simpa [w, Finset.mul_sum] using this
