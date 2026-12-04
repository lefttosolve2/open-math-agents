import OMAReductions.R_oeis_a356037_R1
import Mathlib

/-!
# Step `oeis-a356037.R1.H2`: Pollock's Tetrahedral Lower Bound (`Enough m → 5 ≤ m`)
-/

theorem OMA.solution : OMA.R_oeis_a356037_R1.H2 := by
  unfold OMA.R_oeis_a356037_R1.H2 OMA.S_oeis_a356037.Enough
  intro m hm
  simp only [Set.mem_setOf_eq] at hm
  by_contra hlt
  obtain ⟨x, hxsum⟩ := hm 17
  have hbound : ∀ i : Fin m, x i < 6 := by
    intro i
    by_contra hge
    have h6 : 6 ≤ x i := by omega
    have hch : (6 : ℕ).choose 3 ≤ (x i).choose 3 := Nat.choose_le_choose 3 h6
    have hle : (x i).choose 3 ≤ ∑ j : Fin m, (x j).choose 3 :=
      Finset.single_le_sum (f := fun j : Fin m => (x j).choose 3)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have h20 : (6 : ℕ).choose 3 = 20 := by decide
    omega
  have hno : ∀ k : Fin 5, ∀ y : Fin k.val → Fin 6,
      (∑ i : Fin k.val, (y i).val.choose 3) ≠ 17 := by
    decide +kernel
  exact hno ⟨m, by omega⟩ (fun i => ⟨x i, hbound i⟩) hxsum
