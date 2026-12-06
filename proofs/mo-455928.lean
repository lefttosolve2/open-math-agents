import OMAStatements.S_mo_455928
import Mathlib

open OMA.S_mo_455928 in
theorem OMA.solution : type_of% @OMA.S_mo_455928.main := by
  intro m k r hr
  refine ⟨?_, ?_⟩
  · rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    ring
  · intro s hL hR
    have hsum : (∑ i, leftDeg s i) = ∑ j, rightDeg s j := by
      unfold leftDeg rightDeg
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    have hLs : (∑ i, leftDeg s i) =
        (Finset.univ.filter (fun i => 0 < leftDeg s i)).card * r := by
      have e : (∑ i, leftDeg s i) =
          ∑ i ∈ Finset.univ.filter (fun i => 0 < leftDeg s i), r := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl ?_
        intro i _
        rcases hL i with h | h <;> simp [h, hr]
      rw [e, Finset.sum_const, smul_eq_mul]
    have hRs : (∑ j, rightDeg s j) =
        (Finset.univ.filter (fun j => 0 < rightDeg s j)).card * r := by
      have e : (∑ j, rightDeg s j) =
          ∑ j ∈ Finset.univ.filter (fun j => 0 < rightDeg s j), r := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl ?_
        intro j _
        rcases hR j with h | h <;> simp [h, hr]
      rw [e, Finset.sum_const, smul_eq_mul]
    have heq : (Finset.univ.filter (fun i => 0 < leftDeg s i)).card =
        (Finset.univ.filter (fun j => 0 < rightDeg s j)).card := by
      have := hLs.symm.trans (hsum.trans hRs)
      exact Nat.eq_of_mul_eq_mul_right hr this
    have hle : (Finset.univ.filter (fun i => 0 < leftDeg s i)).card ≤ m := by
      calc _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_filter_le _ _
        _ = m := by simp
    omega
