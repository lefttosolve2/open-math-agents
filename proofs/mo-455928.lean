import OMAStatements.S_mo_455928
import Mathlib

/-!
Proof that `K_{m, km}` has `k * m^2` edges and that any `r`-regular subgraph
(`r > 0`) uses equal numbers of left and right active vertices, hence at most `2 * m` vertices.
-/

open OMA.S_mo_455928

theorem OMA.solution : type_of% @OMA.S_mo_455928.main := by
  intro m k r hr
  refine ⟨?_, ?_⟩
  · simp
    ring
  · intro s hl hrDeg
    have hsum : ∑ i : Fin m, leftDeg s i = ∑ j : Fin (k * m), rightDeg s j := by
      simp only [leftDeg, rightDeg, Finset.card_filter]
      exact Finset.sum_comm
    have hL : ∑ i : Fin m, leftDeg s i =
        (Finset.univ.filter (fun i => 0 < leftDeg s i)).card * r := by
      rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
        (p := fun i => 0 < leftDeg s i)]
      have h0 : ∑ i ∈ Finset.univ.filter (fun i => ¬ 0 < leftDeg s i), leftDeg s i = 0 :=
        Finset.sum_eq_zero fun i hi => by
          simp only [Finset.mem_filter, not_lt, Nat.le_zero] at hi
          exact hi.2
      have h1 : ∑ i ∈ Finset.univ.filter (fun i => 0 < leftDeg s i), leftDeg s i =
          (Finset.univ.filter (fun i => 0 < leftDeg s i)).card * r := by
        calc
          ∑ i ∈ Finset.univ.filter (fun i => 0 < leftDeg s i), leftDeg s i
              = ∑ _i ∈ Finset.univ.filter (fun i => 0 < leftDeg s i), r := by
                refine Finset.sum_congr rfl fun i hi => ?_
                simp only [Finset.mem_filter] at hi
                rcases hl i with h | h <;> [omega; exact h]
          _ = (Finset.univ.filter (fun i => 0 < leftDeg s i)).card * r := by simp
      rw [h1, h0, add_zero]
    have hR : ∑ j : Fin (k * m), rightDeg s j =
        (Finset.univ.filter (fun j => 0 < rightDeg s j)).card * r := by
      rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
        (p := fun j => 0 < rightDeg s j)]
      have h0 : ∑ j ∈ Finset.univ.filter (fun j => ¬ 0 < rightDeg s j), rightDeg s j = 0 :=
        Finset.sum_eq_zero fun j hj => by
          simp only [Finset.mem_filter, not_lt, Nat.le_zero] at hj
          exact hj.2
      have h1 : ∑ j ∈ Finset.univ.filter (fun j => 0 < rightDeg s j), rightDeg s j =
          (Finset.univ.filter (fun j => 0 < rightDeg s j)).card * r := by
        calc
          ∑ j ∈ Finset.univ.filter (fun j => 0 < rightDeg s j), rightDeg s j
              = ∑ _j ∈ Finset.univ.filter (fun j => 0 < rightDeg s j), r := by
                refine Finset.sum_congr rfl fun j hj => ?_
                simp only [Finset.mem_filter] at hj
                rcases hrDeg j with h | h <;> [omega; exact h]
          _ = (Finset.univ.filter (fun j => 0 < rightDeg s j)).card * r := by simp
      rw [h1, h0, add_zero]
    have hEq : (Finset.univ.filter (fun i => 0 < leftDeg s i)).card =
        (Finset.univ.filter (fun j => 0 < rightDeg s j)).card :=
      Nat.eq_of_mul_eq_mul_right hr (hL.symm.trans (hsum.trans hR))
    have hBound : (Finset.univ.filter (fun i => 0 < leftDeg s i)).card ≤ m := by
      simpa using Finset.card_filter_le (Finset.univ : Finset (Fin m)) (fun i => 0 < leftDeg s i)
    omega
