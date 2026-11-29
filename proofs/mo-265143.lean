import OMAStatements.S_mo_265143
import Mathlib

open OMA.S_mo_265143

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_265143.main) := by
  intro h
  let x : Fin 3 → Bool := fun i => decide (i = 0)
  let y1 : Fin 3 → Bool := fun i => decide (i = 1)
  let y2 : Fin 3 → Bool := fun i => decide (i = 2)
  let B : Finset (Fin 3 → Bool) := {x, y1, y2}
  have h1 : ∀ v ∈ B, 1 ≤ wt v ∧ wt v ≤ 3 - 1 := by
    intro v hv
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> decide
  have h2 : ∀ u ∈ B, ∀ v ∈ B, hammingDist u v ≤ 2 := by
    intro u hu v hv
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> decide
  have hx : x ∈ B := by simp [B]
  have hne : (B.erase x).Nonempty := ⟨y1, by
    refine Finset.mem_erase.mpr ⟨?_, by simp [B]⟩
    intro heq
    have := congrFun heq 0
    simp [x, y1] at this⟩
  have hbound := h 3 2 B h1 h2 x hx hne
  have hZ : (Z B x 1).card = 2 := by decide
  have hwx : wt x = 1 := by decide
  have hsup : (B.erase x).sup wt = 1 := by
    refine le_antisymm (Finset.sup_le fun v hv => ?_) ?_
    · have hvB := Finset.mem_of_mem_erase hv
      simp only [B, Finset.mem_insert, Finset.mem_singleton] at hvB
      rcases hvB with rfl | rfl | rfl <;> decide
    · have hy1 : y1 ∈ B.erase x := Finset.mem_erase.mpr
        ⟨fun heq => by have := congrFun heq 0; simp [x, y1] at this, by simp [B]⟩
      have hle := Finset.le_sup (f := wt) hy1
      have hwy1 : wt y1 = 1 := by decide
      simpa [hwy1] using hle
  rw [hZ, hwx, hsup] at hbound
  norm_num at hbound
