import OMAStatements.S_mo_416266
import Mathlib

-- Credit: @Oceanswave

/-!
# Order lower bound for finite groups containing subgroups of orders |E8| and |B8|

By Lagrange's theorem, both `696729600` and `10321920` divide `Nat.card G`, while `0 < Nat.card G`.
Since `lcm(696729600, 10321920) = 1393459200`, it follows that `1393459200 ≤ Nat.card G`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_416266.main := by
  intro G _ _ H K hH hK
  have h1 : 696729600 ∣ Nat.card G := by
    have h := Subgroup.card_subgroup_dvd_card H
    rw [hH] at h
    exact h
  have h2 : 10321920 ∣ Nat.card G := by
    have h := Subgroup.card_subgroup_dvd_card K
    rw [hK] at h
    exact h
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h2
  have hpos : 0 < Nat.card G := Nat.card_pos_iff.mpr ⟨⟨1⟩, inferInstance⟩
  omega
