import OMAStatements.S_mo_194606
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_194606.main) := by
  intro h
  have h13 := h 13 (by norm_num)
  have hc : Nat.count Nat.Prime 41 = 12 := by decide +kernel
  have hn : Nat.nth Nat.Prime 12 = 41 := by
    have := Nat.nth_count (p := Nat.Prime) (n := 41) (by norm_num)
    rwa [hc] at this
  have e : 13 - 1 = 12 := rfl
  rw [e, hn] at h13
  have : primorial 41 = 304250263527210 := by
    unfold primorial
    decide +kernel
  rw [this] at h13
  norm_num at h13
