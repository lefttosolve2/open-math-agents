import OMAStatements.S_mo_480027
import Mathlib
open OMA.S_mo_480027
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_480027.main) := by
  classical
  rintro ⟨c,hc,N,h⟩
  have hs : s 0 = 1 := by
    have hh := Nat.nth_count (p := fun n : ℕ => 0 < n ∧ Squarefree n) (n := 1) (by simp)
    simp [Nat.count_succ] at hh
    simp [s, hh]
  let R := N+1
  let f (a : Fin N → Fin (R+1)) := Int.fract (∑ i : Fin N, (a i : ℕ) * s i.succ)
  have sub : values R (N+1) ⊆ Finset.univ.image f := by
    intro x hx
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
    apply Finset.mem_image.mpr
    refine ⟨fun i => a i.succ, Finset.mem_univ _, ?_⟩
    simp [f, Fin.sum_univ_succ, hs, Int.fract_natCast_add]
  have bound := (Finset.card_le_card sub).trans Finset.card_image_le
  simp at bound
  have H := h R (N+1) (by dsimp [R]; omega) (by omega) (by dsimp [R]; omega) (by omega)
  have B : ((values R (N+1)).card : ℝ) ≤ ((R+1 : ℕ) : ℝ)^N := by exact_mod_cast bound
  have H' := H.trans B
  rw [pow_succ, ← mul_assoc, mul_right_comm] at H'
  have P : 0 < ((R+1 : ℕ) : ℝ)^N := by positivity
  have L := le_of_mul_le_mul_right (show (c * ((R+1 : ℕ) : ℝ)) * ((R+1 : ℕ) : ℝ)^N ≤ 1 * ((R+1 : ℕ) : ℝ)^N by simpa using H') P
  push_cast at L
  have : (1:ℝ) ≤ R := by exact_mod_cast (show 1 ≤ R by dsimp [R]; omega)
  nlinarith [mul_nonneg (show 0 ≤ c by linarith) (show 0 ≤ (R:ℝ)-1 by linarith)]