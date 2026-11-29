import OMAReductions.R_oeis_a398768_R1_H1_R1
import Mathlib

-- Step oeis-a398768.R1.H1.R1.H2: hypothesis H2 of reduction oeis-a398768.R1.H1.R1
-- Credit: @nerd27dk
-- H2 := ∀ k : ℕ, k % 2 = 1 →     (∀ d ∈ Nat.digits 10 k, d = 3 ∨ d = 5 ∨ d = 7 ∨ d = 9) → 5 ∈ Nat.digits 10 k →     Odd (Nat.digits 10 k).length → k % 10 ≠ 5 → ¬ ((Nat.digits 10 k).prod * (Nat.digits 10 k).sum) ∣ k

theorem OMA.solution : OMA.R_oeis_a398768_R1_H1_R1.H2 := by
  intro k hodd _hdig h5 _hlen hlast hdiv
  have aux : ∀ l : List ℕ, 5 ∈ l → 5 ∣ l.prod := by
    intro l
    induction l with
    | nil => intro h; simp at h
    | cons a t ih =>
      intro h
      simp only [List.prod_cons, List.mem_cons] at h ⊢
      rcases h with rfl | h
      · exact dvd_mul_right 5 _
      · exact dvd_mul_of_dvd_right (ih h) a
  have h5prod : 5 ∣ (Nat.digits 10 k).prod := aux _ h5
  have h5ps : 5 ∣ (Nat.digits 10 k).prod * (Nat.digits 10 k).sum :=
    dvd_mul_of_dvd_left h5prod _
  have h5k : 5 ∣ k := dvd_trans h5ps hdiv
  omega
