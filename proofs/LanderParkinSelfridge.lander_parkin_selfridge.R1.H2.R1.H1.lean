import OMAReductions.R_LanderParkinSelfridge_lander_parkin_selfridge_R1_H2_R1
import Mathlib

-- Step LanderParkinSelfridge.lander_parkin_selfridge.R1.H2.R1.H1: hypothesis H1 of reduction LanderParkinSelfridge.lander_parkin_selfridge.R1.H2.R1
-- Credit: @ryanchard

/-- Descent on the sum of the left-hand terms: a common prime factor can be divided out. -/
lemma lps_core
    (h2 : ∀ (k n m : ℕ) (x : Fin n → ℕ) (y : Fin m → ℕ), 5 ≤ k →
      0 < n → n ≤ m → n + m < k →
      (∀ i, 0 < x i) → (∀ j, 0 < y j) → (∀ i j, x i ≠ y j) →
      (∀ p : ℕ, p.Prime → (∃ i, ¬ p ∣ x i) ∨ (∃ j, ¬ p ∣ y j)) →
      ∑ i, x i ^ k ≠ ∑ j, y j ^ k) :
    ∀ (S k n m : ℕ) (x : Fin n → ℕ) (y : Fin m → ℕ), ∑ i, x i = S → 5 ≤ k →
      0 < n → n ≤ m → n + m < k →
      (∀ i, 0 < x i) → (∀ j, 0 < y j) → (∀ i j, x i ≠ y j) →
      ∑ i, x i ^ k = ∑ j, y j ^ k → False := by
  intro S
  induction S using Nat.strong_induction_on with
  | _ S ih =>
    intro k n m x y hS hk hn hnm hlt hx hy hxy heq
    by_cases hprim : ∀ p : ℕ, p.Prime → (∃ i, ¬ p ∣ x i) ∨ (∃ j, ¬ p ∣ y j)
    · exact h2 k n m x y hk hn hnm hlt hx hy hxy hprim heq
    · push Not at hprim
      obtain ⟨p, hp, hpx, hpy⟩ := hprim
      have hp0 : 0 < p := hp.pos
      set x' : Fin n → ℕ := fun i => x i / p with hx'
      set y' : Fin m → ℕ := fun j => y j / p with hy'
      have ex : ∀ i, x i = p * x' i := fun i => (Nat.mul_div_cancel' (hpx i)).symm
      have ey : ∀ j, y j = p * y' j := fun j => (Nat.mul_div_cancel' (hpy j)).symm
      have hx'p : ∀ i, 0 < x' i := by
        intro i; have := hx i; rw [ex i] at this; exact Nat.pos_of_mul_pos_left this
      have hy'p : ∀ j, 0 < y' j := by
        intro j; have := hy j; rw [ey j] at this; exact Nat.pos_of_mul_pos_left this
      have hxy' : ∀ i j, x' i ≠ y' j := by
        intro i j h; apply hxy i j; rw [ex i, ey j, h]
      have heq' : ∑ i, x' i ^ k = ∑ j, y' j ^ k := by
        have e1 : ∑ i, x i ^ k = p ^ k * ∑ i, x' i ^ k := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [ex i, mul_pow]
        have e2 : ∑ j, y j ^ k = p ^ k * ∑ j, y' j ^ k := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by rw [ey j, mul_pow]
        rw [e1, e2] at heq
        exact Nat.eq_of_mul_eq_mul_left (pow_pos hp0 k) heq
      have hsum : ∑ i, x i = p * ∑ i, x' i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => ex i
      have hpos' : 0 < ∑ i, x' i :=
        Finset.sum_pos (fun i _ => hx'p i) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      have hlt' : ∑ i, x' i < S := by
        rw [← hS, hsum]
        have := hp.two_le
        nlinarith
      exact ih _ hlt' k n m x' y' rfl hk hn hnm hlt hx'p hy'p hxy' heq'

theorem OMA.solution : OMA.R_LanderParkinSelfridge_lander_parkin_selfridge_R1_H2_R1.H1 := by
  intro h2 k n m x y hk hn hm hx hy hxy heq
  by_contra hc
  push Not at hc
  rcases le_total n m with hnm | hmn
  · exact lps_core h2 _ k n m x y rfl hk hn hnm hc hx hy hxy heq
  · exact lps_core h2 _ k m n y x rfl hk hm hmn (by omega) hy hx
      (fun j i h => hxy i j h.symm) heq.symm
