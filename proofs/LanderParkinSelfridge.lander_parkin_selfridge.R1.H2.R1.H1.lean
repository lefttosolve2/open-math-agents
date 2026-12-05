import OMAReductions.R_LanderParkinSelfridge_lander_parkin_selfridge_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_LanderParkinSelfridge_lander_parkin_selfridge_R1_H2_R1.H1 := by
  intro hP k n m x y hk hn hm hx hy hxy heq
  by_contra hlt
  have main : ∀ (n m : ℕ) (x : Fin n → ℕ) (y : Fin m → ℕ), 0 < n → n ≤ m → n + m < k →
      (∀ i, 0 < x i) → (∀ j, 0 < y j) → (∀ i j, x i ≠ y j) →
      ∑ i, x i ^ k = ∑ j, y j ^ k → False := by
    intro n m x y hn hnm hlt hx hy hxy heq
    have hgx : ∀ i, Nat.gcd (Finset.univ.gcd x) (Finset.univ.gcd y) ∣ x i := fun i =>
      (Nat.gcd_dvd_left _ _).trans (Finset.gcd_dvd (Finset.mem_univ i))
    have hgy : ∀ j, Nat.gcd (Finset.univ.gcd x) (Finset.univ.gcd y) ∣ y j := fun j =>
      (Nat.gcd_dvd_right _ _).trans (Finset.gcd_dvd (Finset.mem_univ j))
    generalize hg : Nat.gcd (Finset.univ.gcd x) (Finset.univ.gcd y) = g at hgx hgy
    have hg0 : 0 < g := by
      rcases Nat.eq_zero_or_pos g with h0 | h0
      · have := hgx ⟨0, hn⟩
        rw [h0, zero_dvd_iff] at this
        exact absurd this (hx _).ne'
      · exact h0
    have hx' : ∀ i, g * (x i / g) = x i := fun i => Nat.mul_div_cancel' (hgx i)
    have hy' : ∀ j, g * (y j / g) = y j := fun j => Nat.mul_div_cancel' (hgy j)
    have h1 : ∀ i, 0 < x i / g := fun i => Nat.div_pos (Nat.le_of_dvd (hx i) (hgx i)) hg0
    have h2 : ∀ j, 0 < y j / g := fun j => Nat.div_pos (Nat.le_of_dvd (hy j) (hgy j)) hg0
    have h3 : ∀ i j, x i / g ≠ y j / g := by
      intro i j h
      apply hxy i j
      rw [← hx' i, ← hy' j, h]
    have h4 : ∀ p : ℕ, p.Prime → (∃ i, ¬ p ∣ x i / g) ∨ (∃ j, ¬ p ∣ y j / g) := by
      intro p hp
      by_contra hc
      simp only [not_or, not_exists, not_not] at hc
      have e1 : p * g ∣ Finset.univ.gcd x := Finset.dvd_gcd (fun i _ => by
        rw [← hx' i, mul_comm g]; exact Nat.mul_dvd_mul_right (hc.1 i) g)
      have e2 : p * g ∣ Finset.univ.gcd y := Finset.dvd_gcd (fun j _ => by
        rw [← hy' j, mul_comm g]; exact Nat.mul_dvd_mul_right (hc.2 j) g)
      have e3 : p * g ∣ g := by
        have := Nat.dvd_gcd e1 e2
        rwa [hg] at this
      have := Nat.le_of_dvd hg0 e3
      have := hp.two_le
      nlinarith
    have h5 : ∑ i, (x i / g) ^ k = ∑ j, (y j / g) ^ k := by
      have e : g ^ k * ∑ i, (x i / g) ^ k = g ^ k * ∑ j, (y j / g) ^ k := by
        rw [Finset.mul_sum, Finset.mul_sum]
        simp_rw [← mul_pow, hx', hy']
        exact heq
      exact Nat.eq_of_mul_eq_mul_left (by positivity) e
    exact hP k n m (fun i => x i / g) (fun j => y j / g) hk hn hnm hlt h1 h2 h3 h4 h5
  rcases le_total n m with hnm | hmn
  · exact main n m x y hn hnm (by omega) hx hy hxy heq
  · exact main m n y x hm hmn (by omega) hy hx (fun j i h => hxy i j h.symm) heq.symm
