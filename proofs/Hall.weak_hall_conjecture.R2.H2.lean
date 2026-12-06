import OMAReductions.R_Hall_weak_hall_conjecture_R2
import Mathlib

/-! Put `g = gcd (x ^ 3, y ^ 2)`, `x ^ 3 = g * X` and `y ^ 2 = g * Y`, so `X` and `Y` are coprime.
If `Y < X` the triple is `(Y, X - Y, X)`, otherwise `(X, Y - X, Y)`; in both cases
`|y ^ 2 - x ^ 3| = g * b` for the middle term `b`. The three terms are pairwise coprime because
any common prime would divide both `X` and `Y`. Every prime factor of `X` divides `x`, every prime
factor of `Y` divides `y`, so the radical of the product divides `x * y * b`. -/

namespace HallGcdStep

theorem core (x y g U b D : ℕ) (hx : 0 < x) (hy : 0 < y) (hg : 0 < g) (hU : 0 < U) (hb : 0 < b)
    (hcop : Nat.Coprime U (U + b))
    (hUd : ∀ p, p.Prime → p ∣ U → p ∣ x * y) (hVd : ∀ p, p.Prime → p ∣ U + b → p ∣ x * y)
    (hD : D = g * b) (hbig : x ^ 3 ≤ g * (U + b)) :
    ∃ a b c g : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < g ∧
      ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧ a + b = c ∧ x ^ 3 ≤ g * c ∧
      g * ∏ p ∈ (a * b * c).primeFactors, p ≤ x * y * D := by
  have c1 : ∀ k, k.Prime → k ∣ U → k ∣ U + b → False := by
    intro k hk h1 h2
    have h3 := Nat.dvd_gcd h1 h2
    rw [Nat.Coprime.gcd_eq_one hcop] at h3
    exact hk.not_dvd_one h3
  have cUb : Nat.Coprime U b := Nat.coprime_of_dvd fun k hk h1 h2 => c1 k hk h1 (dvd_add h1 h2)
  have cbV : Nat.Coprime b (U + b) := by
    refine Nat.coprime_of_dvd fun k hk h1 h2 => ?_
    have h2' : k ∣ b + U := by rwa [add_comm] at h2
    exact c1 k hk ((Nat.dvd_add_right h1).mp h2') h2
  refine ⟨U, b, U + b, g, hU, hb, by omega, hg, ?_, rfl, hbig, ?_⟩
  · intro i hi j hj hij
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi hj
    rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
      first
        | exact absurd rfl hij
        | exact cUb
        | exact cUb.symm
        | exact hcop
        | exact hcop.symm
        | exact cbV
        | exact cbV.symm
  · have hpos : 0 < x * y * b := Nat.mul_pos (Nat.mul_pos hx hy) hb
    have hsub : (U * b * (U + b)).primeFactors ⊆ (x * y * b).primeFactors := by
      intro p hp
      rw [Nat.mem_primeFactors] at hp ⊢
      obtain ⟨hpp, hpd, -⟩ := hp
      refine ⟨hpp, ?_, hpos.ne'⟩
      rcases (Nat.Prime.dvd_mul hpp).mp hpd with h | h
      · rcases (Nat.Prime.dvd_mul hpp).mp h with h | h
        · exact dvd_mul_of_dvd_left (hUd p hpp h) b
        · exact dvd_mul_of_dvd_right h (x * y)
      · exact dvd_mul_of_dvd_left (hVd p hpp h) b
    have hrad : ∏ p ∈ (U * b * (U + b)).primeFactors, p ≤ x * y * b :=
      Nat.le_of_dvd hpos
        ((Finset.prod_dvd_prod_of_subset _ _ (fun p => p) hsub).trans
          (Nat.prod_primeFactors_dvd _))
    rw [hD]
    calc g * ∏ p ∈ (U * b * (U + b)).primeFactors, p ≤ g * (x * y * b) :=
          Nat.mul_le_mul_left g hrad
      _ = x * y * (g * b) := by ring

end HallGcdStep

theorem OMA.solution : OMA.R_Hall_weak_hall_conjecture_R2.H2 := by
  intro x y hx hy hne
  obtain ⟨g, hgdef⟩ : ∃ g, g = Nat.gcd (x ^ 3) (y ^ 2) := ⟨_, rfl⟩
  have hg0 : 0 < g := by
    rw [hgdef]
    exact Nat.gcd_pos_of_pos_left _ (pow_pos hx 3)
  have hcop' : Nat.Coprime (x ^ 3 / g) (y ^ 2 / g) := by
    rw [hgdef]
    exact Nat.coprime_div_gcd_div_gcd (by rw [← hgdef]; exact hg0)
  obtain ⟨X, hX⟩ : g ∣ x ^ 3 := by rw [hgdef]; exact Nat.gcd_dvd_left _ _
  obtain ⟨Y, hY⟩ : g ∣ y ^ 2 := by rw [hgdef]; exact Nat.gcd_dvd_right _ _
  have hcop : Nat.Coprime X Y := by
    rw [hX, hY, Nat.mul_div_cancel_left _ hg0, Nat.mul_div_cancel_left _ hg0] at hcop'
    exact hcop'
  have hXd : ∀ p, p.Prime → p ∣ X → p ∣ x * y := fun p hp h =>
    dvd_mul_of_dvd_left (hp.dvd_of_dvd_pow (h.trans (Dvd.intro_left g hX.symm))) y
  have hYd : ∀ p, p.Prime → p ∣ Y → p ∣ x * y := fun p hp h =>
    dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow (h.trans (Dvd.intro_left g hY.symm))) x
  have hX0 : 0 < X := by
    rcases Nat.eq_zero_or_pos X with h0 | h0
    · rw [h0, mul_zero] at hX
      exact absurd hX (pow_pos hx 3).ne'
    · exact h0
  have hY0 : 0 < Y := by
    rcases Nat.eq_zero_or_pos Y with h0 | h0
    · rw [h0, mul_zero] at hY
      exact absurd hY (pow_pos hy 2).ne'
    · exact h0
  rcases lt_or_gt_of_ne hne with h | h
  · have hYX : Y < X := by
      rw [hX, hY] at h
      exact Nat.lt_of_mul_lt_mul_left h
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hYX.le
    have hb : 0 < b := by omega
    refine HallGcdStep.core x y g Y b _ hx hy hg0 hY0 hb hcop.symm hYd hXd ?_ (le_of_eq hX)
    have e : (y : ℤ) ^ 2 - (x : ℤ) ^ 3 = -((g * b : ℕ) : ℤ) := by
      have h1 : ((x ^ 3 : ℕ) : ℤ) = ((g * (Y + b) : ℕ) : ℤ) := by rw [hX]
      have h2 : ((y ^ 2 : ℕ) : ℤ) = ((g * Y : ℕ) : ℤ) := by rw [hY]
      push_cast at h1 h2 ⊢
      linear_combination h2 - h1
    rw [e]
    simp [Int.natAbs_mul]
  · have hXY : X < Y := by
      rw [hX, hY] at h
      exact Nat.lt_of_mul_lt_mul_left h
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hXY.le
    have hb : 0 < b := by omega
    refine HallGcdStep.core x y g X b _ hx hy hg0 hX0 hb hcop hXd hYd ?_ ?_
    · have e : (y : ℤ) ^ 2 - (x : ℤ) ^ 3 = ((g * b : ℕ) : ℤ) := by
        have h1 : ((x ^ 3 : ℕ) : ℤ) = ((g * X : ℕ) : ℤ) := by rw [hX]
        have h2 : ((y ^ 2 : ℕ) : ℤ) = ((g * (X + b) : ℕ) : ℤ) := by rw [hY]
        push_cast at h1 h2 ⊢
        linear_combination h2 - h1
      rw [e]
      simp [Int.natAbs_mul]
    · rw [← hY]
      exact h.le
