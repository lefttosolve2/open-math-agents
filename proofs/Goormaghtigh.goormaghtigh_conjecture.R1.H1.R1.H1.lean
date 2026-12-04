import OMAReductions.R_Goormaghtigh_goormaghtigh_conjecture_R1_H1_R1

-- Step Goormaghtigh.goormaghtigh_conjecture.R1.H1.R1.H1: hypothesis H1 of reduction Goormaghtigh.goormaghtigh_conjecture.R1.H1.R1

/-! RESEARCH ATTEMPT (local). repunit x 3 = x^2+x+1. If n = 3 the equation forces x = y (x^2+x+1 is strictly increasing), excluded. Otherwise n = 2k+5; the first four terms of the base-y repunit exceed y^2+y+1, so y < x; the geometric-sum identity (repunit y n)(y-1)+1 = y^n turns the equation into (x^2+x+1)(y-1)+1 = y^(2k+5), and the assumed H2-form statement gives x = 5 or 90, i.e. 31 or 8191. -/

theorem OMA.solution : OMA.R_Goormaghtigh_goormaghtigh_conjecture_R1_H1_R1.H1 := by
  intro hH x y n hx hy hxy hn hodd heq
  have h3 : Goormaghtigh.repunit x 3 = 1 + x + x ^ 2 := by
    simp only [Goormaghtigh.repunit, Finset.sum_range_succ, Finset.sum_range_zero, pow_zero,
      pow_one]
    ring
  obtain ⟨m, rfl⟩ := hodd
  have hgeom : Goormaghtigh.repunit y (2 * m + 1) * (y - 1) + 1 = y ^ (2 * m + 1) := by
    have h := geom_sum_mul_add (y - 1) (2 * m + 1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ y)] at h
    exact h
  rcases Nat.lt_or_ge m 2 with hm | hm
  · exfalso
    have hm1 : m = 1 := by omega
    subst hm1
    have hy3 : Goormaghtigh.repunit y (2 * 1 + 1) = 1 + y + y ^ 2 := by
      simp only [Goormaghtigh.repunit, Finset.sum_range_succ, Finset.sum_range_zero, pow_zero,
        pow_one, Nat.reduceMul, Nat.reduceAdd]
    rw [h3, hy3] at heq
    rcases lt_trichotomy x y with h | h | h
    · nlinarith
    · exact hxy h
    · nlinarith
  · have hlow : 1 + y + y ^ 2 + y ^ 3 ≤ Goormaghtigh.repunit y (2 * m + 1) := by
      have h4 : (∑ i ∈ Finset.range 4, y ^ i) ≤ ∑ i ∈ Finset.range (2 * m + 1), y ^ i := by
        apply Finset.sum_le_sum_of_subset
        intro i hi
        simp only [Finset.mem_range] at hi ⊢
        omega
      have h4' : (∑ i ∈ Finset.range 4, y ^ i) = 1 + y + y ^ 2 + y ^ 3 := by
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one]
        ring
      unfold Goormaghtigh.repunit
      omega
    have hlt : y < x := by
      by_contra hc
      have hc' : x ≤ y := Nat.le_of_not_lt hc
      have hsq : x ^ 2 ≤ y ^ 2 := Nat.pow_le_pow_left hc' 2
      have hcube : 0 < y ^ 3 := by positivity
      rw [h3] at heq
      omega
    have hk : 2 * (m - 2) + 5 = 2 * m + 1 := by omega
    have hx' := hH x y (m - 2) hy hlt (by
      rw [hk, ← hgeom, ← heq, h3]
      ring)
    rcases hx' with rfl | rfl
    · left
      rw [h3]
      norm_num
    · right
      rw [h3]
      norm_num
