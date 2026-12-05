import OMAStatements.S_arxiv_2312_13914
import Mathlib

/-!
(1) A common divisor of x and y has its square dividing z ^ 2, hence divides z, so x and y are
coprime; Int.sq_of_isCoprime gives x = ± a ^ 2 and y = ± b ^ 2, the signs agree (a mixed sign
forces a zero coordinate, and then the other one is a unit), and z = ± a b.
(2) A ring identity, and ε u ^ 2, ε v ^ 2 are coprime since u, v are.
(3) Opposite signs would force u = v = 0; equal signs give u' = ± u, v' = ± v, and u v = u' v'
rules out mixed signs unless one of u, v vanishes.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2312_13914.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y z hxy hd
    have hcop : IsCoprime x y := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      have h1 : ((Int.gcd x y : ℕ) : ℤ) ∣ x := Int.gcd_dvd_left ..
      have h2 : ((Int.gcd x y : ℕ) : ℤ) ∣ y := Int.gcd_dvd_right ..
      have h3 : ((Int.gcd x y : ℕ) : ℤ) ∣ z := by
        rw [← Int.pow_dvd_pow_iff two_ne_zero, ← hxy, sq]
        exact mul_dvd_mul h1 h2
      rcases Int.isUnit_iff.mp (hd _ h1 h2 h3) with h | h
      · exact_mod_cast h
      · omega
    have key : ∃ ε a b : ℤ, (ε = 1 ∨ ε = -1) ∧ x = ε * a ^ 2 ∧ y = ε * b ^ 2 := by
      obtain ⟨a, ha⟩ := Int.sq_of_isCoprime hcop hxy
      obtain ⟨b, hb⟩ := Int.sq_of_isCoprime hcop.symm (by rw [mul_comm]; exact hxy)
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · exact ⟨1, a, b, Or.inl rfl, by rw [ha]; ring, by rw [hb]; ring⟩
      · have hz : (a * b) ^ 2 = 0 := by
          rw [ha, hb] at hxy; nlinarith [sq_nonneg z, sq_nonneg (a * b)]
        have hz' : z = 0 := by
          rw [ha, hb] at hxy; nlinarith [sq_nonneg z, sq_nonneg (a * b)]
        rcases mul_eq_zero.mp (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hz) with h | h
        · have hx0 : x = 0 := by rw [ha, h]; ring
          rcases Int.isUnit_iff.mp (hd y (by rw [hx0]; exact dvd_zero y) dvd_rfl
            (by rw [hz']; exact dvd_zero y)) with h' | h'
          · nlinarith [sq_nonneg b]
          · exact ⟨-1, a, b, Or.inr rfl, by rw [hx0, h]; ring, by rw [hb]; ring⟩
        · have hy0 : y = 0 := by rw [hb, h]; ring
          rcases Int.isUnit_iff.mp (hd x dvd_rfl (by rw [hy0]; exact dvd_zero x)
            (by rw [hz']; exact dvd_zero x)) with h' | h'
          · exact ⟨1, a, b, Or.inl rfl, by rw [ha]; ring, by rw [hy0, h]; ring⟩
          · nlinarith [sq_nonneg a]
      · have hz : (a * b) ^ 2 = 0 := by
          rw [ha, hb] at hxy; nlinarith [sq_nonneg z, sq_nonneg (a * b)]
        have hz' : z = 0 := by
          rw [ha, hb] at hxy; nlinarith [sq_nonneg z, sq_nonneg (a * b)]
        rcases mul_eq_zero.mp (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hz) with h | h
        · have hx0 : x = 0 := by rw [ha, h]; ring
          rcases Int.isUnit_iff.mp (hd y (by rw [hx0]; exact dvd_zero y) dvd_rfl
            (by rw [hz']; exact dvd_zero y)) with h' | h'
          · exact ⟨1, a, b, Or.inl rfl, by rw [hx0, h]; ring, by rw [hb]; ring⟩
          · nlinarith [sq_nonneg b]
        · have hy0 : y = 0 := by rw [hb, h]; ring
          rcases Int.isUnit_iff.mp (hd x dvd_rfl (by rw [hy0]; exact dvd_zero x)
            (by rw [hz']; exact dvd_zero x)) with h' | h'
          · nlinarith [sq_nonneg a]
          · exact ⟨-1, a, b, Or.inr rfl, by rw [ha]; ring, by rw [hy0, h]; ring⟩
      · exact ⟨-1, a, b, Or.inr rfl, by rw [ha]; ring, by rw [hb]; ring⟩
    obtain ⟨ε, a, b, hε, ha, hb⟩ := key
    have hε2 : ε ^ 2 = 1 := by rcases hε with h | h <;> rw [h] <;> norm_num
    have hab : IsCoprime a b := by
      have h : IsCoprime (a * (ε * a)) (b * (ε * b)) := by
        have e1 : a * (ε * a) = x := by rw [ha]; ring
        have e2 : b * (ε * b) = y := by rw [hb]; ring
        rw [e1, e2]; exact hcop
      exact h.of_mul_left_left.of_mul_right_left
    have hz2 : z ^ 2 = (a * b) ^ 2 := by
      rw [← hxy, ha, hb]; linear_combination (a * b) ^ 2 * hε2
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hz2 with h | h
    · exact ⟨ε, a, b, hε, hab, ha, hb, h⟩
    · exact ⟨ε, -a, b, hε, hab.neg_left, by rw [ha]; ring, hb, by rw [h]; ring⟩
  · intro ε u v hε huv
    have hε2 : ε ^ 2 = 1 := by rcases hε with h | h <;> rw [h] <;> norm_num
    refine ⟨by linear_combination (u * v) ^ 2 * hε2, ?_⟩
    intro d h1 h2 _
    have hc : IsCoprime (ε * u ^ 2) (ε * v ^ 2) := by
      have hp : IsCoprime (u ^ 2) (v ^ 2) := huv.pow
      rcases hε with h | h <;> rw [h]
      · rw [one_mul, one_mul]; exact hp
      · rw [neg_one_mul, neg_one_mul]; exact hp.neg_neg
    exact hc.isUnit_of_dvd' h1 h2
  · intro ε u v ε' u' v' hε hε' huv huv' h1 h2 h3
    have hnz : ¬ (u = 0 ∧ v = 0) := by
      rintro ⟨rfl, rfl⟩
      exact not_isUnit_zero (isCoprime_zero_left.mp huv)
    have hee : ε = ε' := by
      rcases hε with rfl | rfl <;> rcases hε' with rfl | rfl
      · rfl
      · exact (hnz ⟨by nlinarith [sq_nonneg u, sq_nonneg u'],
          by nlinarith [sq_nonneg v, sq_nonneg v']⟩).elim
      · exact (hnz ⟨by nlinarith [sq_nonneg u, sq_nonneg u'],
          by nlinarith [sq_nonneg v, sq_nonneg v']⟩).elim
      · rfl
    subst hee
    refine ⟨rfl, ?_⟩
    have hu : u' ^ 2 = u ^ 2 := by rcases hε with rfl | rfl <;> linarith
    have hv : v' ^ 2 = v ^ 2 := by rcases hε with rfl | rfl <;> linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hu with e1 | e1 <;>
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hv with e2 | e2
    · exact Or.inl ⟨e1, e2⟩
    · rw [e1, e2] at h3
      have h0 : u * v = 0 := by linarith
      rcases mul_eq_zero.mp h0 with h | h
      · exact Or.inr ⟨by simp [e1, h], e2⟩
      · exact Or.inl ⟨e1, by simp [e2, h]⟩
    · rw [e1, e2] at h3
      have h0 : u * v = 0 := by linarith
      rcases mul_eq_zero.mp h0 with h | h
      · exact Or.inl ⟨by simp [e1, h], e2⟩
      · exact Or.inr ⟨e1, by simp [e2, h]⟩
    · exact Or.inr ⟨e1, e2⟩
