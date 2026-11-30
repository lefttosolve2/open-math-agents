import OMAStatements.S_arxiv_2312_13914
import Mathlib

open OMA.S_arxiv_2312_13914

namespace OMA.P_arxiv_2312_13914

lemma coprime_of_units {a b : ℤ} (h : ∀ d : ℤ, d ∣ a → d ∣ b → IsUnit d) : IsCoprime a b := by
  rw [Int.isCoprime_iff_gcd_eq_one]
  have hu := h (Int.gcd a b : ℤ) (Int.gcd_dvd_left a b) (Int.gcd_dvd_right a b)
  rcases Int.isUnit_iff.mp hu with h1 | h1
  · exact_mod_cast h1
  · omega

lemma part1 (x y z : ℤ) (hxy : x * y = z ^ 2) (hd : ∀ d : ℤ, d ∣ x → d ∣ y → d ∣ z → IsUnit d) :
    ∃ ε u v : ℤ, (ε = 1 ∨ ε = -1) ∧ IsCoprime u v ∧
        x = ε * u ^ 2 ∧ y = ε * v ^ 2 ∧ z = u * v := by
  have hcop : IsCoprime x y := by
    apply coprime_of_units
    intro d hdx hdy
    apply hd d hdx hdy
    have h2 : d ^ 2 ∣ z ^ 2 := by
      rw [← hxy, sq]; exact mul_dvd_mul hdx hdy
    exact (Int.pow_dvd_pow_iff (by norm_num)).mp h2
  obtain ⟨a, ha⟩ := Int.sq_of_isCoprime hcop hxy
  obtain ⟨b, hb⟩ := Int.sq_of_isCoprime hcop.symm (by rw [mul_comm]; exact hxy)
  -- key: produce ε u v with x, y right and z = ± u v, then fix sign
  have key : ∃ ε u v : ℤ, (ε = 1 ∨ ε = -1) ∧ x = ε * u ^ 2 ∧ y = ε * v ^ 2 ∧
      (z = u * v ∨ z = -(u * v)) := by
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · refine ⟨1, a, b, Or.inl rfl, by rw [ha]; ring, by rw [hb]; ring, ?_⟩
      have : z ^ 2 = (a * b) ^ 2 := by rw [← hxy, ha, hb]; ring
      exact sq_eq_sq_iff_eq_or_eq_neg.mp this
    · have h0 : a * b = 0 := by
        have : z ^ 2 = -(a * b) ^ 2 := by rw [← hxy, ha, hb]; ring
        nlinarith [sq_nonneg z, sq_nonneg (a * b), pow_eq_zero_iff (n := 2) (a := a * b)]
      have hz : z = 0 := by
        have : z ^ 2 = 0 := by rw [← hxy, ha, hb]; ring_nf; rw [show a ^ 2 * b ^ 2 = (a*b)^2 by ring, h0]; ring
        exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
      rcases mul_eq_zero.mp h0 with h | h
      · refine ⟨-1, 0, b, Or.inr rfl, by rw [ha, h]; ring, by rw [hb]; ring, Or.inl (by rw [hz]; ring)⟩
      · refine ⟨1, a, 0, Or.inl rfl, by rw [ha]; ring, by rw [hb, h]; ring, Or.inl (by rw [hz]; ring)⟩
    · have h0 : a * b = 0 := by
        have : z ^ 2 = -(a * b) ^ 2 := by rw [← hxy, ha, hb]; ring
        nlinarith [sq_nonneg z, sq_nonneg (a * b)]
      have hz : z = 0 := by
        have : z ^ 2 = 0 := by rw [← hxy, ha, hb]; ring_nf; rw [show a ^ 2 * b ^ 2 = (a*b)^2 by ring, h0]; ring
        exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
      rcases mul_eq_zero.mp h0 with h | h
      · refine ⟨1, 0, b, Or.inl rfl, by rw [ha, h]; ring, by rw [hb]; ring, Or.inl (by rw [hz]; ring)⟩
      · refine ⟨-1, a, 0, Or.inr rfl, by rw [ha]; ring, by rw [hb, h]; ring, Or.inl (by rw [hz]; ring)⟩
    · refine ⟨-1, a, b, Or.inr rfl, by rw [ha]; ring, by rw [hb]; ring, ?_⟩
      have : z ^ 2 = (a * b) ^ 2 := by rw [← hxy, ha, hb]; ring
      exact sq_eq_sq_iff_eq_or_eq_neg.mp this
  obtain ⟨ε, u, v, hε, hx, hy, hz⟩ := key
  have huv : ∀ u' : ℤ, (u' = u ∨ u' = -u) → IsCoprime u' v := by
    intro u' hu'
    apply coprime_of_units
    intro d hdu' hdv
    have hdu : d ∣ u := by
      rcases hu' with h | h
      · rw [← h]; exact hdu'
      · rw [h] at hdu'; exact (dvd_neg).mp hdu'
    apply hd d
    · rw [hx]; exact Dvd.dvd.mul_left (dvd_pow hdu (by norm_num)) ε
    · rw [hy]; exact Dvd.dvd.mul_left (dvd_pow hdv (by norm_num)) ε
    · have : d ∣ u * v := Dvd.dvd.mul_right hdu v
      rcases hz with h | h <;> rw [h]
      · exact this
      · exact (dvd_neg).mpr this
  rcases hz with hz | hz
  · exact ⟨ε, u, v, hε, huv u (Or.inl rfl), hx, hy, hz⟩
  · refine ⟨ε, -u, v, hε, huv (-u) (Or.inr rfl), by rw [hx]; ring, hy, by rw [hz]; ring⟩

lemma part2 (ε u v : ℤ) (hε : ε = 1 ∨ ε = -1) (h : IsCoprime u v) :
    (ε * u ^ 2) * (ε * v ^ 2) = (u * v) ^ 2 ∧
        (∀ d : ℤ, d ∣ ε * u ^ 2 → d ∣ ε * v ^ 2 → d ∣ u * v → IsUnit d) := by
  have hε2 : ε * ε = 1 := by rcases hε with h | h <;> subst h <;> norm_num
  refine ⟨by linear_combination (u * v) ^ 2 * hε2, ?_⟩
  intro d hdu hdv _
  have h2 : IsCoprime (u ^ 2) (v ^ 2) := h.pow
  have e1 : u ^ 2 = ε * (ε * u ^ 2) := by linear_combination -(u ^ 2) * hε2
  have e2 : v ^ 2 = ε * (ε * v ^ 2) := by linear_combination -(v ^ 2) * hε2
  apply h2.isUnit_of_dvd'
  · rw [e1]; exact Dvd.dvd.mul_left hdu ε
  · rw [e2]; exact Dvd.dvd.mul_left hdv ε

lemma part3 (ε u v ε' u' v' : ℤ) (hε : ε = 1 ∨ ε = -1) (hε' : ε' = 1 ∨ ε' = -1)
    (h : IsCoprime u v) (_h' : IsCoprime u' v')
    (e1 : ε * u ^ 2 = ε' * u' ^ 2) (e2 : ε * v ^ 2 = ε' * v' ^ 2) (e3 : u * v = u' * v') :
    ε = ε' ∧ ((u' = u ∧ v' = v) ∨ (u' = -u ∧ v' = -v)) := by
  have hee : ε = ε' := by
    rcases hε with h1 | h1 <;> rcases hε' with h2 | h2 <;> subst h1 <;> subst h2
    · rfl
    · exfalso
      have hu : u = 0 := by nlinarith [sq_nonneg u, sq_nonneg u', pow_eq_zero_iff (n := 2) (a := u)]
      have hv : v = 0 := by nlinarith [sq_nonneg v, sq_nonneg v', pow_eq_zero_iff (n := 2) (a := v)]
      rw [hu, hv] at h
      exact not_isCoprime_zero_zero h
    · exfalso
      have hu : u = 0 := by nlinarith [sq_nonneg u, sq_nonneg u', pow_eq_zero_iff (n := 2) (a := u)]
      have hv : v = 0 := by nlinarith [sq_nonneg v, sq_nonneg v', pow_eq_zero_iff (n := 2) (a := v)]
      rw [hu, hv] at h
      exact not_isCoprime_zero_zero h
    · rfl
  refine ⟨hee, ?_⟩
  subst hee
  have hε0 : ε ≠ 0 := by rcases hε with h | h <;> subst h <;> norm_num
  have hu2 : u' ^ 2 = u ^ 2 := (mul_left_cancel₀ hε0 e1).symm
  have hv2 : v' ^ 2 = v ^ 2 := (mul_left_cancel₀ hε0 e2).symm
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hu2 with hu | hu <;>
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hv2 with hv | hv
  · exact Or.inl ⟨hu, hv⟩
  · rw [hu, hv] at e3
    have : u * v = 0 := by linarith
    rcases mul_eq_zero.mp this with h0 | h0
    · right; rw [hu, hv, h0]; simp
    · left; rw [hu, hv, h0]; simp
  · rw [hu, hv] at e3
    have : u * v = 0 := by linarith
    rcases mul_eq_zero.mp this with h0 | h0
    · left; rw [hu, hv, h0]; simp
    · right; rw [hu, hv, h0]; simp
  · exact Or.inr ⟨hu, hv⟩

end OMA.P_arxiv_2312_13914

open OMA.P_arxiv_2312_13914 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2312_13914.main :=
  ⟨part1, part2, part3⟩
