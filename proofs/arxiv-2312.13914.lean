import OMAStatements.S_arxiv_2312_13914
import Mathlib

theorem OMA.a2312_sq (x y z : ℤ) (hxy : IsCoprime x y) (h : x * y = z ^ 2) :
    ∃ u : ℤ, x = u ^ 2 ∨ x = -u ^ 2 := by
  obtain ⟨d, hd⟩ := exists_associated_pow_of_mul_eq_pow' hxy h
  rcases Int.associated_iff.mp hd with h1 | h1
  · exact ⟨d, Or.inl h1.symm⟩
  · exact ⟨d, Or.inr (by rw [h1]; ring)⟩

theorem OMA.a2312_fin (x y z ε u v : ℤ) (hε : ε = 1 ∨ ε = -1) (hxy : IsCoprime x y)
    (h : x * y = z ^ 2) (hx : x = ε * u ^ 2) (hy : y = ε * v ^ 2) :
    ∃ ε u v : ℤ, (ε = 1 ∨ ε = -1) ∧ IsCoprime u v ∧
      x = ε * u ^ 2 ∧ y = ε * v ^ 2 ∧ z = u * v := by
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have huv : IsCoprime u v := by
    rw [hx, hy] at hxy
    exact (IsCoprime.pow_iff (by norm_num) (by norm_num)).mp
      hxy.of_mul_left_right.of_mul_right_right
  have hz : z ^ 2 = (u * v) ^ 2 := by
    rw [← h, hx, hy]
    linear_combination (u * v) ^ 2 * hε2
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hz with h1 | h1
  · exact ⟨ε, u, v, hε, huv, hx, hy, h1⟩
  · exact ⟨ε, -u, v, hε, huv.neg_left, by rw [hx]; ring, hy, by rw [h1]; ring⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_2312_13914.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y z h hd
    have hxy : IsCoprime x y := by
      apply isCoprime_of_prime_dvd
      · rintro ⟨rfl, rfl⟩
        have hz : z = 0 := by
          have : z ^ 2 = 0 := by rw [← h]; ring
          exact pow_eq_zero_iff (by norm_num) |>.mp this
        subst hz
        have := hd 2 (dvd_zero _) (dvd_zero _) (dvd_zero _)
        exact absurd this (by decide)
      · intro p hp hpx hpy
        have hpz : p ∣ z := by
          apply hp.dvd_of_dvd_pow (n := 2)
          rw [← h]
          exact dvd_mul_of_dvd_left hpx y
        exact hp.not_unit (hd p hpx hpy hpz)
    obtain ⟨u, hu⟩ := OMA.a2312_sq x y z hxy h
    obtain ⟨v, hv⟩ := OMA.a2312_sq y x z hxy.symm (by rw [mul_comm]; exact h)
    rcases hu with hu | hu <;> rcases hv with hv | hv
    · exact OMA.a2312_fin x y z 1 u v (Or.inl rfl) hxy h (by rw [hu]; ring) (by rw [hv]; ring)
    · have h0 : u * v = 0 := by
        have : (u * v) ^ 2 + z ^ 2 = 0 := by rw [← h, hu, hv]; ring
        have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp
          (by nlinarith [sq_nonneg (u * v), sq_nonneg z] : (u * v) ^ 2 = 0)
        exact this
      rcases mul_eq_zero.mp h0 with h0 | h0
      · exact OMA.a2312_fin x y z (-1) u v (Or.inr rfl) hxy h (by rw [hu, h0]; ring)
          (by rw [hv]; ring)
      · exact OMA.a2312_fin x y z 1 u v (Or.inl rfl) hxy h (by rw [hu]; ring)
          (by rw [hv, h0]; ring)
    · have h0 : u * v = 0 := by
        have : (u * v) ^ 2 + z ^ 2 = 0 := by rw [← h, hu, hv]; ring
        exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp
          (by nlinarith [sq_nonneg (u * v), sq_nonneg z] : (u * v) ^ 2 = 0)
      rcases mul_eq_zero.mp h0 with h0 | h0
      · exact OMA.a2312_fin x y z 1 u v (Or.inl rfl) hxy h (by rw [hu, h0]; ring)
          (by rw [hv]; ring)
      · exact OMA.a2312_fin x y z (-1) u v (Or.inr rfl) hxy h (by rw [hu]; ring)
          (by rw [hv, h0]; ring)
    · exact OMA.a2312_fin x y z (-1) u v (Or.inr rfl) hxy h (by rw [hu]; ring) (by rw [hv]; ring)
  · intro ε u v hε huv
    have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
    refine ⟨by linear_combination (u * v) ^ 2 * hε2, fun d h1 h2 _ => ?_⟩
    have hu2 : d ∣ u ^ 2 := by
      have := dvd_mul_of_dvd_right h1 ε
      rwa [← mul_assoc, hε2, one_mul] at this
    have hv2 : d ∣ v ^ 2 := by
      have := dvd_mul_of_dvd_right h2 ε
      rwa [← mul_assoc, hε2, one_mul] at this
    exact ((IsCoprime.pow_iff (by norm_num) (by norm_num)).mpr huv).isUnit_of_dvd' hu2 hv2
  · intro ε u v ε' u' v' hε hε' huv hu'v' h1 h2 h3
    have hee : ε = ε' := by
      by_contra hne
      have hneg : ε' = -ε := by
        rcases hε with rfl | rfl <;> rcases hε' with rfl | rfl <;> simp_all
      subst hneg
      have hu : u = 0 := by
        rcases hε with rfl | rfl <;> nlinarith [sq_nonneg u, sq_nonneg u', pow_eq_zero_iff (n := 2) (a := u) (by norm_num)]
      have hv : v = 0 := by
        rcases hε with rfl | rfl <;> nlinarith [sq_nonneg v, sq_nonneg v', pow_eq_zero_iff (n := 2) (a := v) (by norm_num)]
      subst hu hv
      exact not_isCoprime_zero_zero huv
    subst hee
    have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
    have hu : u ^ 2 = u' ^ 2 := mul_left_cancel₀ hε0 h1
    have hv : v ^ 2 = v' ^ 2 := mul_left_cancel₀ hε0 h2
    refine ⟨rfl, ?_⟩
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hu with hu | hu <;>
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hv with hv | hv
    · exact Or.inl ⟨hu.symm, hv.symm⟩
    · have h0 : u' * v' = 0 := by
        rw [hu, hv] at h3
        have h4 : 2 * (u' * v') = 0 := by linear_combination -h3
        exact (mul_eq_zero.mp h4).resolve_left two_ne_zero
      rcases mul_eq_zero.mp h0 with h0 | h0
      · right; constructor <;> [skip; skip] <;> subst_vars <;> simp_all
      · left; constructor <;> subst_vars <;> simp_all
    · have h0 : u' * v' = 0 := by
        rw [hu, hv] at h3
        have h4 : 2 * (u' * v') = 0 := by linear_combination -h3
        exact (mul_eq_zero.mp h4).resolve_left two_ne_zero
      rcases mul_eq_zero.mp h0 with h0 | h0
      · left; constructor <;> subst_vars <;> simp_all
      · right; constructor <;> subst_vars <;> simp_all
    · exact Or.inr ⟨by rw [hu]; ring, by rw [hv]; ring⟩
