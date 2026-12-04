import OMAStatements.S_mo_76628
import Mathlib

-- In a UFD irreducible elements are prime. In Z[sqrt(-d)] with d = 1 mod 4, d > 1, the
-- element 2 is irreducible (norms a^2 + d b^2 never equal 2) but divides
-- (1 + sqrt(-d)) (1 - sqrt(-d)) = 1 + d without dividing either factor.

theorem OMA.solution : type_of% @OMA.S_mo_76628.main := by
  intro d hd1 hd4 _ hufd
  have hdneg : (-(d : ℤ)) ≤ 0 := by omega
  have two_re : (2 : ℤ√(-(d : ℤ))).re = 2 := rfl
  have two_im : (2 : ℤ√(-(d : ℤ))).im = 0 := rfl
  have norm_two : Zsqrtd.norm (2 : ℤ√(-(d : ℤ))) = 4 := by
    rw [Zsqrtd.norm_def, two_re, two_im]; ring
  have norm_ne_two : ∀ x : ℤ√(-(d : ℤ)), Zsqrtd.norm x ≠ 2 := by
    intro x hx
    rw [Zsqrtd.norm_def] at hx
    have h1 : x.re * x.re + (d : ℤ) * (x.im * x.im) = 2 := by linarith
    have hd5 : (5 : ℤ) ≤ d := by omega
    rcases eq_or_ne x.im 0 with h0 | h0
    · rw [h0] at h1
      have h2 : x.re * x.re = 2 := by linarith
      have h3 : x.re ^ 2 = 2 := by rw [sq]; exact h2
      have h4 : |x.re| < 2 := by nlinarith [abs_nonneg x.re, sq_abs x.re]
      have h5 : -2 < x.re ∧ x.re < 2 := abs_lt.mp h4
      have : x.re = -1 ∨ x.re = 0 ∨ x.re = 1 := by omega
      rcases this with h | h | h <;> rw [h] at h2 <;> norm_num at h2
    · have h2 : 1 ≤ x.im * x.im := by
        have := mul_self_pos.mpr h0
        omega
      nlinarith [mul_self_nonneg x.re]
  have hirr : Irreducible (2 : ℤ√(-(d : ℤ))) := by
    refine ⟨?_, ?_⟩
    · intro hu
      have := (Zsqrtd.norm_eq_one_iff' hdneg _).mpr hu
      rw [norm_two] at this
      norm_num at this
    · intro a b hab
      have hn : Zsqrtd.norm a * Zsqrtd.norm b = 4 := by
        rw [← Zsqrtd.norm_mul, ← hab, norm_two]
      have ha0 := Zsqrtd.norm_nonneg hdneg a
      have hb0 := Zsqrtd.norm_nonneg hdneg b
      have ha2 := norm_ne_two a
      have hb2 := norm_ne_two b
      have hale : Zsqrtd.norm a ≤ 4 := by
        by_contra hgt
        push_neg at hgt
        have hbpos : 1 ≤ Zsqrtd.norm b := by
          by_contra hb
          have : Zsqrtd.norm b = 0 := by omega
          rw [this, mul_zero] at hn
          norm_num at hn
        nlinarith
      have hcases : Zsqrtd.norm a = 1 ∨ Zsqrtd.norm b = 1 := by
        have : Zsqrtd.norm a = 0 ∨ Zsqrtd.norm a = 1 ∨ Zsqrtd.norm a = 3 ∨ Zsqrtd.norm a = 4 := by omega
        rcases this with h | h | h | h
        · rw [h, zero_mul] at hn; norm_num at hn
        · left; exact h
        · rw [h] at hn; omega
        · right; rw [h] at hn; omega
      rcases hcases with h | h
      · left; exact (Zsqrtd.norm_eq_one_iff' hdneg a).mp h
      · right; exact (Zsqrtd.norm_eq_one_iff' hdneg b).mp h
  have hprime : Prime (2 : ℤ√(-(d : ℤ))) := UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr
  have hdvd : (2 : ℤ√(-(d : ℤ))) ∣ (⟨1, 1⟩ : ℤ√(-(d : ℤ))) * ⟨1, -1⟩ := by
    refine ⟨⟨((d : ℤ) + 1) / 2, 0⟩, ?_⟩
    apply Zsqrtd.ext
    · simp only [Zsqrtd.re_mul, two_re, two_im]
      have : 2 * (((d : ℤ) + 1) / 2) = (d : ℤ) + 1 := by omega
      linarith
    · simp only [Zsqrtd.im_mul, two_re, two_im]
      ring
  have hnot : ∀ e : ℤ, ¬ (2 : ℤ√(-(d : ℤ))) ∣ (⟨1, e⟩ : ℤ√(-(d : ℤ))) := by
    rintro e ⟨w, hw⟩
    have := congrArg Zsqrtd.re hw
    simp only [Zsqrtd.re_mul, two_re, two_im] at this
    omega
  rcases hprime.dvd_or_dvd hdvd with h | h
  · exact hnot 1 h
  · exact hnot (-1) h
