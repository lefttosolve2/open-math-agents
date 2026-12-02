import OMAStatements.S_mo_76628
import Mathlib

theorem OMA.sq76628 (r : ℤ) : r * r ≠ 2 := by
  intro h
  have h1 : r ≤ 1 ∨ 2 ≤ r := by omega
  have h2 : -1 ≤ r ∨ r ≤ -2 := by omega
  rcases h1 with h1 | h1
  · rcases h2 with h2 | h2
    · nlinarith
    · nlinarith
  · nlinarith

theorem OMA.norm76628 (d : ℕ) (hd : 5 ≤ d) (x : ℤ√(-(d : ℤ))) : x.norm ≠ 2 := by
  intro h
  rw [Zsqrtd.norm_def] at h
  have hd' : (5 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd
  have ht : 0 ≤ x.im * x.im := mul_self_nonneg _
  have hr : 0 ≤ x.re * x.re := mul_self_nonneg _
  have h0 : x.im * x.im = 0 := by
    by_contra hne
    have h1 : 1 ≤ x.im * x.im := by omega
    nlinarith
  have h3 : x.re * x.re = 2 := by
    have h4 : -(d : ℤ) * x.im * x.im = -(d : ℤ) * (x.im * x.im) := by ring
    rw [h4, h0] at h
    linarith
  exact OMA.sq76628 _ h3

theorem OMA.solution : type_of% @OMA.S_mo_76628.main := by
  intro d hd1 hd4 hdom hUFD
  have hd5 : 5 ≤ d := by omega
  have hDle : -(d : ℤ) ≤ 0 := by omega
  obtain ⟨k, hk⟩ : ∃ k : ℤ, (d : ℤ) = 4 * k + 1 := ⟨(d : ℤ) / 4, by omega⟩
  obtain ⟨two, htwo_re, htwo_im⟩ : ∃ t : ℤ√(-(d : ℤ)), t.re = 2 ∧ t.im = 0 := ⟨⟨2, 0⟩, rfl, rfl⟩
  obtain ⟨u, hu_re, hu_im⟩ : ∃ t : ℤ√(-(d : ℤ)), t.re = 1 ∧ t.im = 1 := ⟨⟨1, 1⟩, rfl, rfl⟩
  obtain ⟨v, hv_re, hv_im⟩ : ∃ t : ℤ√(-(d : ℤ)), t.re = 1 ∧ t.im = -1 := ⟨⟨1, -1⟩, rfl, rfl⟩
  have hn2 : two.norm = 4 := by
    rw [Zsqrtd.norm_def, htwo_re, htwo_im]
    norm_num
  have hirr : Irreducible two := by
    rw [irreducible_iff]
    refine ⟨?_, ?_⟩
    · rw [Zsqrtd.isUnit_iff_norm_isUnit, hn2, Int.isUnit_iff]
      omega
    · intro a b hab
      have hn : a.norm * b.norm = 4 := by rw [← Zsqrtd.norm_mul, ← hab, hn2]
      have ha0 := Zsqrtd.norm_nonneg hDle a
      have hb0 := Zsqrtd.norm_nonneg hDle b
      have ha2 := OMA.norm76628 d hd5 a
      have hb2 := OMA.norm76628 d hd5 b
      rw [← Zsqrtd.norm_eq_one_iff' hDle, ← Zsqrtd.norm_eq_one_iff' hDle]
      generalize a.norm = A at *
      generalize b.norm = B at *
      have hA1 : 1 ≤ A := by
        by_contra hlt
        have : A = 0 := by omega
        rw [this, zero_mul] at hn
        omega
      have hB1 : 1 ≤ B := by
        by_contra hlt
        have : B = 0 := by omega
        rw [this, mul_zero] at hn
        omega
      have hA4 : A ≤ 4 := by nlinarith
      interval_cases A <;> omega
  haveI := hUFD
  have hprime : Prime two := UniqueFactorizationMonoid.irreducible_iff_prime.1 hirr
  have hdvd : two ∣ u * v := by
    refine ⟨⟨2 * k + 1, 0⟩, ?_⟩
    rw [Zsqrtd.ext_iff]
    constructor
    · rw [Zsqrtd.re_mul, Zsqrtd.re_mul, hu_re, hu_im, hv_re, hv_im, htwo_re, htwo_im]
      show _ = 2 * (2 * k + 1) + -(d : ℤ) * 0 * 0
      rw [hk]
      ring
    · rw [Zsqrtd.im_mul, Zsqrtd.im_mul, hu_re, hu_im, hv_re, hv_im, htwo_re, htwo_im]
      show _ = 2 * 0 + 0 * (2 * k + 1)
      ring
  rcases hprime.dvd_or_dvd hdvd with ⟨c, hc⟩ | ⟨c, hc⟩
  · have h1 := congrArg Zsqrtd.re hc
    rw [Zsqrtd.re_mul, hu_re, htwo_re, htwo_im] at h1
    omega
  · have h1 := congrArg Zsqrtd.re hc
    rw [Zsqrtd.re_mul, hv_re, htwo_re, htwo_im] at h1
    omega
