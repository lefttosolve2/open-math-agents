import OMAStatements.S_mo_76628
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_76628.main := by
  intro d hd h4 hdom hUF
  have hd1 : (d : ℤ) % 2 = 1 := by omega
  -- norm of x is x.re^2 + d * x.im^2
  have hnorm : ∀ x : ℤ√(-(d : ℤ)), Zsqrtd.norm x = x.re ^ 2 + d * x.im ^ 2 := by
    intro x; simp [Zsqrtd.norm_def]; ring
  have hirr : Irreducible (2 : ℤ√(-(d : ℤ))) := by
    refine ⟨?_, ?_⟩
    · intro hu
      have := (Zsqrtd.isUnit_iff_norm_isUnit _).mp hu
      have h2 : Zsqrtd.norm (2 : ℤ√(-(d : ℤ))) = 4 := by
        rw [hnorm]; simp
      rw [h2] at this
      norm_num [Int.isUnit_iff] at this
    · intro a b hab
      have hn : Zsqrtd.norm a * Zsqrtd.norm b = 4 := by
        rw [← Zsqrtd.norm_mul, ← hab]
        rw [hnorm]; simp
      have ha0 : 0 ≤ Zsqrtd.norm a := by rw [hnorm]; positivity
      have hb0 : 0 ≤ Zsqrtd.norm b := by rw [hnorm]; positivity
      have hna : Zsqrtd.norm a ≠ 2 := by
        intro h
        rw [hnorm] at h
        have : a.im = 0 := by
          by_contra hne
          have : 1 ≤ a.im ^ 2 := by have := sq_pos_of_ne_zero hne; omega
          have hd5 : (5:ℤ) ≤ d := by omega
          nlinarith [mul_le_mul hd5 this (by norm_num) (by omega), sq_nonneg a.re]
        rw [this] at h
        have h' : a.re ^ 2 = 2 := by simpa using h
        have : a.re ^ 2 ≠ 2 := by
          intro h2
          have : a.re.natAbs ^ 2 = 2 := by zify; simpa using h2
          have h3 : a.re.natAbs ≤ 1 := by nlinarith
          interval_cases a.re.natAbs <;> omega
        exact this h'
      have hnb : Zsqrtd.norm b ≠ 2 := by
        intro h
        apply hna
        rw [h] at hn; omega
      have : Zsqrtd.norm a = 1 ∨ Zsqrtd.norm b = 1 := by
        have hdv : Zsqrtd.norm a ∣ 4 := ⟨_, hn.symm⟩
        have hle : Zsqrtd.norm a ≤ 4 := Int.le_of_dvd (by norm_num) hdv
        interval_cases h : Zsqrtd.norm a <;> omega
      rcases this with h | h
      · left; exact (Zsqrtd.isUnit_iff_norm_isUnit _).mpr (by rw [h]; simp)
      · right; exact (Zsqrtd.isUnit_iff_norm_isUnit _).mpr (by rw [h]; simp)
  have hprime := (UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr)
  have hdvd : (2 : ℤ√(-(d : ℤ))) ∣ (1 + ⟨0, 1⟩) * (1 - ⟨0, 1⟩) := by
    refine ⟨⟨(1 + (d : ℤ)) / 2, 0⟩, ?_⟩
    ext <;> simp <;> omega
  rcases hprime.dvd_or_dvd hdvd with ⟨c, hc⟩ | ⟨c, hc⟩
  · have := congrArg Zsqrtd.im hc
    simp at this
    omega
  · have := congrArg Zsqrtd.im hc
    simp at this
    omega
