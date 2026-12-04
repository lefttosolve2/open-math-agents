import OMAStatements.S_mo_76628
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.Tactic.Linarith

theorem OMA.solution : type_of% @OMA.S_mo_76628.main := by
  intro d hd hdmod hdom hufd
  have hd5 : 5 ≤ d := by omega
  let R := ℤ√(-(d : ℤ))
  -- Norm on ℤ√(-d): N(a, b) = a^2 + d * b^2 ≥ 0
  have hnorm_nonneg : ∀ x : R, 0 ≤ x.norm := by
    intro x
    simp only [Zsqrtd.norm]
    nlinarith [sq_nonneg x.re, sq_nonneg x.im]
  have hnorm_eq_one_iff : ∀ x : R, IsUnit x ↔ x.norm = 1 := by
    intro x
    constructor
    · intro hx
      rcases hx with ⟨u, rfl⟩
      have h1 : (u : R).norm * ((u⁻¹ : Rˣ) : R).norm = 1 := by
        rw [← Zsqrtd.norm_mul, u.mul_inv, Zsqrtd.norm_one]
      have hnonneg1 := hnorm_nonneg (u : R)
      have hnonneg2 := hnorm_nonneg ((u⁻¹ : Rˣ) : R)
      rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp h1 with ⟨ha, _⟩ | ⟨ha, _⟩
      · exact ha
      · omega
    · intro h1
      refine isUnit_iff_exists_inv.mpr ⟨star x, ?_⟩
      have hmul : x * star x = (x.norm : R) := by
        rcases x with ⟨a, b⟩
        apply Zsqrtd.ext
        · rw [Zsqrtd.re_mul, Zsqrtd.re_intCast]
          change a * a + (-(d : ℤ)) * b * (-b) = a * a - (-(d : ℤ)) * b * b; ring
        · rw [Zsqrtd.im_mul, Zsqrtd.im_intCast]
          change a * (-b) + b * a = 0; ring
      rw [hmul, h1]
      simp
  -- Show 2 : R is irreducible
  have h2_irred : Irreducible (2 : R) := by
    refine ⟨?_, ?_⟩
    · intro hu
      have h1 := (hnorm_eq_one_iff 2).mp hu
      simp [Zsqrtd.norm] at h1
    · intro a b hab
      have hnm : a.norm * b.norm = 4 := by
        have h := congrArg Zsqrtd.norm hab
        rw [Zsqrtd.norm_mul] at h
        have h2n : (2 : R).norm = 4 := by simp [Zsqrtd.norm]
        omega
      have ha0 := hnorm_nonneg a
      have hb0 := hnorm_nonneg b
      by_cases ha1 : a.norm = 1
      · exact Or.inl ((hnorm_eq_one_iff a).mpr ha1)
      · by_cases hb1 : b.norm = 1
        · exact Or.inr ((hnorm_eq_one_iff b).mpr hb1)
        · exfalso
          have ha_ge2 : 2 ≤ a.norm := by
            have ha_ne0 : a.norm ≠ 0 := by intro h0; rw [h0, zero_mul] at hnm; omega
            omega
          have hb_ge2 : 2 ≤ b.norm := by
            have hb_ne0 : b.norm ≠ 0 := by intro h0; rw [h0, mul_zero] at hnm; omega
            omega
          have ha2 : a.norm = 2 := by nlinarith
          have hdef : a.re * a.re + (d : ℤ) * (a.im * a.im) = 2 := by
            have := ha2
            simp only [Zsqrtd.norm] at this
            linarith
          by_cases him : a.im = 0
          · rw [him, mul_zero, mul_zero, add_zero] at hdef
            have habs : a.re = 0 ∨ a.re = 1 ∨ a.re = -1 ∨ 2 ≤ a.re ∨ a.re ≤ -2 := by omega
            rcases habs with h | h | h | h | h <;> nlinarith
          · have him1 : 1 ≤ a.im * a.im := by
              have hcases : 1 ≤ a.im ∨ a.im ≤ -1 := by omega
              rcases hcases with h | h <;> nlinarith
            have hre0 : 0 ≤ a.re * a.re := mul_self_nonneg a.re
            have hd5z : (5 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd5
            nlinarith
  -- Show 2 is NOT prime: 2 ∣ (1 + √(-d)) * (1 - √(-d)) = 1 + d, yet 2 divides neither factor
  have h2_prime : Prime (2 : R) :=
    (UniqueFactorizationMonoid.irreducible_iff_prime).mp h2_irred
  let α : R := ⟨1, 1⟩
  let β : R := ⟨1, -1⟩
  have hnat_re_im : ∀ n : ℕ, ((n : R)).re = (n : ℤ) ∧ ((n : R)).im = 0 := by
    intro n
    induction n with
    | zero => exact ⟨rfl, rfl⟩
    | succ n ih =>
      rw [Nat.cast_succ]
      exact ⟨by change (n : R).re + 1 = (n : ℤ) + 1; rw [ih.1], by change (n : R).im + 0 = 0; rw [ih.2]; rfl⟩
  have hprod : α * β = ((1 + d : ℕ) : R) := by
    apply Zsqrtd.ext
    · rw [Zsqrtd.re_mul, (hnat_re_im (1 + d)).1]
      dsimp only [α, β]
      push_cast; ring
    · rw [Zsqrtd.im_mul, (hnat_re_im (1 + d)).2]
      dsimp only [α, β]
      ring
  have hdvd_prod : (2 : R) ∣ α * β := by
    have heven : ∃ k : ℕ, 1 + d = 2 * k := ⟨(1 + d) / 2, by omega⟩
    rcases heven with ⟨k, hk⟩
    refine ⟨(k : R), ?_⟩
    rw [hprod]
    have h2re : (2 : R).re = 2 := rfl
    have h2im : (2 : R).im = 0 := rfl
    apply Zsqrtd.ext
    · rw [Zsqrtd.re_mul, h2re, h2im, (hnat_re_im (1 + d)).1, (hnat_re_im k).1, (hnat_re_im k).2]
      omega
    · rw [Zsqrtd.im_mul, h2re, h2im, (hnat_re_im (1 + d)).2, (hnat_re_im k).1, (hnat_re_im k).2]
      ring
  rcases h2_prime.2.2 α β hdvd_prod with ⟨q, hq⟩ | ⟨q, hq⟩
  · have hre := congrArg Zsqrtd.re hq
    have h2re : (2 : R).re = 2 := rfl
    have h2im : (2 : R).im = 0 := rfl
    rw [Zsqrtd.re_mul, h2re, h2im] at hre
    simp only [mul_zero, zero_mul, add_zero] at hre
    change (1 : ℤ) = 2 * q.re at hre
    omega
  · have hre := congrArg Zsqrtd.re hq
    have h2re : (2 : R).re = 2 := rfl
    have h2im : (2 : R).im = 0 := rfl
    rw [Zsqrtd.re_mul, h2re, h2im] at hre
    simp only [mul_zero, zero_mul, add_zero] at hre
    change (1 : ℤ) = 2 * q.re at hre
    omega
