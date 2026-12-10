import OMAReductions.R_oeis_a387890_R1
import Mathlib

-- Step oeis-a387890.R1.H2: hypothesis H2 of reduction oeis-a387890.R1
-- Credit: @survexman
-- H2 := ∀ u v : ℕ, 1 < u → Odd u → u ^ 2 + 1 ≠ 2 * v ^ 3
-- Proof: u = 2m+1 gives (m+1)^2 + m^2 = v^3, i.e. beta * conj beta = v^3 in ℤ[i] with
-- beta = (m+1) - m i. These are coprime (explicit Bezout), so beta is a cube (units of ℤ[i] are
-- cubes): beta = (p+qi)^3, whence (p-q)(p^2+4pq+q^2) = 1, forcing m = 0.

open GaussianInt

theorem a387890_key_int (p q : ℤ) (h : (p - q) * (p ^ 2 + 4 * p * q + q ^ 2) = 1) :
    (p = 1 ∧ q = 0) ∨ (p = 0 ∧ q = -1) := by
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hp : p = q + 1 := by omega
    subst hp
    have : q * (q + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h | h
    · left; omega
    · right; omega
  · have hp : p = q - 1 := by omega
    subst hp
    have : 6 * (q * q - q) = -2 := by nlinarith
    omega

theorem a387890_unit_cube (u : GaussianInt) (hu : IsUnit u) : ∃ e : GaussianInt, e ^ 3 = u := by
  have hn : u.norm.natAbs = 1 := (Zsqrtd.norm_eq_one_iff).mpr hu
  have hn' : u.re * u.re + u.im * u.im = 1 := by
    have h0 : 0 ≤ u.norm := Zsqrtd.norm_nonneg (by norm_num) u
    have : u.norm = 1 := by omega
    rw [Zsqrtd.norm_def] at this
    linarith
  have hr : u.re = 0 ∨ u.re = 1 ∨ u.re = -1 := by
    have : u.re * u.re ≤ 1 := by nlinarith
    have : -1 ≤ u.re ∧ u.re ≤ 1 := by constructor <;> nlinarith
    omega
  rcases hr with h | h | h
  · refine ⟨-u, ?_⟩
    have him : u.im * u.im = 1 := by rw [h] at hn'; linarith
    ext <;> simp [pow_succ, h] ; linear_combination u.im * him
  · refine ⟨u, ?_⟩
    have him : u.im = 0 := by rw [h] at hn'; nlinarith
    ext <;> simp [pow_succ, h, him]
  · refine ⟨u, ?_⟩
    have him : u.im = 0 := by rw [h] at hn'; nlinarith
    ext <;> simp [pow_succ, h, him]

theorem a387890_H2 : ∀ u v : ℕ, 1 < u → Odd u → u ^ 2 + 1 ≠ 2 * v ^ 3 := by
  intro u v hu hodd heq
  obtain ⟨m, rfl⟩ := hodd
  have hm : (1 : ℤ) ≤ m := by omega
  have hv : ((m : ℤ) + 1) ^ 2 + (m : ℤ) ^ 2 = (v : ℤ) ^ 3 := by
    have : ((2 * m + 1 : ℕ) : ℤ) ^ 2 + 1 = 2 * (v : ℤ) ^ 3 := by exact_mod_cast heq
    push_cast at this
    linarith
  set β : GaussianInt := ⟨(m : ℤ) + 1, -(m : ℤ)⟩ with hβ
  set γ : GaussianInt := ⟨(m : ℤ) + 1, (m : ℤ)⟩ with hγ
  have hprod : β * γ = (v : GaussianInt) ^ 3 := by
    ext
    · simp [hβ, hγ, pow_succ]
      linear_combination hv
    · simp [hβ, hγ, pow_succ]
      ring
  have hcop : IsCoprime β γ := by
    refine ⟨γ - ⟨(m:ℤ)^2 + m, -((m:ℤ)^2 + m)⟩, ⟨-((m:ℤ)^2 + m), -((m:ℤ)^2 + m)⟩, ?_⟩
    ext
    · simp [hβ, hγ]
      ring
    · simp [hβ, hγ]
      ring
  obtain ⟨d, hd⟩ := exists_associated_pow_of_mul_eq_pow' hcop hprod
  obtain ⟨w, hw⟩ := hd
  obtain ⟨e, he⟩ := a387890_unit_cube (w : GaussianInt) w.isUnit
  obtain ⟨δ, hδ⟩ : ∃ δ : GaussianInt, δ ^ 3 = β := ⟨d * e, by rw [mul_pow, he]; exact hw⟩
  clear_value β γ
  subst hβ
  set p := δ.re
  set q := δ.im
  have hre : p ^ 3 - 3 * p * q ^ 2 = (m : ℤ) + 1 := by
    have := congrArg Zsqrtd.re hδ
    simp [pow_succ] at this
    simp only [p, q]
    linear_combination this
  have him : 3 * p ^ 2 * q - q ^ 3 = -(m : ℤ) := by
    have := congrArg Zsqrtd.im hδ
    simp [pow_succ] at this
    simp only [p, q]
    linear_combination this
  have hkey : (p - q) * (p ^ 2 + 4 * p * q + q ^ 2) = 1 := by
    linear_combination hre + him
  rcases a387890_key_int p q hkey with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2] at him; omega
  · rw [h1, h2] at him; omega

theorem OMA.solution : OMA.R_oeis_a387890_R1.H2 := a387890_H2
