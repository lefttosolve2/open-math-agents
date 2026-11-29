import OMAStatements.S_oeis_a344710
import Mathlib

open OMA.S_oeis_a344710

namespace OA344710

theorem key (n x y w : ℤ) (hn : 0 ≤ n) (hx : n ≤ x) (hy : n ≤ y) (hw : 0 ≤ w) (hwx : w ≤ x)
    (hwy : w ≤ y) (h3 : n ≤ x + y - 2 * w) : 3 * n ^ 2 ≤ 4 * (x * y - w ^ 2) := by
  nlinarith [mul_nonneg (sub_nonneg.2 hwx) (sub_nonneg.2 hwy), mul_nonneg (sub_nonneg.2 hx) (sub_nonneg.2 hy),
    mul_nonneg (sub_nonneg.2 h3) hw, mul_nonneg (sub_nonneg.2 h3) (sub_nonneg.2 hwx),
    mul_nonneg (sub_nonneg.2 h3) (sub_nonneg.2 hwy), mul_nonneg (sub_nonneg.2 h3) hn,
    mul_nonneg (sub_nonneg.2 hx) hw, mul_nonneg (sub_nonneg.2 hy) hw]

theorem no_eq (n d : ℕ) (h : 3 * n ^ 2 = 4 * d ^ 2) : n = 0 := by
  by_contra hn
  have h3 : Irrational (Real.sqrt 3) := Nat.prime_three.irrational_sqrt
  apply h3
  refine ⟨(2 * d / n : ℚ), ?_⟩
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hR : (3 : ℝ) * (n : ℝ) ^ 2 = 4 * (d : ℝ) ^ 2 := by exact_mod_cast h
  push_cast
  have : (2 * (d : ℝ) / n) ^ 2 = 3 := by
    field_simp; linarith
  rw [← this, Real.sqrt_sq (by positivity)]

theorem solve : ∀ n : ℕ, 1 ≤ n → Real.sqrt (3 / 4) * n < (a n : ℝ) := by
  intro n hn
  have hne : {d : ℕ | ∃ A B C : ℤ × ℤ, Valid n A B C ∧ (d : ℤ) = |det2 A B C|}.Nonempty := by
    refine ⟨n ^ 2, (0, 0), ((n : ℤ), 0), (0, (n : ℤ)), ?_, ?_⟩
    · have hn0 : (n : ℤ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
      have hn1 : (1 : ℤ) ≤ n := by exact_mod_cast hn
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp only [det2, dot, Prod.fst_sub, Prod.snd_sub] <;> push_cast <;> ring_nf <;> nlinarith
    · simp only [det2]; push_cast; ring_nf; rw [abs_of_nonneg (by positivity)]
  obtain ⟨A, B, C, ⟨hdet, h1, h2, h3, h4, h5, h6⟩, hd⟩ := Nat.sInf_mem hne
  set d := a n with hdn
  have hd' : (d : ℤ) = |det2 A B C| := hd
  set x := dot (B - A) (B - A)
  set y := dot (C - A) (C - A)
  set w := dot (B - A) (C - A)
  have hdet2 : det2 A B C ^ 2 = x * y - w ^ 2 := by
    simp only [x, y, w, det2, dot, Prod.fst_sub, Prod.snd_sub]; ring
  have e2 : dot (A - B) (C - B) = x - w := by
    simp only [x, w, dot, Prod.fst_sub, Prod.snd_sub]; ring
  have e3 : dot (A - C) (B - C) = y - w := by
    simp only [y, w, dot, Prod.fst_sub, Prod.snd_sub]; ring
  have e4 : dot (C - B) (C - B) = x + y - 2 * w := by
    simp only [x, y, w, dot, Prod.fst_sub, Prod.snd_sub]; ring
  have e5 : dot (A - C) (A - C) = y := by
    simp only [y, dot, Prod.fst_sub, Prod.snd_sub]; ring
  rw [e2] at h2; rw [e3] at h3; rw [e4] at h5; rw [e5] at h6
  have hk := key n x y w (by positivity) h4 h6 h1 (by linarith) (by linarith) h5
  have hdsq : ((d : ℤ)) ^ 2 = x * y - w ^ 2 := by rw [hd', sq_abs, hdet2]
  have hle : 3 * (n : ℤ) ^ 2 ≤ 4 * (d : ℤ) ^ 2 := by rw [hdsq]; exact hk
  have hlt : 3 * (n : ℤ) ^ 2 < 4 * (d : ℤ) ^ 2 := by
    rcases hle.lt_or_eq with h | h
    · exact h
    · exfalso
      have : n = 0 := no_eq n d (by exact_mod_cast h)
      omega
  have hlt' : 3 * (n : ℝ) ^ 2 < 4 * (d : ℝ) ^ 2 := by exact_mod_cast hlt
  have hs : Real.sqrt (3 / 4) * n = Real.sqrt (3 / 4 * n ^ 2) := by
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]
  have hdpos : (0 : ℝ) < d := by
    by_contra hc
    have h0 : (d : ℝ) = 0 := le_antisymm (not_lt.mp hc) (Nat.cast_nonneg _)
    rw [h0] at hlt'
    nlinarith [sq_nonneg (n : ℝ)]
  rw [hs, Real.sqrt_lt' hdpos]
  nlinarith

end OA344710

theorem OMA.solution : type_of% @OMA.S_oeis_a344710.main := OA344710.solve
