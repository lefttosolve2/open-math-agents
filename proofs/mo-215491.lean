import OMAStatements.S_mo_215491
import Mathlib

open OMA.S_mo_215491

/-- `(y ^ (1/n)) ^ n = y` for `y ≥ 0`, `n ≠ 0`. -/
theorem OMA.m215491_root_pow (y n : ℝ) (hy : 0 ≤ y) (hn : n ≠ 0) : (y ^ (1 / n)) ^ n = y := by
  rw [← Real.rpow_mul hy, one_div, inv_mul_cancel₀ hn, Real.rpow_one]

/-- `(y ^ n) ^ (1/n) = y` for `y ≥ 0`, `n ≠ 0`. -/
theorem OMA.m215491_pow_root (y n : ℝ) (hy : 0 ≤ y) (hn : n ≠ 0) : (y ^ n) ^ (1 / n) = y := by
  rw [← Real.rpow_mul hy, one_div, mul_inv_cancel₀ hn, Real.rpow_one]

/-- Powers with positive exponent keep `[0,1]`. -/
theorem OMA.m215491_unit (y n : ℝ) (h0 : 0 ≤ y) (h1 : y ≤ 1) (hn : 0 ≤ n) :
    0 ≤ y ^ n ∧ y ^ n ≤ 1 :=
  ⟨Real.rpow_nonneg h0 n, Real.rpow_le_one h0 h1 hn⟩

theorem OMA.solution : type_of% @OMA.S_mo_215491.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp hp1 x hx
    obtain ⟨hx0, hx1⟩ := hx
    have hD : 0 < 1 - (1 - p) * x := by nlinarith
    have hA0 : 0 ≤ A1 p x := div_nonneg (by linarith) hD.le
    have hA1 : A1 p x ≤ 1 := by
      unfold A1
      rw [div_le_one hD]
      nlinarith
    refine ⟨⟨hA0, hA1⟩, ?_⟩
    have hpne : p ≠ 0 := hp.ne'
    have hA : A1 p (A1 p x) = (1 - A1 p x) / (1 - (1 - p) * A1 p x) := rfl
    rw [hA]
    have hA' : A1 p x = (1 - x) / (1 - (1 - p) * x) := rfl
    rw [hA']
    set D := 1 - (1 - p) * x with hDdef
    have hDne : D ≠ 0 := hD.ne'
    have hD2 : 1 - (1 - p) * ((1 - x) / D) = p / D := by
      field_simp
      rw [hDdef]
      ring
    have hN2 : 1 - (1 - x) / D = p * x / D := by
      field_simp
      rw [hDdef]
      ring
    rw [hD2, hN2]
    field_simp
  · intro n hn x hx
    obtain ⟨hx0, hx1⟩ := hx
    have hn0 : n ≠ 0 := hn.ne'
    obtain ⟨hu0, hu1⟩ := OMA.m215491_unit (1 - x) (1 / n) (by linarith) (by linarith)
      (by positivity)
    set u := (1 - x) ^ (1 / n) with hu
    obtain ⟨hv0, hv1⟩ := OMA.m215491_unit (1 - u) n (by linarith) (by linarith) hn.le
    have hA : A2 n x = 1 - (1 - u) ^ n := rfl
    refine ⟨⟨by rw [hA]; linarith, by rw [hA]; linarith⟩, ?_⟩
    have h1 : 1 - A2 n x = (1 - u) ^ n := by rw [hA]; ring
    show 1 - (1 - (1 - A2 n x) ^ (1 / n)) ^ n = x
    rw [h1, OMA.m215491_pow_root _ _ (by linarith) hn0]
    rw [show 1 - (1 - u) = u by ring, hu, OMA.m215491_root_pow _ _ (by linarith) hn0]
    ring
  · intro n hn x hx
    obtain ⟨hx0, hx1⟩ := hx
    have hn0 : n ≠ 0 := hn.ne'
    obtain ⟨hw0, hw1⟩ := OMA.m215491_unit x n hx0 hx1 hn.le
    obtain ⟨ha0, ha1⟩ := OMA.m215491_unit (1 - x ^ n) (1 / n) (by linarith) (by linarith)
      (by positivity)
    have hA : A3 n x = (1 - x ^ n) ^ (1 / n) := rfl
    refine ⟨⟨by rw [hA]; exact ha0, by rw [hA]; exact ha1⟩, ?_⟩
    show (1 - (A3 n x) ^ n) ^ (1 / n) = x
    rw [hA, OMA.m215491_root_pow _ _ (by linarith) hn0, show 1 - (1 - x ^ n) = x ^ n by ring,
      OMA.m215491_pow_root _ _ hx0 hn0]
