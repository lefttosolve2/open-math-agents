import OMAReductions.R_oeis_a145376_R2

open OMA.S_oeis_a145376

private def tri (j : ℕ) : ℕ := j * (j + 1) / 2

private theorem double_tri (j : ℕ) : tri j * 2 = j * (j + 1) :=
  Nat.div_mul_cancel (Nat.two_dvd_mul_add_one j)

private theorem ceil_of_gap {x n d : ℕ} (hsum : tri n = x + tri d) (hgap : tri d < n) :
    triCeil x = tri n := by
  apply IsLeast.csInf_eq
  refine ⟨⟨⟨n, rfl⟩, by omega⟩, ?_⟩
  rintro _ ⟨⟨j, rfl⟩, hx⟩
  change x ≤ tri j at hx
  change tri n ≤ tri j
  by_cases h : n ≤ j
  · exact Nat.div_le_div_right (Nat.mul_le_mul h (by omega))
  · have hj : j + 1 ≤ n := by omega
    nlinarith only [double_tri j, double_tri n, hsum, hgap, hx,
      Nat.mul_le_mul_left j hj, Nat.mul_le_mul_left n hj]

private theorem factor_gap {m d x : ℕ} (hm : 0 < m)
    (hprod : 2 * x = m * (m + 2 * d + 1))
    (hw : (m + 2 * d + 1 - (m + 2)) ^ 2 < 8 * m + 1) :
    IsTriangular (triCeil x - x) := by
  have hsum : tri (m + d) = x + tri d := by
    nlinarith only [double_tri (m + d), double_tri d, hprod]
  have hgap : tri d < m + d := by
    cases d with
    | zero => simpa [tri] using hm
    | succ k =>
      have he : m + 2 * (k + 1) + 1 - (m + 2) = 2 * k + 1 := by omega
      rw [he] at hw
      nlinarith only [double_tri (k + 1), hw]
  refine ⟨d, ?_⟩
  change triCeil x - x = tri d
  rw [ceil_of_gap hsum hgap, hsum, Nat.add_sub_cancel_left]

theorem OMA.solution : OMA.R_oeis_a145376_R2.H3 := by
  intro P q hp hP hq hlo hhi
  obtain ⟨a, ha⟩ := hp.odd_iff.mpr hP
  by_cases h : q ≤ a
  · have he : P = 2 * q + 2 * (a - q) + 1 := by omega
    apply factor_gap (m := 2 * q) (d := a - q) (by have := hq.pos; omega)
    · rw [← he]
      ring
    · rw [← he]
      simpa only [show 8 * (2 * q) = 16 * q by ring] using hlo
  · have he : 2 * q = P + 2 * (q - (a + 1)) + 1 := by omega
    apply factor_gap (m := P) (d := q - (a + 1)) (by omega)
    · rw [← he]
      ring
    · rwa [← he]
