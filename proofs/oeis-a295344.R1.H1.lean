import OMAReductions.R_oeis_a295344_R1

open Finset

namespace OEIS_A295344_H1

private lemma sq_dist_le_of_real {x y : ℤ} {M : ℤ} (h : (x : ℝ) ^ 2 + (y : ℝ) ^ 2 ≤ (M : ℝ)) :
    x ^ 2 + y ^ 2 ≤ M := by
  exact_mod_cast h

private lemma two_pt_mid (n : ℕ) (a b : ℤ × ℤ)
    (w : ℝ × ℝ)
    (hwa : ((a.1 : ℝ) - w.1) ^ 2 + ((a.2 : ℝ) - w.2) ^ 2 ≤ (n : ℝ) ^ 2)
    (hwb : ((b.1 : ℝ) - w.1) ^ 2 + ((b.2 : ℝ) - w.2) ^ 2 ≤ (n : ℝ) ^ 2) :
    (a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2 ≤ ((n : ℤ) * 2) ^ 2 := by
  have hreal : ((a.1 : ℝ) - b.1) ^ 2 + ((a.2 : ℝ) - b.2) ^ 2 ≤ ((n : ℝ) * 2) ^ 2 := by
    have hid : ((a.1 : ℝ) - b.1) ^ 2 + ((a.2 : ℝ) - b.2) ^ 2 =
        2 * (((a.1 : ℝ) - w.1) ^ 2 + ((a.2 : ℝ) - w.2) ^ 2) +
        2 * (((b.1 : ℝ) - w.1) ^ 2 + ((b.2 : ℝ) - w.2) ^ 2) -
        (((a.1 : ℝ) + b.1 - 2 * w.1) ^ 2 + ((a.2 : ℝ) + b.2 - 2 * w.2) ^ 2) := by ring
    have hnn : 0 ≤ ((a.1 : ℝ) + b.1 - 2 * w.1) ^ 2 + ((a.2 : ℝ) + b.2 - 2 * w.2) ^ 2 := by positivity
    linarith
  exact_mod_cast hreal

private lemma circum_radius_le (n d : ℕ) (a b c : ℤ × ℤ) (w : ℝ × ℝ)
    (wA wB wC W U V R2 : ℤ)
    (hwA_pos : 0 < wA) (hwB_pos : 0 < wB) (hwC_pos : 0 < wC) (hW_pos : 0 < W)
    (hW_eq : W = wA + wB + wC)
    (hWU : W * U = (d : ℤ) * (wA * a.1 + wB * b.1 + wC * c.1))
    (hWV : W * V = (d : ℤ) * (wA * a.2 + wB * b.2 + wC * c.2))
    (hRA : ((d : ℤ) * a.1 - U) ^ 2 + ((d : ℤ) * a.2 - V) ^ 2 = R2)
    (hRB : ((d : ℤ) * b.1 - U) ^ 2 + ((d : ℤ) * b.2 - V) ^ 2 = R2)
    (hRC : ((d : ℤ) * c.1 - U) ^ 2 + ((d : ℤ) * c.2 - V) ^ 2 = R2)
    (hwa : ((a.1 : ℝ) - w.1) ^ 2 + ((a.2 : ℝ) - w.2) ^ 2 ≤ (n : ℝ) ^ 2)
    (hwb : ((b.1 : ℝ) - w.1) ^ 2 + ((b.2 : ℝ) - w.2) ^ 2 ≤ (n : ℝ) ^ 2)
    (hwc : ((c.1 : ℝ) - w.1) ^ 2 + ((c.2 : ℝ) - w.2) ^ 2 ≤ (n : ℝ) ^ 2) :
    R2 ≤ ((n : ℤ) * d) ^ 2 := by
  have hWU_r : (W : ℝ) * U = (d : ℝ) * (wA * a.1 + wB * b.1 + wC * c.1) := by exact_mod_cast hWU
  have hWV_r : (W : ℝ) * V = (d : ℝ) * (wA * a.2 + wB * b.2 + wC * c.2) := by exact_mod_cast hWV
  have hRA_r : ((d : ℝ) * a.1 - U) ^ 2 + ((d : ℝ) * a.2 - V) ^ 2 = (R2 : ℝ) := by exact_mod_cast hRA
  have hRB_r : ((d : ℝ) * b.1 - U) ^ 2 + ((d : ℝ) * b.2 - V) ^ 2 = (R2 : ℝ) := by exact_mod_cast hRB
  have hRC_r : ((d : ℝ) * c.1 - U) ^ 2 + ((d : ℝ) * c.2 - V) ^ 2 = (R2 : ℝ) := by exact_mod_cast hRC
  have hW_r : (W : ℝ) = wA + wB + wC := by exact_mod_cast hW_eq
  have hsum_id :
      (d : ℝ) ^ 2 * ((wA : ℝ) * (((a.1 : ℝ) - w.1) ^ 2 + ((a.2 : ℝ) - w.2) ^ 2) +
          (wB : ℝ) * (((b.1 : ℝ) - w.1) ^ 2 + ((b.2 : ℝ) - w.2) ^ 2) +
          (wC : ℝ) * (((c.1 : ℝ) - w.1) ^ 2 + ((c.2 : ℝ) - w.2) ^ 2)) =
        (W : ℝ) * (R2 : ℝ) + (W : ℝ) * (((U : ℝ) - d * w.1) ^ 2 + ((V : ℝ) - d * w.2) ^ 2) := by
    have h1 : (wA : ℝ) * (((d : ℝ) * a.1 - U) ^ 2 + ((d : ℝ) * a.2 - V) ^ 2) +
        (wB : ℝ) * (((d : ℝ) * b.1 - U) ^ 2 + ((d : ℝ) * b.2 - V) ^ 2) +
        (wC : ℝ) * (((d : ℝ) * c.1 - U) ^ 2 + ((d : ℝ) * c.2 - V) ^ 2) = (W : ℝ) * (R2 : ℝ) := by
      rw [hRA_r, hRB_r, hRC_r, hW_r]
      ring
    linear_combination h1 + (2 * (w.1 * d - U)) * hWU_r + (2 * (w.2 * d - V)) * hWV_r +
      (U ^ 2 + V ^ 2 - (w.1 * d) ^ 2 - (w.2 * d) ^ 2) * hW_r
  have hwA_r : (0 : ℝ) ≤ wA := by exact_mod_cast hwA_pos.le
  have hwB_r : (0 : ℝ) ≤ wB := by exact_mod_cast hwB_pos.le
  have hwC_r : (0 : ℝ) ≤ wC := by exact_mod_cast hwC_pos.le
  have hW_r_pos : (0 : ℝ) < W := by exact_mod_cast hW_pos
  have hlhs : (d : ℝ) ^ 2 * ((wA : ℝ) * (((a.1 : ℝ) - w.1) ^ 2 + ((a.2 : ℝ) - w.2) ^ 2) +
        (wB : ℝ) * (((b.1 : ℝ) - w.1) ^ 2 + ((b.2 : ℝ) - w.2) ^ 2) +
        (wC : ℝ) * (((c.1 : ℝ) - w.1) ^ 2 + ((c.2 : ℝ) - w.2) ^ 2)) ≤
      (W : ℝ) * ((n : ℝ) * d) ^ 2 := by
    have hle1 : (wA : ℝ) * (((a.1 : ℝ) - w.1) ^ 2 + ((a.2 : ℝ) - w.2) ^ 2) +
        (wB : ℝ) * (((b.1 : ℝ) - w.1) ^ 2 + ((b.2 : ℝ) - w.2) ^ 2) +
        (wC : ℝ) * (((c.1 : ℝ) - w.1) ^ 2 + ((c.2 : ℝ) - w.2) ^ 2) ≤ (W : ℝ) * (n : ℝ) ^ 2 := by
      rw [hW_r]
      nlinarith only [hwA_r, hwB_r, hwC_r, hwa, hwb, hwc]
    calc (d : ℝ) ^ 2 * _ ≤ (d : ℝ) ^ 2 * ((W : ℝ) * (n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hle1 (sq_nonneg _)
      _ = (W : ℝ) * ((n : ℝ) * d) ^ 2 := by ring
  have hnn : 0 ≤ (W : ℝ) * (((U : ℝ) - d * w.1) ^ 2 + ((V : ℝ) - d * w.2) ^ 2) := by positivity
  have hWR : (W : ℝ) * (R2 : ℝ) ≤ (W : ℝ) * ((n : ℝ) * d) ^ 2 := by linarith only [hsum_id, hlhs, hnn]
  have hR_real : (R2 : ℝ) ≤ ((n : ℝ) * d) ^ 2 := le_of_mul_le_mul_left hWR hW_r_pos
  exact_mod_cast hR_real

private lemma acute_circum (n : ℕ) (a b c : ℤ × ℤ)
    (ha1 : 0 ≤ a.1 ∧ a.1 ≤ 2 * (n : ℤ)) (ha2 : 0 ≤ a.2 ∧ a.2 ≤ 2 * (n : ℤ))
    (hb1 : 0 ≤ b.1 ∧ b.1 ≤ 2 * (n : ℤ)) (hb2 : 0 ≤ b.2 ∧ b.2 ≤ 2 * (n : ℤ))
    (hc1 : 0 ≤ c.1 ∧ c.1 ≤ 2 * (n : ℤ)) (hc2 : 0 ≤ c.2 ∧ c.2 ≤ 2 * (n : ℤ))
    (w : ℝ × ℝ)
    (hwa : ((a.1 : ℝ) - w.1) ^ 2 + ((a.2 : ℝ) - w.2) ^ 2 ≤ (n : ℝ) ^ 2)
    (hwb : ((b.1 : ℝ) - w.1) ^ 2 + ((b.2 : ℝ) - w.2) ^ 2 ≤ (n : ℝ) ^ 2)
    (hwc : ((c.1 : ℝ) - w.1) ^ 2 + ((c.2 : ℝ) - w.2) ^ 2 ≤ (n : ℝ) ^ 2)
    (hdA : 0 < (b.1 - a.1) * (c.1 - a.1) + (b.2 - a.2) * (c.2 - a.2))
    (hdB : 0 < (a.1 - b.1) * (c.1 - b.1) + (a.2 - b.2) * (c.2 - b.2))
    (hdC : 0 < (a.1 - c.1) * (b.1 - c.1) + (a.2 - c.2) * (b.2 - c.2)) :
    ∃ d : ℕ, 1 ≤ d ∧ d ≤ 16 * n ^ 2 + 2 ∧
      ∃ u v : ℕ, u ≤ 2 * n * d ∧ v ≤ 2 * n * d ∧
        ((d : ℤ) * a.1 - u) ^ 2 + ((d : ℤ) * a.2 - v) ^ 2 ≤ ((n : ℤ) * d) ^ 2 ∧
        ((d : ℤ) * b.1 - u) ^ 2 + ((d : ℤ) * b.2 - v) ^ 2 ≤ ((n : ℤ) * d) ^ 2 ∧
        ((d : ℤ) * c.1 - u) ^ 2 + ((d : ℤ) * c.2 - v) ^ 2 ≤ ((n : ℤ) * d) ^ 2 := by
  have hbc_pos : 0 < (b.1 - c.1) ^ 2 + (b.2 - c.2) ^ 2 := by
    by_contra hle
    have h0 : (b.1 - c.1) ^ 2 + (b.2 - c.2) ^ 2 = 0 := by nlinarith only [hle]
    have h1 : b.1 = c.1 := by nlinarith only [h0]
    have h2 : b.2 = c.2 := by nlinarith only [h0]
    rw [h1, h2] at hdB
    simp only [sub_self, mul_zero, add_zero] at hdB
    omega
  have hca_pos : 0 < (c.1 - a.1) ^ 2 + (c.2 - a.2) ^ 2 := by
    by_contra hle
    have h0 : (c.1 - a.1) ^ 2 + (c.2 - a.2) ^ 2 = 0 := by nlinarith only [hle]
    have h1 : c.1 = a.1 := by nlinarith only [h0]
    have h2 : c.2 = a.2 := by nlinarith only [h0]
    rw [h1, h2] at hdC
    simp only [sub_self] at hdC
    omega
  have hab_pos : 0 < (a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2 := by
    by_contra hle
    have h0 : (a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2 = 0 := by nlinarith only [hle]
    have h1 : a.1 = b.1 := by nlinarith only [h0]
    have h2 : a.2 = b.2 := by nlinarith only [h0]
    rw [h1, h2] at hdA
    simp only [sub_self] at hdA
    omega
  let dA := (b.1 - a.1) * (c.1 - a.1) + (b.2 - a.2) * (c.2 - a.2)
  let dB := (a.1 - b.1) * (c.1 - b.1) + (a.2 - b.2) * (c.2 - b.2)
  let dC := (a.1 - c.1) * (b.1 - c.1) + (a.2 - c.2) * (b.2 - c.2)
  let wA := ((b.1 - c.1) ^ 2 + (b.2 - c.2) ^ 2) * dA
  let wB := ((c.1 - a.1) ^ 2 + (c.2 - a.2) ^ 2) * dB
  let wC := ((a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2) * dC
  let W := wA + wB + wC
  let det := (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)
  let D := 2 * det
  have h2W : 2 * W = D ^ 2 := by
    dsimp [W, wA, wB, wC, dA, dB, dC, D, det]
    ring
  have hwA_pos : 0 < wA := mul_pos hbc_pos hdA
  have hwB_pos : 0 < wB := mul_pos hca_pos hdB
  have hwC_pos : 0 < wC := mul_pos hab_pos hdC
  have hW_pos : 0 < W := by dsimp [W]; omega
  have hD_ne : D ≠ 0 := by
    intro h0
    rw [h0] at h2W
    omega
  let d : ℕ := D.natAbs
  have hd_pos : 1 ≤ d := Int.natAbs_pos.mpr hD_ne
  have hd_le : d ≤ 16 * n ^ 2 + 2 := by
    have hdet_bnd : det.natAbs ≤ 8 * n ^ 2 := by
      have hb1a : |b.1 - a.1| ≤ 2 * (n : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
      have hc2a : |c.2 - a.2| ≤ 2 * (n : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
      have hb2a : |b.2 - a.2| ≤ 2 * (n : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
      have hc1a : |c.1 - a.1| ≤ 2 * (n : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
      have h1 : |(b.1 - a.1) * (c.2 - a.2)| ≤ 4 * (n : ℤ) ^ 2 := by
        rw [abs_mul]
        nlinarith only [hb1a, hc2a, abs_nonneg (b.1 - a.1), abs_nonneg (c.2 - a.2)]
      have h2 : |(b.2 - a.2) * (c.1 - a.1)| ≤ 4 * (n : ℤ) ^ 2 := by
        rw [abs_mul]
        nlinarith only [hb2a, hc1a, abs_nonneg (b.2 - a.2), abs_nonneg (c.1 - a.1)]
      have hdet : |det| ≤ 8 * (n : ℤ) ^ 2 := by
        dsimp [det]
        exact (abs_sub _ _).trans (by linarith only [h1, h2])
      have hcast : (det.natAbs : ℤ) ≤ 8 * (n : ℤ) ^ 2 := by
        simpa [Int.natAbs_abs] using hdet
      exact_mod_cast hcast
    have hd_eq : d = 2 * det.natAbs := by
      dsimp [d, D]
      rw [Int.natAbs_mul]
      rfl
    omega
  let b2 := (b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2
  let c2 := (c.1 - a.1) ^ 2 + (c.2 - a.2) ^ 2
  let Ux := D * a.1 + b2 * (c.2 - a.2) - c2 * (b.2 - a.2)
  let Vy := D * a.2 + (b.1 - a.1) * c2 - (c.1 - a.1) * b2
  let sgn : ℤ := if 0 ≤ D then 1 else -1
  let U := sgn * Ux
  let V := sgn * Vy
  have hsgn_D : (d : ℤ) = sgn * D := by
    dsimp [d, sgn]
    split_ifs with h
    · rw [Int.natAbs_of_nonneg h, one_mul]
    · rw [Int.ofNat_natAbs_of_nonpos (le_of_not_ge h)]
      ring
  have hsgn_sq : sgn ^ 2 = 1 := by dsimp [sgn]; split_ifs <;> norm_num
  have hWU : W * U = (d : ℤ) * (wA * a.1 + wB * b.1 + wC * c.1) := by
    rw [hsgn_D]
    dsimp [U, Ux, W, wA, wB, wC, dA, dB, dC, b2, c2, D, det]
    ring
  have hWV : W * V = (d : ℤ) * (wA * a.2 + wB * b.2 + wC * c.2) := by
    rw [hsgn_D]
    dsimp [V, Vy, W, wA, wB, wC, dA, dB, dC, b2, c2, D, det]
    ring
  have hU_bnd : 0 ≤ U ∧ U ≤ 2 * (n : ℤ) * d := by
    have hd0 : (0 : ℤ) ≤ d := by positivity
    have h1 : 0 ≤ W * U := by
      rw [hWU]
      exact mul_nonneg hd0 (add_nonneg (add_nonneg (mul_nonneg hwA_pos.le ha1.1)
        (mul_nonneg hwB_pos.le hb1.1)) (mul_nonneg hwC_pos.le hc1.1))
    have h2 : W * U ≤ W * (2 * (n : ℤ) * d) := by
      rw [hWU]
      have hsum : wA * a.1 + wB * b.1 + wC * c.1 ≤ (wA + wB + wC) * (2 * (n : ℤ)) := by
        nlinarith only [hwA_pos, hwB_pos, hwC_pos, ha1.2, hb1.2, hc1.2]
      calc (d : ℤ) * (wA * a.1 + wB * b.1 + wC * c.1)
          ≤ (d : ℤ) * ((wA + wB + wC) * (2 * (n : ℤ))) := mul_le_mul_of_nonneg_left hsum hd0
        _ = W * (2 * (n : ℤ) * d) := by dsimp [W]; ring
    exact ⟨nonneg_of_mul_nonneg_right h1 hW_pos, le_of_mul_le_mul_left h2 hW_pos⟩
  have hV_bnd : 0 ≤ V ∧ V ≤ 2 * (n : ℤ) * d := by
    have hd0 : (0 : ℤ) ≤ d := by positivity
    have h1 : 0 ≤ W * V := by
      rw [hWV]
      exact mul_nonneg hd0 (add_nonneg (add_nonneg (mul_nonneg hwA_pos.le ha2.1)
        (mul_nonneg hwB_pos.le hb2.1)) (mul_nonneg hwC_pos.le hc2.1))
    have h2 : W * V ≤ W * (2 * (n : ℤ) * d) := by
      rw [hWV]
      have hsum : wA * a.2 + wB * b.2 + wC * c.2 ≤ (wA + wB + wC) * (2 * (n : ℤ)) := by
        nlinarith only [hwA_pos, hwB_pos, hwC_pos, ha2.2, hb2.2, hc2.2]
      calc (d : ℤ) * (wA * a.2 + wB * b.2 + wC * c.2)
          ≤ (d : ℤ) * ((wA + wB + wC) * (2 * (n : ℤ))) := mul_le_mul_of_nonneg_left hsum hd0
        _ = W * (2 * (n : ℤ) * d) := by dsimp [W]; ring
    exact ⟨nonneg_of_mul_nonneg_right h1 hW_pos, le_of_mul_le_mul_left h2 hW_pos⟩
  let u := U.toNat
  let v := V.toNat
  have hu_eq : (u : ℤ) = U := Int.toNat_of_nonneg hU_bnd.1
  have hv_eq : (v : ℤ) = V := Int.toNat_of_nonneg hV_bnd.1
  have hu_le : u ≤ 2 * n * d := by
    have : (u : ℤ) ≤ ((2 * n * d : ℕ) : ℤ) := by
      push_cast
      rw [hu_eq]
      exact hU_bnd.2
    exact_mod_cast this
  have hv_le : v ≤ 2 * n * d := by
    have : (v : ℤ) ≤ ((2 * n * d : ℕ) : ℤ) := by
      push_cast
      rw [hv_eq]
      exact hV_bnd.2
    exact_mod_cast this
  let R2 : ℤ := ((d : ℤ) * a.1 - U) ^ 2 + ((d : ℤ) * a.2 - V) ^ 2
  have hR_eqB : ((d : ℤ) * b.1 - U) ^ 2 + ((d : ℤ) * b.2 - V) ^ 2 = R2 := by
    dsimp [R2, U, V]
    rw [hsgn_D]
    calc (sgn * D * b.1 - sgn * Ux) ^ 2 + (sgn * D * b.2 - sgn * Vy) ^ 2
        = sgn ^ 2 * ((D * b.1 - Ux) ^ 2 + (D * b.2 - Vy) ^ 2) := by ring
      _ = sgn ^ 2 * ((D * a.1 - Ux) ^ 2 + (D * a.2 - Vy) ^ 2) := by
          congr 1
          dsimp [Ux, Vy, b2, c2, D, det]
          ring
      _ = (sgn * D * a.1 - sgn * Ux) ^ 2 + (sgn * D * a.2 - sgn * Vy) ^ 2 := by ring
  have hR_eqC : ((d : ℤ) * c.1 - U) ^ 2 + ((d : ℤ) * c.2 - V) ^ 2 = R2 := by
    dsimp [R2, U, V]
    rw [hsgn_D]
    calc (sgn * D * c.1 - sgn * Ux) ^ 2 + (sgn * D * c.2 - sgn * Vy) ^ 2
        = sgn ^ 2 * ((D * c.1 - Ux) ^ 2 + (D * c.2 - Vy) ^ 2) := by ring
      _ = sgn ^ 2 * ((D * a.1 - Ux) ^ 2 + (D * a.2 - Vy) ^ 2) := by
          congr 1
          dsimp [Ux, Vy, b2, c2, D, det]
          ring
      _ = (sgn * D * a.1 - sgn * Ux) ^ 2 + (sgn * D * a.2 - sgn * Vy) ^ 2 := by ring
  have hR2_le : R2 ≤ ((n : ℤ) * d) ^ 2 :=
    circum_radius_le n d a b c w wA wB wC W U V R2 hwA_pos hwB_pos hwC_pos hW_pos rfl
      hWU hWV rfl hR_eqB hR_eqC hwa hwb hwc
  refine ⟨d, hd_pos, hd_le, u, v, hu_le, hv_le, ?_, ?_, ?_⟩
  · rw [hu_eq, hv_eq]; exact hR2_le
  · rw [hu_eq, hv_eq, hR_eqB]; exact hR2_le
  · rw [hu_eq, hv_eq, hR_eqC]; exact hR2_le

end OEIS_A295344_H1

theorem OMA.solution : OMA.R_oeis_a295344_R1.H1 := by
  intro n t ht hcard ⟨w, hw⟩
  have hmem : ∀ p ∈ t, (0 ≤ p.1 ∧ p.1 ≤ 2 * (n : ℤ)) ∧ (0 ≤ p.2 ∧ p.2 ≤ 2 * (n : ℤ)) := by
    intro p hp
    have hbox := Finset.mem_product.mp (ht hp)
    exact ⟨Finset.mem_Icc.mp hbox.1, Finset.mem_Icc.mp hbox.2⟩
  interval_cases hc : t.card
  · refine ⟨1, le_rfl, by omega, 0, 0, by omega, by omega, ?_⟩
    intro p hp
    rw [Finset.card_eq_zero.mp hc] at hp
    simp at hp
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc
    subst ha
    have ha' := hmem a (Finset.mem_singleton_self a)
    refine ⟨1, le_rfl, by omega, a.1.toNat, a.2.toNat, by omega, by omega, ?_⟩
    intro p hp
    rw [Finset.mem_singleton.mp hp]
    rw [Int.toNat_of_nonneg ha'.1.1, Int.toNat_of_nonneg ha'.2.1]
    simp
  · obtain ⟨a, b, hab, ht_eq⟩ := Finset.card_eq_two.mp hc
    subst ht_eq
    have ha' := hmem a (by simp)
    have hb' := hmem b (by simp)
    have h2 := OEIS_A295344_H1.two_pt_mid n a b w
      (hw a (by simp)) (hw b (by simp))
    refine ⟨2, by omega, by omega, (a.1 + b.1).toNat, (a.2 + b.2).toNat, by omega, by omega, ?_⟩
    intro p hp
    have hu : ((a.1 + b.1).toNat : ℤ) = a.1 + b.1 := Int.toNat_of_nonneg (by omega)
    have hv : ((a.2 + b.2).toNat : ℤ) = a.2 + b.2 := Int.toNat_of_nonneg (by omega)
    rw [hu, hv]
    rcases Finset.mem_insert.mp hp with rfl | hp'
    · calc ((2 : ℤ) * p.1 - (p.1 + b.1)) ^ 2 + ((2 : ℤ) * p.2 - (p.2 + b.2)) ^ 2
          = (p.1 - b.1) ^ 2 + (p.2 - b.2) ^ 2 := by ring
        _ ≤ ((n : ℤ) * 2) ^ 2 := h2
    · rw [Finset.mem_singleton.mp hp']
      calc ((2 : ℤ) * b.1 - (a.1 + b.1)) ^ 2 + ((2 : ℤ) * b.2 - (a.2 + b.2)) ^ 2
          = (a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2 := by ring
        _ ≤ ((n : ℤ) * 2) ^ 2 := h2
  · obtain ⟨a, b, c, hab, hac, hbc, ht_eq⟩ := Finset.card_eq_three.mp hc
    subst ht_eq
    have ha' := hmem a (by simp)
    have hb' := hmem b (by simp)
    have hc' := hmem c (by simp)
    have hwa := hw a (by simp)
    have hwb := hw b (by simp)
    have hwc := hw c (by simp)
    by_cases hdA : (b.1 - a.1) * (c.1 - a.1) + (b.2 - a.2) * (c.2 - a.2) ≤ 0
    · have h2 := OEIS_A295344_H1.two_pt_mid n b c w hwb hwc
      refine ⟨2, by omega, by omega, (b.1 + c.1).toNat, (b.2 + c.2).toNat, by omega, by omega, ?_⟩
      intro p hp
      have hu : ((b.1 + c.1).toNat : ℤ) = b.1 + c.1 := Int.toNat_of_nonneg (by omega)
      have hv : ((b.2 + c.2).toNat : ℤ) = b.2 + c.2 := Int.toNat_of_nonneg (by omega)
      rw [hu, hv]
      rcases Finset.mem_insert.mp hp with rfl | hp1
      · calc ((2 : ℤ) * p.1 - (b.1 + c.1)) ^ 2 + ((2 : ℤ) * p.2 - (b.2 + c.2)) ^ 2
            = (b.1 - c.1) ^ 2 + (b.2 - c.2) ^ 2 +
              4 * ((b.1 - p.1) * (c.1 - p.1) + (b.2 - p.2) * (c.2 - p.2)) := by ring
          _ ≤ (b.1 - c.1) ^ 2 + (b.2 - c.2) ^ 2 := by linarith
          _ ≤ ((n : ℤ) * 2) ^ 2 := h2
      · rcases Finset.mem_insert.mp hp1 with rfl | hp2
        · calc ((2 : ℤ) * p.1 - (p.1 + c.1)) ^ 2 + ((2 : ℤ) * p.2 - (p.2 + c.2)) ^ 2
              = (p.1 - c.1) ^ 2 + (p.2 - c.2) ^ 2 := by ring
            _ ≤ ((n : ℤ) * 2) ^ 2 := h2
        · rw [Finset.mem_singleton.mp hp2]
          calc ((2 : ℤ) * c.1 - (b.1 + c.1)) ^ 2 + ((2 : ℤ) * c.2 - (b.2 + c.2)) ^ 2
              = (b.1 - c.1) ^ 2 + (b.2 - c.2) ^ 2 := by ring
            _ ≤ ((n : ℤ) * 2) ^ 2 := h2
    · by_cases hdB : (a.1 - b.1) * (c.1 - b.1) + (a.2 - b.2) * (c.2 - b.2) ≤ 0
      · have h2 := OEIS_A295344_H1.two_pt_mid n a c w hwa hwc
        refine ⟨2, by omega, by omega, (a.1 + c.1).toNat, (a.2 + c.2).toNat, by omega, by omega, ?_⟩
        intro p hp
        have hu : ((a.1 + c.1).toNat : ℤ) = a.1 + c.1 := Int.toNat_of_nonneg (by omega)
        have hv : ((a.2 + c.2).toNat : ℤ) = a.2 + c.2 := Int.toNat_of_nonneg (by omega)
        rw [hu, hv]
        rcases Finset.mem_insert.mp hp with rfl | hp1
        · calc ((2 : ℤ) * p.1 - (p.1 + c.1)) ^ 2 + ((2 : ℤ) * p.2 - (p.2 + c.2)) ^ 2
              = (p.1 - c.1) ^ 2 + (p.2 - c.2) ^ 2 := by ring
            _ ≤ ((n : ℤ) * 2) ^ 2 := h2
        · rcases Finset.mem_insert.mp hp1 with rfl | hp2
          · calc ((2 : ℤ) * p.1 - (a.1 + c.1)) ^ 2 + ((2 : ℤ) * p.2 - (a.2 + c.2)) ^ 2
                = (a.1 - c.1) ^ 2 + (a.2 - c.2) ^ 2 +
                  4 * ((a.1 - p.1) * (c.1 - p.1) + (a.2 - p.2) * (c.2 - p.2)) := by ring
              _ ≤ (a.1 - c.1) ^ 2 + (a.2 - c.2) ^ 2 := by linarith
              _ ≤ ((n : ℤ) * 2) ^ 2 := h2
          · rw [Finset.mem_singleton.mp hp2]
            calc ((2 : ℤ) * c.1 - (a.1 + c.1)) ^ 2 + ((2 : ℤ) * c.2 - (a.2 + c.2)) ^ 2
                = (a.1 - c.1) ^ 2 + (a.2 - c.2) ^ 2 := by ring
              _ ≤ ((n : ℤ) * 2) ^ 2 := h2
      · by_cases hdC : (a.1 - c.1) * (b.1 - c.1) + (a.2 - c.2) * (b.2 - c.2) ≤ 0
        · have h2 := OEIS_A295344_H1.two_pt_mid n a b w hwa hwb
          refine ⟨2, by omega, by omega, (a.1 + b.1).toNat, (a.2 + b.2).toNat, by omega, by omega, ?_⟩
          intro p hp
          have hu : ((a.1 + b.1).toNat : ℤ) = a.1 + b.1 := Int.toNat_of_nonneg (by omega)
          have hv : ((a.2 + b.2).toNat : ℤ) = a.2 + b.2 := Int.toNat_of_nonneg (by omega)
          rw [hu, hv]
          rcases Finset.mem_insert.mp hp with rfl | hp1
          · calc ((2 : ℤ) * p.1 - (p.1 + b.1)) ^ 2 + ((2 : ℤ) * p.2 - (p.2 + b.2)) ^ 2
                = (p.1 - b.1) ^ 2 + (p.2 - b.2) ^ 2 := by ring
              _ ≤ ((n : ℤ) * 2) ^ 2 := h2
          · rcases Finset.mem_insert.mp hp1 with rfl | hp2
            · calc ((2 : ℤ) * p.1 - (a.1 + p.1)) ^ 2 + ((2 : ℤ) * p.2 - (a.2 + p.2)) ^ 2
                  = (a.1 - p.1) ^ 2 + (a.2 - p.2) ^ 2 := by ring
                _ ≤ ((n : ℤ) * 2) ^ 2 := h2
            · rw [Finset.mem_singleton.mp hp2]
              calc ((2 : ℤ) * c.1 - (a.1 + b.1)) ^ 2 + ((2 : ℤ) * c.2 - (a.2 + b.2)) ^ 2
                  = (a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2 +
                    4 * ((a.1 - c.1) * (b.1 - c.1) + (a.2 - c.2) * (b.2 - c.2)) := by ring
                _ ≤ (a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2 := by linarith
                _ ≤ ((n : ℤ) * 2) ^ 2 := h2
        · obtain ⟨d, hd1, hd2, u, v, hu, hv, hda, hdb, hdc⟩ :=
            OEIS_A295344_H1.acute_circum n a b c ha'.1 ha'.2 hb'.1 hb'.2 hc'.1 hc'.2
              w hwa hwb hwc (not_le.mp hdA) (not_le.mp hdB) (not_le.mp hdC)
          refine ⟨d, hd1, hd2, u, v, hu, hv, ?_⟩
          intro p hp
          rcases Finset.mem_insert.mp hp with rfl | hp1
          · exact hda
          · rcases Finset.mem_insert.mp hp1 with rfl | hp2
            · exact hdb
            · rw [Finset.mem_singleton.mp hp2]; exact hdc
