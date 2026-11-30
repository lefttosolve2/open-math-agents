import OMAStatements.S_mo_449544
import Mathlib

namespace OMA.P_mo_449544

open OMA.S_mo_449544

def d3 (a b c : Fin 3 → ℝ) : ℝ :=
  a 0 * b 1 * c 2 - a 0 * b 2 * c 1 - a 1 * b 0 * c 2 + a 1 * b 2 * c 0
    + a 2 * b 0 * c 1 - a 2 * b 1 * c 0

lemma det_eq (a b c : Fin 3 → ℝ) : (Matrix.of ![a, b, c]).det = d3 a b c := by
  simp [Matrix.det_fin_three, d3]

lemma gen (l0 l1 l2 v w t : Fin 3 → ℝ) :
    (d3 l0 l1 l2) ^ 2 * d3 v w t =
      d3 v l1 l2 * (d3 l0 w l2 * d3 l0 l1 t - d3 l0 l1 w * d3 l0 t l2)
      - d3 l0 v l2 * (d3 w l1 l2 * d3 l0 l1 t - d3 l0 l1 w * d3 t l1 l2)
      + d3 l0 l1 v * (d3 w l1 l2 * d3 l0 t l2 - d3 l0 w l2 * d3 t l1 l2) := by
  unfold d3
  ring

lemma key (l0 l1 l2 v w t : Fin 3 → ℝ) (h1 : d3 l0 l1 v = 0) (h2 : d3 w l1 l2 = 0)
    (h3 : d3 l0 t l2 = 0) :
    (d3 l0 l1 l2) ^ 2 * d3 v w t =
      d3 v l1 l2 * d3 l0 w l2 * d3 l0 l1 t + d3 l0 v l2 * d3 l0 l1 w * d3 t l1 l2 := by
  have h := gen l0 l1 l2 v w t
  rw [h1, h2, h3] at h
  rw [h]
  ring

lemma ratio (p q r s m n : ℝ) (hq : q ≠ 0) (hs : s ≠ 0) (hn : n ≠ 0) :
    p * r * n + q * s * m = 0 ↔ (p / q) * (r / s) = -m / n := by
  rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero hq hs) hn]
  constructor
  · intro h
    linarith
  · intro h
    linarith

lemma fin (x0 x1 x2 y0 y1 y2 z0 z1 z2 : ℝ) (h1 : x0 * y0 = z0) (h2 : x0 * y2 = z2)
    (h3 : x2 * y0 = z2) (h4 : x2 * y2 = z1) (h5 : x0 * y1 = z1) (h6 : x1 * y0 = z1)
    (h7 : x1 * y1 = z0) : x1 * y0 = z0 := by
  rw [h6]
  have a : z1 * z1 = z0 * z0 := by
    calc z1 * z1 = (x0 * y1) * (x1 * y0) := by rw [h5, h6]
      _ = (x0 * y0) * (x1 * y1) := by ring
      _ = z0 * z0 := by rw [h1, h7]
  have b : z2 * z2 = z0 * z1 := by
    calc z2 * z2 = (x0 * y2) * (x2 * y0) := by rw [h2, h3]
      _ = (x0 * y0) * (x2 * y2) := by ring
      _ = z0 * z1 := by rw [h1, h4]
  have c : (z1 - z0) * (z1 + z0) = 0 := by linarith
  rcases mul_eq_zero.mp c with c | c
  · linarith
  · have e : z1 = -z0 := by linarith
    rw [e] at b
    have z0z : z0 = 0 := by nlinarith [sq_nonneg z2, sq_nonneg z0]
    rw [e, z0z]
    simp

lemma L0 : Lc 0 = ![1, 0, 0] := by simp [Lc]
lemma L1 : Lc 1 = ![0, 1, 0] := by simp [Lc]
lemma L2 : Lc 2 = ![0, 0, 1] := by simp [Lc]
lemma L3 : Lc 3 = ![-1, 1, 0] := by simp [Lc, uu]
lemma L4 : Lc 4 = ![1, 1, 0] := by simp [Lc, uu]
lemma L5 : Lc 5 = ![-Complex.I, 1, 0] := by simp [Lc, uu]
lemma L7 : Lc 7 = ![0, -1, 1] := by simp [Lc, uu]
lemma L8 : Lc 8 = ![0, 1, 1] := by simp [Lc, uu]
lemma L9 : Lc 9 = ![0, -Complex.I, 1] := by simp [Lc, uu]
lemma L11 : Lc 11 = ![-1, 0, 1] := by simp [Lc, uu]
lemma L12 : Lc 12 = ![1, 0, 1] := by simp [Lc, uu]
lemma L13 : Lc 13 = ![-Complex.I, 0, 1] := by simp [Lc, uu]

end OMA.P_mo_449544

open OMA.S_mo_449544 OMA.P_mo_449544 in
theorem OMA.solution : type_of% @OMA.S_mo_449544.main := by
  rintro ⟨l, -, h⟩
  simp only [det_eq] at h
  -- zero facts
  have z3 : d3 (l 0) (l 1) (l 3) = 0 := (h 0 1 3).mpr (by simp [L0, L1, L3, Matrix.det_fin_three])
  have z4 : d3 (l 0) (l 1) (l 4) = 0 := (h 0 1 4).mpr (by simp [L0, L1, L4, Matrix.det_fin_three])
  have z5 : d3 (l 0) (l 1) (l 5) = 0 := (h 0 1 5).mpr (by simp [L0, L1, L5, Matrix.det_fin_three])
  have z7 : d3 (l 7) (l 1) (l 2) = 0 := (h 7 1 2).mpr (by simp [L7, L1, L2, Matrix.det_fin_three])
  have z8 : d3 (l 8) (l 1) (l 2) = 0 := (h 8 1 2).mpr (by simp [L8, L1, L2, Matrix.det_fin_three])
  have z9 : d3 (l 9) (l 1) (l 2) = 0 := (h 9 1 2).mpr (by simp [L9, L1, L2, Matrix.det_fin_three])
  have z11 : d3 (l 0) (l 11) (l 2) = 0 :=
    (h 0 11 2).mpr (by simp [L0, L11, L2, Matrix.det_fin_three])
  have z12 : d3 (l 0) (l 12) (l 2) = 0 :=
    (h 0 12 2).mpr (by simp [L0, L12, L2, Matrix.det_fin_three])
  have z13 : d3 (l 0) (l 13) (l 2) = 0 :=
    (h 0 13 2).mpr (by simp [L0, L13, L2, Matrix.det_fin_three])
  -- nonzero facts
  have hD : d3 (l 0) (l 1) (l 2) ≠ 0 :=
    fun e => absurd ((h 0 1 2).mp e) (by simp [L0, L1, L2, Matrix.det_fin_three])
  have q3 : d3 (l 0) (l 3) (l 2) ≠ 0 :=
    fun e => absurd ((h 0 3 2).mp e) (by simp [L0, L3, L2, Matrix.det_fin_three])
  have q4 : d3 (l 0) (l 4) (l 2) ≠ 0 :=
    fun e => absurd ((h 0 4 2).mp e) (by simp [L0, L4, L2, Matrix.det_fin_three])
  have q5 : d3 (l 0) (l 5) (l 2) ≠ 0 :=
    fun e => absurd ((h 0 5 2).mp e) (by simp [L0, L5, L2, Matrix.det_fin_three])
  have s7 : d3 (l 0) (l 1) (l 7) ≠ 0 :=
    fun e => absurd ((h 0 1 7).mp e) (by simp [L0, L1, L7, Matrix.det_fin_three])
  have s8 : d3 (l 0) (l 1) (l 8) ≠ 0 :=
    fun e => absurd ((h 0 1 8).mp e) (by simp [L0, L1, L8, Matrix.det_fin_three])
  have s9 : d3 (l 0) (l 1) (l 9) ≠ 0 :=
    fun e => absurd ((h 0 1 9).mp e) (by simp [L0, L1, L9, Matrix.det_fin_three])
  have n11 : d3 (l 0) (l 1) (l 11) ≠ 0 :=
    fun e => absurd ((h 0 1 11).mp e) (by simp [L0, L1, L11, Matrix.det_fin_three])
  have n12 : d3 (l 0) (l 1) (l 12) ≠ 0 :=
    fun e => absurd ((h 0 1 12).mp e) (by simp [L0, L1, L12, Matrix.det_fin_three])
  have n13 : d3 (l 0) (l 1) (l 13) ≠ 0 :=
    fun e => absurd ((h 0 1 13).mp e) (by simp [L0, L1, L13, Matrix.det_fin_three])
  -- triples
  have t1 : d3 (l 3) (l 7) (l 11) = 0 :=
    (h 3 7 11).mpr (by simp [L3, L7, L11, Matrix.det_fin_three])
  have t2 : d3 (l 3) (l 9) (l 13) = 0 :=
    (h 3 9 13).mpr (by simp [L3, L9, L13, Matrix.det_fin_three])
  have t3 : d3 (l 5) (l 7) (l 13) = 0 :=
    (h 5 7 13).mpr (by simp [L5, L7, L13, Matrix.det_fin_three])
  have t4 : d3 (l 5) (l 9) (l 12) = 0 :=
    (h 5 9 12).mpr (by simp [L5, L9, L12, Matrix.det_fin_three])
  have t5 : d3 (l 3) (l 8) (l 12) = 0 :=
    (h 3 8 12).mpr (by simp [L3, L8, L12, Matrix.det_fin_three])
  have t6 : d3 (l 4) (l 7) (l 12) = 0 :=
    (h 4 7 12).mpr (by simp [L4, L7, L12, Matrix.det_fin_three])
  have t7 : d3 (l 4) (l 8) (l 11) = 0 :=
    (h 4 8 11).mpr (by simp [L4, L8, L11, Matrix.det_fin_three])
  have t8 : d3 (l 4) (l 7) (l 11) ≠ 0 :=
    fun e => absurd ((h 4 7 11).mp e) (by simp [L4, L7, L11, Matrix.det_fin_three])
  have k1 := key (l 0) (l 1) (l 2) (l 3) (l 7) (l 11) z3 z7 z11
  have k2 := key (l 0) (l 1) (l 2) (l 3) (l 9) (l 13) z3 z9 z13
  have k3 := key (l 0) (l 1) (l 2) (l 5) (l 7) (l 13) z5 z7 z13
  have k4 := key (l 0) (l 1) (l 2) (l 5) (l 9) (l 12) z5 z9 z12
  have k5 := key (l 0) (l 1) (l 2) (l 3) (l 8) (l 12) z3 z8 z12
  have k6 := key (l 0) (l 1) (l 2) (l 4) (l 7) (l 12) z4 z7 z12
  have k7 := key (l 0) (l 1) (l 2) (l 4) (l 8) (l 11) z4 z8 z11
  have k8 := key (l 0) (l 1) (l 2) (l 4) (l 7) (l 11) z4 z7 z11
  rw [t1, mul_zero] at k1
  rw [t2, mul_zero] at k2
  rw [t3, mul_zero] at k3
  rw [t4, mul_zero] at k4
  rw [t5, mul_zero] at k5
  rw [t6, mul_zero] at k6
  rw [t7, mul_zero] at k7
  have r1 := (ratio _ _ _ _ _ _ q3 s7 n11).mp k1.symm
  have r2 := (ratio _ _ _ _ _ _ q3 s9 n13).mp k2.symm
  have r3 := (ratio _ _ _ _ _ _ q5 s7 n13).mp k3.symm
  have r4 := (ratio _ _ _ _ _ _ q5 s9 n12).mp k4.symm
  have r5 := (ratio _ _ _ _ _ _ q3 s8 n12).mp k5.symm
  have r6 := (ratio _ _ _ _ _ _ q4 s7 n12).mp k6.symm
  have r7 := (ratio _ _ _ _ _ _ q4 s8 n11).mp k7.symm
  have r8 := fin _ _ _ _ _ _ _ _ _ r1 r2 r3 r4 r5 r6 r7
  have k9 := (ratio _ _ _ _ _ _ q4 s7 n11).mpr r8
  rw [k9] at k8
  exact t8 ((mul_eq_zero.mp k8).resolve_left (pow_ne_zero 2 hD))
