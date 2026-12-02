import OMAStatements.S_mo_449544
import Mathlib

-- In the coordinates of the frame l0, l1, l2 (Cramer), the concurrences of the lines y = u x,
-- z = v y, z = w x become r_a s_b = T_c; the group table of {1, -1, i, -i} then forces
-- T_2^2 = -T_0^2 with T_0 nonzero, impossible over the reals.

namespace OMA.P_mo_449544

open OMA.S_mo_449544

def rdet (x y z : Fin 3 → ℝ) : ℝ := (Matrix.of ![x, y, z]).det

theorem rdet_eq (x y z : Fin 3 → ℝ) : rdet x y z =
    x 0 * (y 1 * z 2 - y 2 * z 1) - x 1 * (y 0 * z 2 - y 2 * z 0)
      + x 2 * (y 0 * z 1 - y 1 * z 0) := by
  simp [rdet, Matrix.det_fin_three]
  ring

theorem ident (p q r v w z : Fin 3 → ℝ) (h1 : rdet p q v = 0) (h2 : rdet w q r = 0)
    (h3 : rdet p z r = 0) :
    rdet p q r ^ 2 * rdet v w z =
      rdet v q r * rdet p w r * rdet p q z + rdet p v r * rdet p q w * rdet z q r := by
  have G : rdet p q r ^ 2 * rdet v w z =
      rdet v q r * (rdet p w r * rdet p q z - rdet p q w * rdet p z r)
      - rdet p v r * (rdet w q r * rdet p q z - rdet p q w * rdet z q r)
      + rdet p q v * (rdet w q r * rdet p z r - rdet p w r * rdet z q r) := by
    simp only [rdet_eq]
    ring
  rw [G, h1, h2, h3]; ring

theorem alg (r0 r1 r2 s0 s1 s2 T0 T1 T2 : ℝ) (h000 : r0 * s0 = T0) (h101 : r1 * s0 = T1)
    (h011 : r0 * s1 = T1) (h110 : r1 * s1 = T0) (h202 : r2 * s0 = T2) (h022 : r0 * s2 = T2)
    (h221 : r2 * s2 = T1) (hne : r1 * s0 ≠ T0) (hT0 : T0 ≠ 0) : False := by
  have e1 : (T1 - T0) * (T1 + T0) = 0 := by
    have : T1 * T1 = T0 * T0 := by
      linear_combination (-(r0 * s1)) * h101 - T1 * h011 + (r0 * s0) * h110 + T0 * h000
    linear_combination this
  have hT1 : T1 + T0 = 0 := by
    rcases mul_eq_zero.mp e1 with h | h
    · exact absurd (by rw [h101]; linarith) hne
    · exact h
  have e2 : T2 * T2 = T1 * T0 := by
    linear_combination (-(r0 * s2)) * h202 - T2 * h022 + (r0 * s0) * h221 + T1 * h000
  have : T2 * T2 + T0 * T0 = 0 := by linear_combination e2 + T0 * hT1
  have : 0 < T0 * T0 := mul_self_pos.mpr hT0
  nlinarith [mul_self_nonneg T2]

theorem conv (A0 A1 B1 B2 C0 C2 : ℝ) (hA : A0 ≠ 0) (hB : B1 ≠ 0) (hC : C0 ≠ 0) :
    A0 * B1 * C2 + A1 * B2 * C0 = 0 ↔ A1 / A0 * (B2 / B1) = -C2 / C0 := by
  rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero hA hB) hC]
  constructor <;> intro h <;> linear_combination h

theorem cdet_eq (x y z : Fin 3 → ℂ) : (Matrix.of ![x, y, z]).det =
    x 0 * (y 1 * z 2 - y 2 * z 1) - x 1 * (y 0 * z 2 - y 2 * z 0)
      + x 2 * (y 0 * z 1 - y 1 * z 0) := by
  simp [Matrix.det_fin_three]
  ring
theorem L0 : Lc 0 = ![1, 0, 0] := rfl
theorem L1 : Lc 1 = ![0, 1, 0] := rfl
theorem L2 : Lc 2 = ![0, 0, 1] := rfl
theorem L3 : Lc 3 = ![-1, 1, 0] := rfl
theorem L4 : Lc 4 = ![-(-1), 1, 0] := rfl
theorem L5 : Lc 5 = ![-Complex.I, 1, 0] := rfl
theorem L7 : Lc 7 = ![0, -1, 1] := rfl
theorem L8 : Lc 8 = ![0, -(-1), 1] := rfl
theorem L9 : Lc 9 = ![0, -Complex.I, 1] := rfl
theorem L11 : Lc 11 = ![-1, 0, 1] := rfl
theorem L12 : Lc 12 = ![-(-1), 0, 1] := rfl
theorem L13 : Lc 13 = ![-Complex.I, 0, 1] := rfl

theorem main_proof : ¬ ∃ l : Fin 15 → Fin 3 → ℝ,
      (∀ i j : Fin 15, i ≠ j → LinearIndependent ℝ ![l i, l j]) ∧
      (∀ i j k : Fin 15,
        (Matrix.of ![l i, l j, l k]).det = 0 ↔ (Matrix.of ![Lc i, Lc j, Lc k]).det = 0) := by
  rintro ⟨l, -, h⟩
  have Z : ∀ i j k : Fin 15, (Matrix.of ![Lc i, Lc j, Lc k]).det = 0 →
      rdet (l i) (l j) (l k) = 0 := fun i j k hc => (h i j k).mpr hc
  have N : ∀ i j k : Fin 15, (Matrix.of ![Lc i, Lc j, Lc k]).det ≠ 0 →
      rdet (l i) (l j) (l k) ≠ 0 := fun i j k hc e => hc ((h i j k).mp e)
  have hD : rdet (l 0) (l 1) (l 2) ≠ 0 := (N 0 1 2 (by simp only [cdet_eq, L0, L1, L2, L3, L4, L5, L7, L8, L9, L11, L12, L13]; norm_num [Complex.ext_iff, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]))
  have tri : ∀ i j k : Fin 15, rdet (l 0) (l 1) (l i) = 0 → rdet (l j) (l 1) (l 2) = 0 →
      rdet (l 0) (l k) (l 2) = 0 → rdet (l i) (l 1) (l 2) ≠ 0 → rdet (l 0) (l j) (l 2) ≠ 0 →
      rdet (l k) (l 1) (l 2) ≠ 0 →
      (rdet (l i) (l j) (l k) = 0 ↔
        rdet (l 0) (l i) (l 2) / rdet (l i) (l 1) (l 2) *
          (rdet (l 0) (l 1) (l j) / rdet (l 0) (l j) (l 2)) =
        -rdet (l 0) (l 1) (l k) / rdet (l k) (l 1) (l 2)) := by
    intro i j k h1 h2 h3 hA hB hC
    refine Iff.trans ?_ (conv _ _ _ _ _ _ hA hB hC)
    rw [← ident (l 0) (l 1) (l 2) _ _ _ h1 h2 h3]
    constructor
    · intro e; rw [e, mul_zero]
    · intro e; exact (mul_eq_zero.mp e).resolve_left (pow_ne_zero 2 hD)
  refine alg _ _ _ _ _ _ _ _ _ ((tri 3 7 11 (Z 0 1 3 (by simp only [cdet_eq, L0, L1, L2, L3, L4, L5, L7, L8, L9, L11, L12, L13]; norm_num [Complex.ext_iff, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail])) (Z 7 1 2 (by simp only [cdet_eq, L0, L1, L2, L3, L4, L5, L7, L8, L9, L11, L12, L13]; norm_num [Complex.ext_iff, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail])) (Z 0 11 2 (by simp only [cdet_eq, L0, L1, L2, L3, L4, L5, L7, L8, L9, L11, L12, L13]; norm_num [Complex.ext_iff, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail])) (N 3 1 2 (by simp only [cdet_eq, L0, L1, L2, L3, L4, L5, L7, L8, L9, L11, L12, L13]; norm_num [Complex.ext_iff, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail])) (N 0 7 2 (by simp only [cdet_eq, L0, L1, L2, L3, L4, L5, L7, L8, L9, L11, L12, L13]; norm_num [Complex.ext_iff, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail])) (N 11 1 2 (by simp only [cdet_eq, L0, L1, L2, L3, L4, L5, L7, L8, L9, L11, L12, L13]; norm_num [Complex.ext_iff, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]))).mp (Z 3 7 11 (by simp only [cdet_eq, L0, L1, L2, L3, L4, L5, L7, L8, L9, L11, L12, L13]; norm_num [Complex.ext_iff, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail])))
    ((tri 4 7 12 (Z 0 1 4 (by simp only [cdet_eq, L0, L1, L2, L3, L4, L5, L7, L8, L9, L11, L12, L13]; norm_num [Complex.ext_iff, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail])) (Z 7 1 2 (by simp only [cdet_eq, L0, L1, L2, L3, L4, L5, L7, L8, L9, L11, L12, L13]; norm_num [Complex.ext_iff, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail])) (Z 0 12 2 (by simp only [cdet_eq, L0, L1, L2, L3, L4, L5, L7, L8, L9, L11, L12, L13]; norm_num [Complex.ext_iff, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail])) (N 4 1 2 (by simp only [cdet_eq, L0, L1, L2, L3, L4, L5, L7, L8, L9, L11, L12, L13]; norm_num [Complex.ext_iff, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail])) (N 0 7 2 (by simp only [cdet_eq, L0, L1, L2, L3, L4, L5, L7, L8, L9, L11, L12, L13]; norm_num [Complex.ext_iff, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail])) (N 12 1 2 (by simp only [cdet_eq, L0, L1, L2, L3, L4, L5, L7, L8, L9, L11, L12, L13]; norm_num [Complex.ext_iff, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]))).mp (Z 4 7 12 (by simp only [cdet_eq, L0, L1, L2, L3, L4, L5, L7, L8, L9, L11, L12, L13]; norm_num [Complex.ext_iff, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail])))
    ((tri 3 8 12 (Z 0 1 3 (by simp only [cdet_eq, L0, L1, L2, L3, L4, L5, L7, L8, L9, L11, L12, L13]; norm_num [Complex.ext_iff, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail])) (Z 8 1 2 (by simp only [cdet_eq, L0, L1, L2, L3, L4, L5, L7, L8, L9, L11, L12, L13]; norm_num [Complex.ext_iff, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail])) (Z 0 12 2 (by simp only [cdet_eq, L0, L1, L2, L3, L4, L5, L7, L8, L9, L11, L12, L13]; norm_num [Complex.ext_iff, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail])) (N 3 1 2 (by simp only [cdet_eq, L0, L1, L2, L3, L4, L5, L7, L8, L9, L11, L12, L13]; norm_num [Complex.ext_iff, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail])) (N 0 8 2 (by simp only [cdet_eq, L0, L1, L2, L3, L4, L5, L7, L8, L9, L11, L12, L13]; norm_num [Complex.ext_iff, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail])) (N 12 1 2 (by simp only [cdet_eq, L0, L1, L2, L3, L4, L5, L7, L8, L9, L11, L12, L13]; norm_num [Complex.ext_iff, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]))).mp (Z 3 8 12 (by simp only [cdet_eq, L0, L1, L2, L3, L4, L5, L7, L8, L9, L11, L12, L13]; norm_num [Complex.ext_iff, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail])))
    ((tri 4 8 11 (Z 0 1 4 (by simp only [cdet_eq, L0, L1, L2, L3, L4, L5, L7, L8, L9, L11, L12, L13]; norm_num [Complex.ext_iff, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail])) (Z 8 1 2 (by simp only [cdet_eq, L0, L1, L2, L3, L4, L5, L7, L8, L9, L11, L12, L13]; norm_num [Complex.ext_iff, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail])) (Z 0 11 2 (by simp only [cdet_eq, L0, L1, L2, L3, L4, L5, L7, L8, L9, L11, L12, L13]; norm_num [Complex.ext_iff, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail])) (N 4 1 2 (by simp only [cdet_eq, L0, L1, L2, L3, L4, L5, L7, L8, L9, L11, L12, L13]; norm_num [Complex.ext_iff, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail])) (N 0 8 2 (by simp only [cdet_eq, L0, L1, L2, L3, L4, L5, L7, L8, L9, L11, L12, L13]; norm_num [Complex.ext_iff, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail])) (N 11 1 2 (by simp only [cdet_eq, L0, L1, L2, L3, L4, L5, L7, L8, L9, L11, L12, L13]; norm_num [Complex.ext_iff, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]))).mp (Z 4 8 11 (by simp only [cdet_eq, L0, L1, L2, L3, L4, L5, L7, L8, L9, L11, L12, L13]; norm_num [Complex.ext_iff, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail])))
    ((tri 5 7 13 (Z 0 1 5 (by simp only [cdet_eq, L0, L1, L2, L3, L4, L5, L7, L8, L9, L11, L12, L13]; norm_num [Complex.ext_iff, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail])) (Z 7 1 2 (by simp only [cdet_eq, L0, L1, L2, L3, L4, L5, L7, L8, L9, L11, L12, L13]; norm_num [Complex.ext_iff, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail])) (Z 0 13 2 (by simp only [cdet_eq, L0, L1, L2, L3, L4, L5, L7, L8, L9, L11, L12, L13]; norm_num [Complex.ext_iff, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail])) (N 5 1 2 (by simp only [cdet_eq, L0, L1, L2, L3, L4, L5, L7, L8, L9, L11, L12, L13]; norm_num [Complex.ext_iff, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail])) (N 0 7 2 (by simp only [cdet_eq, L0, L1, L2, L3, L4, L5, L7, L8, L9, L11, L12, L13]; norm_num [Complex.ext_iff, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail])) (N 13 1 2 (by simp only [cdet_eq, L0, L1, L2, L3, L4, L5, L7, L8, L9, L11, L12, L13]; norm_num [Complex.ext_iff, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]))).mp (Z 5 7 13 (by simp only [cdet_eq, L0, L1, L2, L3, L4, L5, L7, L8, L9, L11, L12, L13]; norm_num [Complex.ext_iff, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail])))
    ((tri 3 9 13 (Z 0 1 3 (by simp only [cdet_eq, L0, L1, L2, L3, L4, L5, L7, L8, L9, L11, L12, L13]; norm_num [Complex.ext_iff, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail])) (Z 9 1 2 (by simp only [cdet_eq, L0, L1, L2, L3, L4, L5, L7, L8, L9, L11, L12, L13]; norm_num [Complex.ext_iff, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail])) (Z 0 13 2 (by simp only [cdet_eq, L0, L1, L2, L3, L4, L5, L7, L8, L9, L11, L12, L13]; norm_num [Complex.ext_iff, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail])) (N 3 1 2 (by simp only [cdet_eq, L0, L1, L2, L3, L4, L5, L7, L8, L9, L11, L12, L13]; norm_num [Complex.ext_iff, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail])) (N 0 9 2 (by simp only [cdet_eq, L0, L1, L2, L3, L4, L5, L7, L8, L9, L11, L12, L13]; norm_num [Complex.ext_iff, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail])) (N 13 1 2 (by simp only [cdet_eq, L0, L1, L2, L3, L4, L5, L7, L8, L9, L11, L12, L13]; norm_num [Complex.ext_iff, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]))).mp (Z 3 9 13 (by simp only [cdet_eq, L0, L1, L2, L3, L4, L5, L7, L8, L9, L11, L12, L13]; norm_num [Complex.ext_iff, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail])))
    ((tri 5 9 12 (Z 0 1 5 (by simp only [cdet_eq, L0, L1, L2, L3, L4, L5, L7, L8, L9, L11, L12, L13]; norm_num [Complex.ext_iff, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail])) (Z 9 1 2 (by simp only [cdet_eq, L0, L1, L2, L3, L4, L5, L7, L8, L9, L11, L12, L13]; norm_num [Complex.ext_iff, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail])) (Z 0 12 2 (by simp only [cdet_eq, L0, L1, L2, L3, L4, L5, L7, L8, L9, L11, L12, L13]; norm_num [Complex.ext_iff, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail])) (N 5 1 2 (by simp only [cdet_eq, L0, L1, L2, L3, L4, L5, L7, L8, L9, L11, L12, L13]; norm_num [Complex.ext_iff, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail])) (N 0 9 2 (by simp only [cdet_eq, L0, L1, L2, L3, L4, L5, L7, L8, L9, L11, L12, L13]; norm_num [Complex.ext_iff, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail])) (N 12 1 2 (by simp only [cdet_eq, L0, L1, L2, L3, L4, L5, L7, L8, L9, L11, L12, L13]; norm_num [Complex.ext_iff, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]))).mp (Z 5 9 12 (by simp only [cdet_eq, L0, L1, L2, L3, L4, L5, L7, L8, L9, L11, L12, L13]; norm_num [Complex.ext_iff, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail])))
    (fun e => (N 4 7 11 (by simp only [cdet_eq, L0, L1, L2, L3, L4, L5, L7, L8, L9, L11, L12, L13]; norm_num [Complex.ext_iff, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail])) ((tri 4 7 11 (Z 0 1 4 (by simp only [cdet_eq, L0, L1, L2, L3, L4, L5, L7, L8, L9, L11, L12, L13]; norm_num [Complex.ext_iff, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail])) (Z 7 1 2 (by simp only [cdet_eq, L0, L1, L2, L3, L4, L5, L7, L8, L9, L11, L12, L13]; norm_num [Complex.ext_iff, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail])) (Z 0 11 2 (by simp only [cdet_eq, L0, L1, L2, L3, L4, L5, L7, L8, L9, L11, L12, L13]; norm_num [Complex.ext_iff, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail])) (N 4 1 2 (by simp only [cdet_eq, L0, L1, L2, L3, L4, L5, L7, L8, L9, L11, L12, L13]; norm_num [Complex.ext_iff, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail])) (N 0 7 2 (by simp only [cdet_eq, L0, L1, L2, L3, L4, L5, L7, L8, L9, L11, L12, L13]; norm_num [Complex.ext_iff, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail])) (N 11 1 2 (by simp only [cdet_eq, L0, L1, L2, L3, L4, L5, L7, L8, L9, L11, L12, L13]; norm_num [Complex.ext_iff, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]))).mpr e))
    (div_ne_zero (neg_ne_zero.mpr (N 0 1 11 (by simp only [cdet_eq, L0, L1, L2, L3, L4, L5, L7, L8, L9, L11, L12, L13]; norm_num [Complex.ext_iff, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]))) (N 11 1 2 (by simp only [cdet_eq, L0, L1, L2, L3, L4, L5, L7, L8, L9, L11, L12, L13]; norm_num [Complex.ext_iff, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail])))

end OMA.P_mo_449544

theorem OMA.solution : type_of% @OMA.S_mo_449544.main :=
  OMA.P_mo_449544.main_proof
