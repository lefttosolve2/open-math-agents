import OMAStatements.S_mo_456324
import Mathlib

namespace OMA_mo_456324_Proof

noncomputable section

open OMA.S_mo_456324

private def v0 : Fin 3 → P := ![((0 : ℝ), (450 : ℝ) / 161), ((15 : ℝ) / 8, 0), (-(15 : ℝ) / 8, 0)]

private def N0 : Fin 3 → P :=
  ![((0 : ℝ), 1), ((240 : ℝ) / 289, -(161 : ℝ) / 289), (-(240 : ℝ) / 289, -(161 : ℝ) / 289)]

private def h0 : Fin 3 → ℝ := ![0, (450 : ℝ) / 289, (450 : ℝ) / 289]

private def p0 : Fin 3 → P := ![((0 : ℝ), 1), ((6 : ℝ) / 5, (9 : ℝ) / 25), (-(6 : ℝ) / 5, (9 : ℝ) / 25)]

private def r0 : Fin 3 → ℝ := ![1, (9 : ℝ) / 25, (9 : ℝ) / 25]

private def q0 : Fin 3 → P := ![(-(3 : ℝ) / 5, (3 : ℝ) / 5), ((3 : ℝ) / 5, (3 : ℝ) / 5), (0, (33 : ℝ) / 20)]

private def t0 : Fin 3 → ℝ := ![(3 : ℝ) / 5, (3 : ℝ) / 5, (3 : ℝ) / 5]

private lemma htri : triangle v0 N0 h0 := by
  intro i
  fin_cases i <;> refine ⟨?_, ?_, ?_⟩
  · norm_num [N0, dot]
  · norm_num [N0, v0, h0, dot]
  · intro j hj; fin_cases j <;> simp_all [N0, v0, h0, dot] <;> norm_num
  · norm_num [N0, dot]
  · norm_num [N0, v0, h0, dot]
  · intro j hj; fin_cases j <;> simp_all [N0, v0, h0, dot] <;> norm_num
  · norm_num [N0, dot]
  · norm_num [N0, v0, h0, dot]
  · intro j hj; fin_cases j <;> simp_all [N0, v0, h0, dot] <;> norm_num

private lemma hp_pack : packing N0 h0 p0 r0 := by
  intro i
  fin_cases i <;> refine ⟨?_, ?_, ?_⟩
  · norm_num [r0]
  · intro j; fin_cases j <;> norm_num [N0, h0, p0, r0, dot]
  · intro j hj; exact absurd hj (Fin.not_lt_zero j)
  · norm_num [r0]
  · intro j; fin_cases j <;> norm_num [N0, h0, p0, r0, dot]
  · intro j hj; fin_cases j <;> simp_all [p0, r0, dsq] <;> norm_num
  · norm_num [r0]
  · intro j; fin_cases j <;> norm_num [N0, h0, p0, r0, dot]
  · intro j hj; fin_cases j <;> simp_all [p0, r0, dsq] <;> norm_num

private lemma hq_pack : packing N0 h0 q0 t0 := by
  intro i
  fin_cases i <;> refine ⟨?_, ?_, ?_⟩
  · norm_num [t0]
  · intro j; fin_cases j <;> norm_num [N0, h0, q0, t0, dot]
  · intro j hj; exact absurd hj (Fin.not_lt_zero j)
  · norm_num [t0]
  · intro j; fin_cases j <;> norm_num [N0, h0, q0, t0, dot]
  · intro j hj; fin_cases j <;> simp_all [q0, t0, dsq] <;> norm_num
  · norm_num [t0]
  · intro j; fin_cases j <;> norm_num [N0, h0, q0, t0, dot]
  · intro j hj; fin_cases j <;> simp_all [q0, t0, dsq] <;> norm_num

private lemma radius_le_one {z : P} {s : ℝ} (hd : ∀ j, s ≤ dot (N0 j) z + h0 j) : s ≤ 1 := by
  have h0' := hd 0
  have h1' := hd 1
  have h2' := hd 2
  simp only [N0, h0, dot, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at h0' h1' h2'
  linarith

private lemma radius_le_nine_div_25 {z : P} {s : ℝ}
    (hs : 0 < s) (hd : ∀ j, s ≤ dot (N0 j) z + h0 j)
    (hdisj : (1 + s) ^ 2 ≤ dsq (0, 1) z) : s ≤ (9 : ℝ) / 25 := by
  have h0' := hd 0
  have h1' := hd 1
  have h2' := hd 2
  simp only [N0, h0, dot, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at h0' h1' h2'
  simp only [dsq] at hdisj
  set l0 : ℝ := (161 : ℝ) / 450 * (z.2 - s)
  set l1 : ℝ := (289 : ℝ) / 900 * ((240 : ℝ) / 289 * z.1 - (161 : ℝ) / 289 * z.2 + (450 : ℝ) / 289 - s)
  set l2 : ℝ := (289 : ℝ) / 900 * (-(240 : ℝ) / 289 * z.1 - (161 : ℝ) / 289 * z.2 + (450 : ℝ) / 289 - s)
  have hl0 : 0 ≤ l0 := by dsimp [l0]; linarith
  have hl1 : 0 ≤ l1 := by dsimp [l1]; linarith
  have hl2 : 0 ≤ l2 := by dsimp [l2]; linarith
  have hsum : l0 + l1 + l2 = 1 - s := by dsimp [l0, l1, l2]; ring
  have hx : z.1 = (15 : ℝ) / 8 * (l1 - l2) := by dsimp [l0, l1, l2]; ring
  have hy : z.2 - 1 = (289 : ℝ) / 161 * l0 - l1 - l2 := by dsimp [l0, l1, l2]; ring
  have hbound : z.1 ^ 2 + (z.2 - 1) ^ 2 ≤ ((17 : ℝ) / 8 * (1 - s)) ^ 2 := by
    have hdiff : ((17 : ℝ) / 8 * (1 - s)) ^ 2 - (z.1 ^ 2 + (z.2 - 1) ^ 2) =
        ((17 : ℝ) / 8) ^ 2 * (l0 + l1 + l2) ^ 2 -
          (((15 : ℝ) / 8 * (l1 - l2)) ^ 2 + ((289 : ℝ) / 161 * l0 - l1 - l2) ^ 2) := by
      rw [hsum, hx, hy]; ring
    have hpos : 0 ≤ ((17 : ℝ) / 8) ^ 2 * (l0 + l1 + l2) ^ 2 -
          (((15 : ℝ) / 8 * (l1 - l2)) ^ 2 + ((289 : ℝ) / 161 * l0 - l1 - l2) ^ 2) := by
      have h00 : 0 ≤ l0 * l0 := mul_nonneg hl0 hl0
      have h01 : 0 ≤ l0 * l1 := mul_nonneg hl0 hl1
      have h02 : 0 ≤ l0 * l2 := mul_nonneg hl0 hl2
      have h12 : 0 ≤ l1 * l2 := mul_nonneg hl1 hl2
      nlinarith
    linarith
  have hle1 : s ≤ 1 := radius_le_one hd
  have hsq : (1 + s) ^ 2 ≤ ((17 : ℝ) / 8 * (1 - s)) ^ 2 := by linarith
  nlinarith

private lemma hp_greedy : ∀ i z s, fits N0 h0 p0 r0 i z s → s ≤ r0 i := by
  intro i z s hfit
  rcases hfit with ⟨hs, hd, hdisj⟩
  fin_cases i
  · simpa [r0] using radius_le_one hd
  · have h0d := hdisj 0 (by decide)
    simp only [p0, r0, Matrix.cons_val_zero] at h0d
    simpa [r0] using radius_le_nine_div_25 hs hd h0d
  · have h0d := hdisj 0 (by decide)
    simp only [p0, r0, Matrix.cons_val_zero] at h0d
    simpa [r0] using radius_le_nine_div_25 hs hd h0d

end

end OMA_mo_456324_Proof

open OMA_mo_456324_Proof in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_456324.main) := by
  intro hmain
  have hle := hmain v0 N0 h0 htri 3 p0 r0 hp_pack hp_greedy q0 t0 hq_pack
  simp only [Fin.sum_univ_three, r0, t0, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hle
  have hpi : 0 < Real.pi := Real.pi_pos
  nlinarith
