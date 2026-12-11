import Three

open Set AffineMap OMA.S_oeis_a290653
open scoped RealInnerProductSpace
namespace TriLower

/-- In an equilateral affine basis the Euclidean squared norm is symmetric in its three coordinates. -/
theorem equilateral_dist_sq (b : AffineBasis (Fin 3) ℝ Plane) (L : ℝ)
    (sides : ∀ i j, i ≠ j → dist (b i) (b j) = L) (p q : Plane) :
    2 * dist p q ^ 2 = L^2 * ∑ i, (b.coord i p - b.coord i q)^2 := by
  let c (i : Fin 3) := b.coord i p - b.coord i q
  have sc : c 0 + c 1 + c 2 = 0 := by
    have a := b.sum_coord_apply_eq_one p
    have d := b.sum_coord_apply_eq_one q
    simp only [Fin.sum_univ_three] at a d
    dsimp [c]
    linarith
  have pe := b.linear_combination_coord_eq_self p
  have qe := b.linear_combination_coord_eq_self q
  simp only [Fin.sum_univ_three] at pe qe
  have e : p-q = c 1 • (b 1 - b 0) + c 2 • (b 2 - b 0) := by
    have h : c 0 = -(c 1 + c 2) := by linarith only [sc]
    calc
      p-q = c 0 • b 0 + c 1 • b 1 + c 2 • b 2 := by
        conv_lhs => rw [←pe,←qe]
        dsimp [c]
        module
      _ = _ := by rw [h]; module
  have b1 : inner ℝ (b 1-b 0) (b 1-b 0) = L^2 := by
    rw [real_inner_self_eq_norm_sq, ← dist_eq_norm, sides 1 0 (by decide)]
  have b2 : inner ℝ (b 2-b 0) (b 2-b 0) = L^2 := by
    rw [real_inner_self_eq_norm_sq, ← dist_eq_norm, sides 2 0 (by decide)]
  have b12 : inner ℝ ((b 1-b 0)-(b 2-b 0)) ((b 1-b 0)-(b 2-b 0)) = L^2 := by
    rw [show (b 1-b 0)-(b 2-b 0) = b 1 - b 2 by abel, real_inner_self_eq_norm_sq,
      ← dist_eq_norm,sides 1 2 (by decide)]
  have rev : inner ℝ (b 2-b 0) (b 1-b 0) = inner ℝ (b 1-b 0) (b 2-b 0) := real_inner_comm _ _
  simp only [inner_sub_left, inner_sub_right] at b12
  have cross : inner ℝ (b 1-b 0) (b 2-b 0) = L^2 / 2 := by
    simp only [inner_sub_left, inner_sub_right] at b1 b2 rev ⊢
    linarith only [b1,b2,b12,rev]
  have rev' := rev.trans cross
  change 2 * dist p q ^ 2 = L^2 * ∑ i, (c i)^2
  rw [Fin.sum_univ_three, dist_eq_norm, ←real_inner_self_eq_norm_sq, e]
  generalize b 1 - b 0 = U at b1 cross rev' ⊢
  generalize b 2 - b 0 = V at b2 cross rev' ⊢
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    b1,b2,cross,rev']
  rw [show c 0 = - (c 1 + c 2) by linarith only [sc]]
  ring

private theorem sum_fin_three (F : Fin 3 → ℝ) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∑ n, F n = F i + F j + F k := by
  have h : (Finset.univ : Finset (Fin 3)) = {i,j,k} := by
    ext n
    simp only [Finset.mem_univ,Finset.mem_insert,Finset.mem_singleton,true_iff]
    omega
  rw [h]
  simp [hij,hik,hjk]
  ring

/-- The apex of an equilateral triangle resting on one outer side cannot be the unique vertex on another side. -/
theorem boundary_apex (b : AffineBasis (Fin 3) ℝ Plane) {L : ℝ} (hL : 0 < L)
    (sides : ∀ i j, i ≠ j → dist (b i) (b j) = L) {i j : Fin 3} (hij : i ≠ j)
    {P Q R : Plane} (distPQ : 0 < dist P Q) (eq1 : dist P R = dist P Q) (eq2 : dist Q R = dist P Q)
    (p0 : b.coord i P = 0) (q0 : b.coord i Q = 0) (rj : b.coord j R = 0)
    (pos : 0 ≤ b.coord i R) (pj : 0 ≤ b.coord j P) (qj : 0 ≤ b.coord j Q) :
    b.coord j P = 0 ∨ b.coord j Q = 0 := by
  obtain ⟨k, hki, hkj⟩ : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by fin_cases i <;> fin_cases j <;> decide
  have S (x : Plane) : b.coord k x = 1-b.coord i x-b.coord j x := by
    have u := b.sum_coord_apply_eq_one x
    rw [sum_fin_three _ hij hki.symm hkj.symm] at u
    linarith
  have d (p q : Plane) := equilateral_dist_sq b L sides p q
  simp only [sum_fin_three _ hij hki.symm hkj.symm] at d
  have A := d P R
  have B := d Q R
  have C := d P Q
  rw [eq1] at A
  rw [eq2] at B
  have A' := mul_left_cancel₀ (ne_of_gt (sq_pos_of_pos hL)) (A.symm.trans C)
  have B' := mul_left_cancel₀ (ne_of_gt (sq_pos_of_pos hL)) (B.symm.trans C)
  simp only [S,p0,q0,rj] at A' B' C
  let a := b.coord j P
  let e := b.coord j Q
  let h := b.coord i R
  have hd : a ≠ e := by
    intro H
    change b.coord j P = b.coord j Q at H
    rw [H] at C
    nlinarith only [C, sq_pos_of_pos distPQ]
  have d1 : a^2-a*h+h^2 = (a-e)^2 := by dsimp [a,e,h]; linarith only [A']
  have d2 : e^2-e*h+h^2 = (a-e)^2 := by dsimp [a,e,h]; linarith only [B']
  have prod : (a-e)*(a+e-h) = 0 := by linarith only [d1,d2]
  have he := (mul_eq_zero.mp prod).resolve_left (sub_ne_zero.mpr hd)
  have H : h = a+e := by linarith only [he]
  rw [H] at d1
  exact mul_eq_zero.mp (show a*e=0 by linarith only [d1])

end TriLower
