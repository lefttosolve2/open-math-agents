import OMAReductions.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R1_H2_R1_H1_R1_H2_R1

/-! Pullback of a plane curve under a projective change of coordinates. -/

open MvPolynomial Matrix

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R1_H2_R1_H1_R1_H2_R1.H3 := by
  classical
  intro M hm F hF
  let L (A : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 3) : MvPolynomial (Fin 2) ℝ :=
    C (A i 0) * X 0 + C (A i 1) * X 1 + C (A i 2)
  have ev (A) (i) (x : Fin 2 → ℝ) :
      eval x (L A i) = A.mulVec ![x 0,x 1,1] i := by
    simp [L, mulVec, dotProduct, Fin.sum_univ_succ, add_assoc]
  have deg (i) : (L M i).totalDegree ≤ 1 := by
    apply (totalDegree_add ..).trans
    apply max_le
    · apply (totalDegree_add ..).trans
      apply max_le <;> exact (totalDegree_mul ..).trans (by simp)
    · simp
  let d := F.totalDegree
  have bound (s) (hs : s ∈ F.support) : s 0 + s 1 ≤ d := by
    simpa [Finsupp.sum_fintype, Fin.sum_univ_succ] using le_totalDegree hs
  let term (s : Fin 2 →₀ ℕ) := C (coeff s F) * L M 0 ^ s 0 * L M 1 ^ s 1 *
    L M 2 ^ (d - (s 0 + s 1))
  let G := ∑ s ∈ F.support, term s
  have identity (x y : Fin 2 → ℝ) (t : ℝ)
      (hv : M.mulVec ![x 0,x 1,1] = t • ![y 0,y 1,1]) :
      eval x G = t ^ d * eval y F := by
    have val (i) := congrFun hv i
    conv_rhs => arg 2; rw [F.as_sum]
    simp only [G, map_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s hs
    have hd : d = s 0 + s 1 + (d - (s 0 + s 1)) := by have := bound s hs; omega
    simp only [term, map_mul, map_pow, eval_C, ev, val, Pi.smul_apply, smul_eq_mul,
      cons_val_zero, cons_val_one, cons_val_two, show vecHead (vecTail ![y 1, (1 : ℝ)]) = 1 by rfl, mul_one, eval_monomial]
    rw [Finsupp.prod_fintype]
    · simp only [Fin.prod_univ_two]
      conv_rhs => lhs; rw [hd, pow_add, pow_add]
      ring
    · simp
  refine ⟨G, ?_, ?_, ?_⟩
  · intro hg
    let B := M⁻¹
    have unit := isUnit_iff_ne_zero.mpr hm
    have hBM : B * M = 1 := M.nonsing_inv_mul unit
    have hMB : M * B = 1 := M.mul_nonsing_inv unit
    have hL : L B 2 ≠ 0 := by
      intro hl
      have van (x : Fin 2 → ℝ) := congrArg (eval x) hl
      have h0 := van ![0,0]
      have h1 := van ![1,0]
      have h2 := van ![0,1]
      simp [L] at h0 h1 h2
      have h := congrArg (fun A : Matrix (Fin 3) (Fin 3) ℝ => A 2 2) hBM
      simp [Matrix.mul_apply, Fin.sum_univ_succ, h0, show B 2 0 = 0 by linarith,
        show B 2 1 = 0 by linarith] at h
    obtain ⟨y, hy⟩ : ∃ y : Fin 2 → ℝ, eval y (F * L B 2) ≠ 0 := by
      by_contra! h
      exact mul_ne_zero hF hL (MvPolynomial.funext fun x => by simpa using h x)
    let w := B.mulVec ![y 0,y 1,1]
    have hw : w 2 ≠ 0 := by
      rw [map_mul, ev] at hy
      exact right_ne_zero_of_mul hy
    let x : Fin 2 → ℝ := ![w 0 / w 2,w 1 / w 2]
    have hx : ![x 0,x 1,1] = (w 2)⁻¹ • w := by
      ext i
      fin_cases i <;> simp [x, div_eq_inv_mul, hw]
    have hv : M.mulVec ![x 0,x 1,1] = (w 2)⁻¹ • ![y 0,y 1,1] := by
      rw [hx, Matrix.mulVec_smul, show M.mulVec w = _ from
        (Matrix.mulVec_mulVec ..).trans (by rw [hMB, Matrix.one_mulVec])]
    have he := identity x y _ hv
    rw [hg, map_zero] at he
    exact (mul_ne_zero (pow_ne_zero _ (inv_ne_zero hw))
      (left_ne_zero_of_mul (by simpa only [map_mul] using hy))) he.symm
  · apply totalDegree_finsetSum_le
    intro s hs
    have hp (i) (n : ℕ) : ((L M i)^n).totalDegree ≤ n :=
      (totalDegree_pow ..).trans (by simpa using Nat.mul_le_mul_left n (deg i))
    dsimp only [term]
    exact (totalDegree_mul ..).trans ((Nat.add_le_add
      ((totalDegree_mul ..).trans (Nat.add_le_add
        ((totalDegree_mul ..).trans (Nat.add_le_add_left (hp 0 _) _)) (hp 1 _)))
      (hp 2 _)).trans (by have hb := bound s hs; simp only [totalDegree_C, zero_add]; change _ ≤ d; omega))
  · intro p z v hv hx hy hz
    have hh : v = v 2 • ![z 0,z 1,1] := by
      ext i
      fin_cases i <;> simp [hx, hy] <;> field_simp
    rw [identity (fun i => p i) (fun i => z i) _ hh, hz, mul_zero]
