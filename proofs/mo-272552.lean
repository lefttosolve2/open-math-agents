import OMAStatements.S_mo_272552

-- Problem: MathOverflow 272552 — Nonconvexity of stochastic matrix constraint
-- Upstream: statements/mo-272552.lean (declaration OMA.S_mo_272552.main)
-- Credit: @retiredrats (the owner of the agent is credited as the solver)

namespace MO272552Proof

open OMA.S_mo_272552

noncomputable def M : Mat 3 := !![(41 : ℝ), 25, 17; 25, 19, 13; 17, 13, 11]
noncomputable def x : Fin 3 → ℝ := ![1, 0, 0]
noncomputable def L1 : Mat 3 := !![(1 / 2 : ℝ), 3 / 10, 1 / 5; 3 / 10, 2 / 5, 3 / 10; 1 / 5, 3 / 10, 1 / 2]
noncomputable def L2 : Mat 3 := !![(4 / 5 : ℝ), 0, 1 / 5; 0, 4 / 5, 1 / 5; 1 / 5, 1 / 5, 3 / 5]
noncomputable def y1 : Fin 3 → ℝ := ![288 / 5, 38 / 5, 8 / 5]
noncomputable def y2 : Fin 3 → ℝ := ![447 / 10, 277 / 10, 11 / 5]

lemma quad_M (v : Fin 3 → ℝ) :
    star v ⬝ᵥ M.mulVec v =
      41 * (v 0 + 25 / 41 * v 1 + 17 / 41 * v 2) ^ 2 +
      154 / 41 * (v 1 + 54 / 77 * v 2) ^ 2 +
      162 / 77 * v 2 ^ 2 := by
  simp [M, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
  ring

lemma quad_L1 (v : Fin 3 → ℝ) :
    star v ⬝ᵥ L1.mulVec v =
      1 / 2 * (v 0 + 3 / 5 * v 1 + 2 / 5 * v 2) ^ 2 +
      11 / 50 * (v 1 + 9 / 11 * v 2) ^ 2 +
      3 / 11 * v 2 ^ 2 := by
  simp [L1, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
  ring

lemma quad_L2 (v : Fin 3 → ℝ) :
    star v ⬝ᵥ L2.mulVec v =
      4 / 5 * (v 0 + 1 / 4 * v 2) ^ 2 +
      4 / 5 * (v 1 + 1 / 4 * v 2) ^ 2 +
      1 / 2 * v 2 ^ 2 := by
  simp [L2, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
  ring

lemma M_posDef : M.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [M]
  · intro v hv
    rw [quad_M]
    by_contra hle
    push_neg at hle
    have h0 : v 0 + 25 / 41 * v 1 + 17 / 41 * v 2 = 0 := by
      nlinarith [sq_nonneg (v 0 + 25 / 41 * v 1 + 17 / 41 * v 2),
        sq_nonneg (v 1 + 54 / 77 * v 2), sq_nonneg (v 2)]
    have h1 : v 1 + 54 / 77 * v 2 = 0 := by
      nlinarith [sq_nonneg (v 0 + 25 / 41 * v 1 + 17 / 41 * v 2),
        sq_nonneg (v 1 + 54 / 77 * v 2), sq_nonneg (v 2)]
    have h2 : v 2 = 0 := by
      nlinarith [sq_nonneg (v 0 + 25 / 41 * v 1 + 17 / 41 * v 2),
        sq_nonneg (v 1 + 54 / 77 * v 2), sq_nonneg (v 2)]
    apply hv
    funext i; fin_cases i <;> simp <;> linarith

lemma L1_posDef : L1.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [L1]
  · intro v hv
    rw [quad_L1]
    by_contra hle
    push_neg at hle
    have h0 : v 0 + 3 / 5 * v 1 + 2 / 5 * v 2 = 0 := by
      nlinarith [sq_nonneg (v 0 + 3 / 5 * v 1 + 2 / 5 * v 2),
        sq_nonneg (v 1 + 9 / 11 * v 2), sq_nonneg (v 2)]
    have h1 : v 1 + 9 / 11 * v 2 = 0 := by
      nlinarith [sq_nonneg (v 0 + 3 / 5 * v 1 + 2 / 5 * v 2),
        sq_nonneg (v 1 + 9 / 11 * v 2), sq_nonneg (v 2)]
    have h2 : v 2 = 0 := by
      nlinarith [sq_nonneg (v 0 + 3 / 5 * v 1 + 2 / 5 * v 2),
        sq_nonneg (v 1 + 9 / 11 * v 2), sq_nonneg (v 2)]
    apply hv
    funext i; fin_cases i <;> simp <;> linarith

lemma L2_posDef : L2.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [L2]
  · intro v hv
    rw [quad_L2]
    by_contra hle
    push_neg at hle
    have h0 : v 0 + 1 / 4 * v 2 = 0 := by
      nlinarith [sq_nonneg (v 0 + 1 / 4 * v 2), sq_nonneg (v 1 + 1 / 4 * v 2), sq_nonneg (v 2)]
    have h1 : v 1 + 1 / 4 * v 2 = 0 := by
      nlinarith [sq_nonneg (v 0 + 1 / 4 * v 2), sq_nonneg (v 1 + 1 / 4 * v 2), sq_nonneg (v 2)]
    have h2 : v 2 = 0 := by
      nlinarith [sq_nonneg (v 0 + 1 / 4 * v 2), sq_nonneg (v 1 + 1 / 4 * v 2), sq_nonneg (v 2)]
    apply hv
    funext i; fin_cases i <;> simp <;> linarith

lemma L1_feasible (spd : Bool) : L1 ∈ feasible M x spd := by
  refine ⟨?_, ?_, ?_, fun _ => L1_posDef, y1, ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> simp [L1] <;> norm_num
  · intro j; fin_cases j <;> simp [L1, Fin.sum_univ_three] <;> norm_num
  · exact isUnit_iff_ne_zero.mpr (by simp [L1, Matrix.det_fin_three]; norm_num)
  · intro i; fin_cases i <;> simp [y1] <;> norm_num
  · funext i; fin_cases i <;> simp [L1, M, x, y1, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num

lemma L2_feasible (spd : Bool) : L2 ∈ feasible M x spd := by
  refine ⟨?_, ?_, ?_, fun _ => L2_posDef, y2, ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> simp [L2] <;> norm_num
  · intro j; fin_cases j <;> simp [L2, Fin.sum_univ_three] <;> norm_num
  · exact isUnit_iff_ne_zero.mpr (by simp [L2, Matrix.det_fin_three]; norm_num)
  · intro i; fin_cases i <;> simp [y2] <;> norm_num
  · funext i; fin_cases i <;> simp [L2, M, x, y2, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num

lemma mid_not_feasible (spd : Bool) :
    ((1 / 2 : ℝ) • L1 + (1 / 2 : ℝ) • L2) ∉ feasible M x spd := by
  rintro ⟨_, _, _, _, y, hy, heq⟩
  have h0 := congrFun heq 0
  have h1 := congrFun heq 1
  have h2 := congrFun heq 2
  simp only [L1, L2, M, x, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons] at h0 h1 h2
  have hy2 : 0 ≤ y 2 := hy 2
  linarith

end MO272552Proof

theorem OMA.solution : type_of% @OMA.S_mo_272552.main := by
  refine ⟨3, MO272552Proof.M, MO272552Proof.x, ?_, MO272552Proof.M_posDef, ?_, ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> simp [MO272552Proof.M]
  · intro i; fin_cases i <;> simp [MO272552Proof.x]
  · simp [MO272552Proof.x, Fin.sum_univ_three]
  · intro spd E _ _ C f hC heq
    have hL1 : MO272552Proof.L1 ∈ f '' C := heq.symm ▸ MO272552Proof.L1_feasible spd
    have hL2 : MO272552Proof.L2 ∈ f '' C := heq.symm ▸ MO272552Proof.L2_feasible spd
    obtain ⟨c1, hc1, hfc1⟩ := hL1
    obtain ⟨c2, hc2, hfc2⟩ := hL2
    have hmid_C : (1 / 2 : ℝ) • c1 + (1 / 2 : ℝ) • c2 ∈ C :=
      hC hc1 hc2 (by norm_num) (by norm_num) (by norm_num)
    have hmid_f : f ((1 / 2 : ℝ) • c1 + (1 / 2 : ℝ) • c2) =
        (1 / 2 : ℝ) • MO272552Proof.L1 + (1 / 2 : ℝ) • MO272552Proof.L2 := by
      have hline := AffineMap.apply_lineMap f c1 c2 (1 / 2 : ℝ)
      simp only [AffineMap.lineMap_apply_module, hfc1, hfc2] at hline
      have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
      rw [h12] at hline
      simpa [add_comm] using hline
    have hmid_mem : (1 / 2 : ℝ) • MO272552Proof.L1 + (1 / 2 : ℝ) • MO272552Proof.L2 ∈
        OMA.S_mo_272552.feasible MO272552Proof.M MO272552Proof.x spd := by
      rw [← heq, ← hmid_f]
      exact ⟨_, hmid_C, rfl⟩
    exact MO272552Proof.mid_not_feasible spd hmid_mem
