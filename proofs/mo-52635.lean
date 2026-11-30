import OMAStatements.S_mo_52635
import Mathlib

-- With Σ w_i Y_i = 0, the weighted variance identity gives
-- 2 (Σ w) V(Y) = Σ_{i,j} w_i w_j ‖Y_i - Y_j‖². By the triangle inequality along the chain,
-- ‖Y_i - Y_j‖ ≤ |s_i - s_j| (s the partial sums of d), with equality for the straight
-- configuration X_i = (s_i - c) e. Hence V(Y) ≤ V(X), and X is feasible.

namespace OMA.Proof_mo_52635

open scoped BigOperators RealInnerProductSpace

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))

theorem var_id {n : ℕ} (w : Fin (n + 1) → ℝ) (Y : Fin (n + 1) → E n)
    (h : ∑ i, w i • Y i = 0) :
    ∑ i, ∑ j, w i * w j * ‖Y i - Y j‖ ^ 2 = 2 * (∑ i, w i) * ∑ i, w i * ‖Y i‖ ^ 2 := by
  have hin : ∑ i, ∑ j, w i * w j * ⟪Y i, Y j⟫ = 0 := by
    have : ⟪∑ i, w i • Y i, ∑ j, w j • Y j⟫ = ∑ i, ∑ j, w i * w j * ⟪Y i, Y j⟫ := by
      simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        rw [real_inner_comm]; ring
    rw [← this, h, inner_zero_left]
  have expand : ∀ i j, w i * w j * ‖Y i - Y j‖ ^ 2 =
      w j * (w i * ‖Y i‖ ^ 2) + w i * (w j * ‖Y j‖ ^ 2) - 2 * (w i * w j * ⟪Y i, Y j⟫) := by
    intro i j; rw [norm_sub_sq_real]; ring
  simp only [expand, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum]
  rw [hin]
  ring

theorem chain {n : ℕ} (d : Fin n → ℝ) (Y : Fin (n + 1) → E n)
    (hY : ∀ j : Fin n, ‖Y j.succ - Y j.castSucc‖ ≤ d j) :
    ∀ k : ℕ, ∀ i j : Fin (n + 1), i.val + k = j.val →
      ‖Y j - Y i‖ ≤ Fin.partialSum d j - Fin.partialSum d i := by
  intro k
  induction k with
  | zero =>
    intro i j h
    have : i = j := Fin.ext (by omega)
    subst this; simp
  | succ k ih =>
    intro i j h
    have hj : j.val - 1 < n := by have := j.isLt; omega
    set j' : Fin n := ⟨j.val - 1, hj⟩
    have e1 : j = j'.succ := Fin.ext (by simp [j']; omega)
    have h2 := ih i j'.castSucc (by simp [j']; omega)
    rw [e1, Fin.partialSum_succ]
    calc ‖Y j'.succ - Y i‖ = ‖(Y j'.succ - Y j'.castSucc) + (Y j'.castSucc - Y i)‖ := by
          congr 1; abel
      _ ≤ ‖Y j'.succ - Y j'.castSucc‖ + ‖Y j'.castSucc - Y i‖ := norm_add_le _ _
      _ ≤ d j' + (Fin.partialSum d j'.castSucc - Fin.partialSum d i) := add_le_add (hY j') h2
      _ = _ := by ring

theorem dist_le {n : ℕ} (d : Fin n → ℝ) (Y : Fin (n + 1) → E n)
    (hY : ∀ j : Fin n, ‖Y j.succ - Y j.castSucc‖ ≤ d j) (i j : Fin (n + 1)) :
    ‖Y i - Y j‖ ≤ |Fin.partialSum d i - Fin.partialSum d j| := by
  rcases le_total i j with h | h
  · rw [norm_sub_rev]
    exact (chain d Y hY (j.val - i.val) i j (by have := Fin.le_def.1 h; omega)).trans
      (by rw [abs_sub_comm]; exact le_abs_self _)
  · exact (chain d Y hY (i.val - j.val) j i (by have := Fin.le_def.1 h; omega)).trans
      (le_abs_self _)

theorem main_proof : ∀ {n : ℕ} (w : Fin (n + 1) → ℝ) (d : Fin n → ℝ)
    (hw : ∀ i, 0 < w i) (hd : ∀ j, 0 ≤ d j),
    let s : Fin (n + 1) → ℝ := Fin.partialSum d
    let c : ℝ := (∑ i, w i * s i) / (∑ i, w i)
    let e : EuclideanSpace ℝ (Fin (n + 1)) :=
      EuclideanSpace.single 0 (1 : ℝ)
    let X : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) :=
      fun i => (s i - c) • e
    let feasible : (Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1))) → Prop :=
      fun Y => (∀ j : Fin n, ‖Y j.succ - Y j.castSucc‖ ≤ d j) ∧
        (∑ i, w i • Y i) = 0
    let V : (Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1))) → ℝ :=
      fun Y => ∑ i, w i * ‖Y i‖ ^ 2
    feasible X ∧ V X = (∑ i, w i * (s i - c) ^ 2) ∧
      ∀ Y, feasible Y → V Y ≤ V X := by
  intro n w d hw hd s c e X feasible V
  have hW : 0 < ∑ i, w i := Finset.sum_pos (fun i _ => hw i) Finset.univ_nonempty
  have he : ‖e‖ = 1 := by simp [e]
  have hXn : ∀ i, ‖X i‖ = |s i - c| := by
    intro i; simp only [X, norm_smul, he, mul_one, Real.norm_eq_abs]
  have hXd : ∀ i j, ‖X i - X j‖ = |s i - s j| := by
    intro i j
    simp only [X, ← sub_smul, norm_smul, he, mul_one, Real.norm_eq_abs]
    congr 1; ring
  have hsum : ∑ i, w i • X i = 0 := by
    simp only [X, smul_smul, ← Finset.sum_smul]
    have : ∑ i, w i * (s i - c) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      simp only [c]; field_simp; ring
    rw [this, zero_smul]
  have hfX : feasible X := by
    refine ⟨fun j => ?_, hsum⟩
    rw [hXd]
    simp only [s, Fin.partialSum_succ]
    rw [show Fin.partialSum d j.castSucc + d j - Fin.partialSum d j.castSucc = d j by ring,
      abs_of_nonneg (hd j)]
  have hVX : V X = ∑ i, w i * (s i - c) ^ 2 := by
    simp only [V, hXn, sq_abs]
  refine ⟨hfX, hVX, fun Y hY => ?_⟩
  have h1 := var_id w Y hY.2
  have h2 := var_id w X hsum
  have hle : ∑ i, ∑ j, w i * w j * ‖Y i - Y j‖ ^ 2 ≤ ∑ i, ∑ j, w i * w j * ‖X i - X j‖ ^ 2 := by
    apply Finset.sum_le_sum; intro i _
    apply Finset.sum_le_sum; intro j _
    apply mul_le_mul_of_nonneg_left _ (mul_pos (hw i) (hw j)).le
    rw [hXd]
    exact pow_le_pow_left₀ (norm_nonneg _) (dist_le d Y hY.1 i j) 2
  rw [h1, h2] at hle
  have : 2 * (∑ i, w i) * V Y ≤ 2 * (∑ i, w i) * V X := hle
  exact le_of_mul_le_mul_left this (by positivity)

end OMA.Proof_mo_52635

open OMA.Proof_mo_52635 in
theorem OMA.solution : type_of% @OMA.S_mo_52635.main := main_proof
