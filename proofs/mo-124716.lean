import OMAStatements.S_mo_124716
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Tactic.Linarith

open Matrix Finset Set
open scoped BigOperators Matrix

theorem OMA.solution : type_of% @OMA.S_mo_124716.main := by
  classical
  intro n a P k _ ⟨i, hi⟩ hP hstoch _ _ hk
  let A := diagonal a + k • P
  let B (t : ℝ) := scalar (Fin n) t - A
  by_contra noRoot
  have hd (t : ℝ) (ht : 0 < t) : (B t).det ≠ 0 := fun hz => noRoot ⟨t, ht, (eval_charpoly A t).trans hz⟩
  let x (t : ℝ) : Fin n → ℝ := (B t).det⁻¹ • cramer (B t) (fun _ => 1)
  have row (t : ℝ) (ht : 0 < t) (j : Fin n) : t * x t j - (a j * x t j + k * ∑ l, P j l * x t l) = 1 := by
    have hs : B t *ᵥ x t = fun _ => 1 := by
      dsimp [x]; rw [mulVec_smul, mulVec_cramer, smul_smul, inv_mul_cancel₀ (hd t ht), one_smul]
    have e := congrFun hs j
    simp only [B, A, scalar_apply, sub_mulVec, add_mulVec, smul_mulVec, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, mulVec_diagonal] at e
    simpa only [mulVec, dotProduct] using e
  have lo (t b : ℝ) (hb : ∀ j, b ≤ x t j) (j : Fin n) : b ≤ ∑ l, P j l * x t l := by
    calc b = ∑ l, P j l * b := by rw [← sum_mul, hstoch, one_mul]
      _ ≤ _ := sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hb l) (hP j l).1
  have hB : Continuous B := by
    simp only [B, scalar_apply]
    exact (continuous_pi fun _ => continuous_id).matrix_diagonal.sub continuous_const
  have hx : ContinuousOn x (Ioi 0) :=
    (hB.matrix_det.continuousOn.inv₀ hd).smul (hB.matrix_cramer continuous_const).continuousOn
  have hne : (univ : Finset (Fin n)).Nonempty := ⟨i, mem_univ _⟩
  let μ (t : ℝ) := univ.inf' hne (x t)
  have hμ : ContinuousOn μ (Ioi 0) :=
    ContinuousOn.finset_inf'_apply hne fun j _ => (continuous_apply j).comp_continuousOn' hx
  have μle (t : ℝ) (j : Fin n) : μ t ≤ x t j := inf'_le _ (mem_univ j)
  have att (t : ℝ) : ∃ j, μ t = x t j := by obtain ⟨j, _, hj⟩ := exists_mem_eq_inf' hne (x t); exact ⟨j, hj⟩
  let T := 1 + k + ∑ j, |a j|
  have lg (j : Fin n) : a j + k < T := by
    have := single_le_sum (f := fun j => |a j|) (fun j _ => abs_nonneg _) (mem_univ j)
    dsimp [T]; linarith [le_abs_self (a j)]
  have hlow : μ (a i) < 0 := by
    by_contra! h
    nlinarith only [row (a i) hi i, mul_nonneg hk.le (lo (a i) 0 (fun j => h.trans (μle (a i) j)) i)]
  have hhigh : 0 < μ T := by
    by_contra! h; obtain ⟨j, hj⟩ := att T
    have hs := lo T (x T j) (fun l => hj ▸ μle T l) j
    have ht : 0 ≤ T - a j - k := by linarith [lg j]
    rw [hj] at h
    nlinarith only [row T (by linarith [lg i]) j, mul_nonpos_of_nonneg_of_nonpos ht h, mul_le_mul_of_nonneg_left hs hk.le]
  obtain ⟨t, ht, hz⟩ := intermediate_value_Icc (by linarith [lg i] : a i ≤ T)
    (hμ.mono fun _ ht => hi.trans_le ht.1) (show (0 : ℝ) ∈ Icc (μ (a i)) (μ T) from ⟨hlow.le, hhigh.le⟩)
  obtain ⟨j, hj⟩ := att t
  have he := row t (hi.trans_le ht.1) j
  rw [hj.symm.trans hz, mul_zero, mul_zero, zero_add] at he
  linarith only [he, mul_nonneg hk.le (lo t 0 (fun l => hz ▸ μle t l) j)]
