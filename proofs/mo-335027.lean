import OMAStatements.S_mo_335027
import Mathlib

open scoped Matrix.Norms.L2Operator
open OMA.S_mo_335027

namespace OMA.P_mo_335027

lemma angle_unique (a b t : ℝ) (ha : t < a ∧ a < t + 2 * Real.pi)
    (hb : t < b ∧ b < t + 2 * Real.pi)
    (h : Complex.exp ((a : ℂ) * Complex.I) = Complex.exp ((b : ℂ) * Complex.I)) : a = b := by
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  have hk' : a = b + (k : ℝ) * (2 * Real.pi) := by
    have hi := congrArg Complex.im hk
    simpa using hi
  have hp : 0 < 2 * Real.pi := by positivity
  have hklo : (-1 : ℝ) < k := by nlinarith [ha.1, hb.2]
  have hkhi : (k : ℝ) < 1 := by nlinarith [ha.2, hb.1]
  have kz : k = 0 := by
    have hl : (-1 : ℤ) < k := by exact_mod_cast hklo
    have hr : k < (1 : ℤ) := by exact_mod_cast hkhi
    omega
  simp [kz] at hk'
  exact hk'

lemma angle_drop (a b d : ℝ) (hd : 0 < d) (hba : b ≤ a)
    (h : Complex.exp ((b : ℂ) * Complex.I) =
      Complex.exp (((a + d : ℝ) : ℂ) * Complex.I)) :
    a - b ≥ 2 * Real.pi - d := by
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  have hk' : b = (a + d) + (k : ℝ) * (2 * Real.pi) := by
    have hi := congrArg Complex.im hk
    simpa using hi
  have hp : 0 < 2 * Real.pi := by positivity
  have hkneg : (k : ℝ) < 0 := by nlinarith
  have hkneg' : k < 0 := by exact_mod_cast hkneg
  have hk'': (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
  nlinarith


lemma branch_diag {n : ℕ} (z : Fin n → ℂ) (t : ℝ) (L : Matrix (Fin n) (Fin n) ℂ)
    (h : IsBranchLog t (Matrix.diagonal z) L) :
    ∃ f : ℂ → ℝ, (∀ i, t < f (z i) ∧ f (z i) < t + 2 * Real.pi ∧
      Complex.exp ((f (z i) : ℂ) * Complex.I) = z i) ∧
      L = Matrix.diagonal (fun i => (f (z i) : ℂ) * Complex.I) := by
  obtain ⟨f, hf⟩ := h
  have facts (i : Fin n) := hf (z i) (Pi.single i 1) (by
    intro hx
    have hi := congrFun hx i
    simpa using hi) (by
    rw [Matrix.diagonal_mulVec_single]
    ext j
    by_cases hij : j = i <;> simp [hij])
  refine ⟨f, fun i => ⟨(facts i).1, (facts i).2.1, (facts i).2.2.1⟩, ?_⟩
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [Matrix.diagonal_mulVec_single]
  have h := (facts i).2.2.2
  ext j
  have hj := congrFun h j
  by_cases hij : j = i <;> simpa [hij] using hj

lemma cyclic_drop (n : ℕ) (hn : 0 < n) (a : ℕ → ℝ) (heq : a n = a 0) :
    ∃ k < n, a (k + 1) ≤ a k := by
  by_contra h
  have hi : ∀ k < n, a k < a (k + 1) := by
    push_neg at h
    exact h
  have bound : ∀ k ≤ n, 0 < k → a 0 < a k := by
    intro k hk hp
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hzero : k = 0
      · subst k
        exact hi 0 hn
      · exact lt_trans (ih (by omega) (by omega)) (hi k (by omega))
  have := bound n (le_refl _) hn
  linarith

noncomputable def root (d : ℝ) (k : ℕ) : ℂ :=
  Complex.exp ((((k : ℝ) * d : ℝ) : ℂ) * Complex.I)

lemma root_succ (d : ℝ) (k : ℕ) :
    root d (k + 1) = root d k * Complex.exp ((d : ℂ) * Complex.I) := by
  rw [root, root, ← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma root_zero (d : ℝ) : root d 0 = 1 := by simp [root]

lemma root_period (n : ℕ) (hn : n ≠ 0) : root (2 * Real.pi / n) n = 1 := by
  have hr : (n : ℝ) * (2 * Real.pi / n) = 2 * Real.pi := by
    field_simp
  rw [root, hr]
  push_cast
  exact Complex.exp_two_pi_mul_I

lemma root_norm (d : ℝ) (k : ℕ) : ‖root d k‖ = 1 := by
  simp [root, Complex.norm_exp]

lemma root_dist (d : ℝ) (k : ℕ) (hd : 0 ≤ d) :
    ‖root d k - root d (k + 1)‖ ≤ d := by
  rw [root_succ]
  have h : root d k - root d k * Complex.exp ((d : ℂ) * Complex.I) =
      -(root d k * (Complex.exp (Complex.I * d) - 1)) := by rw [mul_comm (d : ℂ) Complex.I]; ring
  rw [h, norm_neg, norm_mul, root_norm, one_mul]
  simpa [Real.norm_eq_abs, abs_of_nonneg hd] using
    (Real.norm_exp_I_mul_ofReal_sub_one_le (x := d))

lemma diag_unitary {n : ℕ} (z : Fin n → ℂ) (hz : ∀ i, ‖z i‖ = 1) :
    Matrix.diagonal z ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal]
  rw [← Matrix.diagonal_one]
  congr 1
  ext i
  change z i * star (z i) = 1
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz i]
  norm_num

lemma diag_norm_dist {n : ℕ} (z w : Fin n → ℂ) (d : ℝ)
    (hd : 0 ≤ d) (h : ∀ i, ‖z i - w i‖ ≤ d) :
    ‖Matrix.diagonal z - Matrix.diagonal w‖ ≤ d := by
  rw [Matrix.diagonal_sub, Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg hd).2 h

lemma log_gap (n : ℕ) (hn : 0 < n) (d : ℝ) (hd : 0 < d)
    (hp : root d n = root d 0) (t : ℝ)
    (L M : Matrix (Fin n) (Fin n) ℂ)
    (hL : IsBranchLog t (Matrix.diagonal (fun i : Fin n => root d i.val)) L)
    (hM : IsBranchLog t (Matrix.diagonal (fun i : Fin n => root d (i.val + 1))) M) :
    2 * Real.pi - d ≤ ‖L - M‖ := by
  obtain ⟨f, hf, rfl⟩ := branch_diag _ _ _ hL
  obtain ⟨g, hg, rfl⟩ := branch_diag _ _ _ hM
  have hf' (k : ℕ) (hk : k ≤ n) :
      t < f (root d k) ∧ f (root d k) < t + 2 * Real.pi ∧
        Complex.exp ((f (root d k) : ℂ) * Complex.I) = root d k := by
    rcases lt_or_eq_of_le hk with hk | rfl
    · exact hf ⟨k, hk⟩
    · rw [hp]
      exact hf ⟨0, hn⟩
  obtain ⟨k, hk, hdrop⟩ := cyclic_drop n hn (fun k => f (root d k)) (by rw [hp])
  let i : Fin n := ⟨k, hk⟩
  have hmatch : g (root d (k + 1)) = f (root d (k + 1)) := by
    apply angle_unique _ _ t ⟨(hg i).1, (hg i).2.1⟩
      ⟨(hf' (k + 1) (by omega)).1, (hf' (k + 1) (by omega)).2.1⟩
    exact (hg i).2.2.trans (hf' (k + 1) (by omega)).2.2.symm
  have hstep : Complex.exp ((f (root d (k + 1)) : ℂ) * Complex.I) =
      Complex.exp (((f (root d k) + d : ℝ) : ℂ) * Complex.I) := by
    rw [(hf' (k + 1) (by omega)).2.2, Complex.ofReal_add, add_mul, Complex.exp_add,
      (hf' k (by omega)).2.2, ← root_succ]
  have hbig := angle_drop _ _ d hd hdrop hstep
  rw [Matrix.diagonal_sub, Matrix.l2_opNorm_diagonal]
  have hnorm := norm_le_pi_norm (fun i : Fin n =>
    (f (root d i.val) : ℂ) * Complex.I - (g (root d (i.val + 1)) : ℂ) * Complex.I) i
  have hval : ‖(f (root d k) : ℂ) * Complex.I -
      (g (root d (k + 1)) : ℂ) * Complex.I‖ =
      |f (root d k) - f (root d (k + 1))| := by
    rw [hmatch, ← sub_mul, ← Complex.ofReal_sub, norm_mul]
    simp only [Complex.norm_I, mul_one]
    rw [Complex.norm_real, Real.norm_eq_abs]
  change ‖(f (root d k) : ℂ) * Complex.I -
    (g (root d (k + 1)) : ℂ) * Complex.I‖ ≤ _ at hnorm
  rw [hval, abs_of_nonneg (sub_nonneg.mpr hdrop)] at hnorm
  exact hbig.trans hnorm

end OMA.P_mo_335027

open OMA.P_mo_335027

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_335027.main) := by
  rintro ⟨C, δ, hδ, h⟩
  let ε : ℝ := min (δ / 2) (1 / (|C| + 1))
  have hden : 0 < |C| + 1 := by positivity
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεδ : ε < δ := by
    have := min_le_left (δ / 2) (1 / (|C| + 1))
    dsimp [ε]
    linarith
  have hεbound : ε * (|C| + 1) ≤ 1 := by
    apply (le_div_iff₀ hden).mp
    exact min_le_right _ _
  have hC : C * ε < 1 := by
    have hdiff := mul_nonneg (sub_nonneg.mpr (le_abs_self C)) hε.le
    nlinarith
  obtain ⟨n, hn⟩ := exists_nat_gt (max 2 (2 * Real.pi / ε))
  have hn2 : (2 : ℝ) < n := lt_of_le_of_lt (le_max_left _ _) hn
  have hnε : 2 * Real.pi / ε < n := lt_of_le_of_lt (le_max_right _ _) hn
  have hnr : 0 < (n : ℝ) := by linarith
  have hn0 : 0 < n := by exact_mod_cast hnr
  let d : ℝ := 2 * Real.pi / n
  have hd : 0 < d := by dsimp [d]; positivity
  have hdε : d < ε := by
    dsimp [d]
    apply (div_lt_iff₀ hnr).2
    have := (div_lt_iff₀ hε).1 hnε
    nlinarith
  have hdpi : d < Real.pi := by
    dsimp [d]
    apply (div_lt_iff₀ hnr).2
    nlinarith [Real.pi_pos]
  let U : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal (fun i => root d i.val)
  let V : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal (fun i => root d (i.val + 1))
  have hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ := diag_unitary _ (fun i => root_norm _ _)
  have hV : V ∈ Matrix.unitaryGroup (Fin n) ℂ := diag_unitary _ (fun i => root_norm _ _)
  have huv : ‖U - V‖ < ε := by
    apply lt_of_le_of_lt _ hdε
    apply diag_norm_dist _ _ d hd.le
    intro i
    exact root_dist d i.val hd.le
  obtain ⟨t, L, M, hL, hM, hsmall⟩ := h ε hε hεδ n U V hU hV huv
  have hperiod : root d n = root d 0 := by
    dsimp [d]
    rw [root_period n (by omega), root_zero]
  have hbig := log_gap n hn0 d hd hperiod t L M hL hM
  have hp := Real.pi_gt_three
  linarith
