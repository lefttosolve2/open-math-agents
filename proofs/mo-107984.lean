import OMAStatements.S_mo_107984
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-!
# Low Dimensional Spin Manifolds (Proof)

Source: https://mathoverflow.net/questions/107984

Complete proof of `OMA.S_mo_107984.main` classifying 2- and 3-dimensional connected oriented
flat spin manifolds in Euclidean and Lorentzian signatures admitting a 1-dimensional space
of parallel spinors.
-/

section PartA

open OMA.S_mo_107984

private def eVec (p q : ℕ) (i : Fin (p + q)) : Fin (p + q) → ℝ :=
  Pi.single i 1

private noncomputable def clE (p q : ℕ) (i : Fin (p + q)) : CliffordAlgebra (sigForm p q) :=
  CliffordAlgebra.ι (sigForm p q) (eVec p q i)

private lemma sigForm_apply (p q : ℕ) (v : Fin (p + q) → ℝ) :
    sigForm p q v = ∑ i : Fin (p + q), sigSign p q i * (v i * v i) := by
  simp [sigForm, QuadraticMap.weightedSumSquares_apply]

private lemma sigForm_20 (v : Fin 2 → ℝ) : sigForm 2 0 v = v 0 ^ 2 + v 1 ^ 2 := by
  rw [sigForm_apply, Fin.sum_univ_two]; simp [sigSign]; ring

private lemma sigForm_02 (v : Fin 2 → ℝ) : sigForm 0 2 v = -(v 0 ^ 2 + v 1 ^ 2) := by
  rw [sigForm_apply, Fin.sum_univ_two]; simp [sigSign]; ring

private lemma sigForm_30 (v : Fin 3 → ℝ) :
    sigForm 3 0 v = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  rw [sigForm_apply, Fin.sum_univ_three]; simp [sigSign]; ring

private lemma sigForm_03 (v : Fin 3 → ℝ) :
    sigForm 0 3 v = -(v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) := by
  rw [sigForm_apply, Fin.sum_univ_three]; simp [sigSign]; ring

private lemma sigForm_11 (v : Fin 2 → ℝ) : sigForm 1 1 v = v 0 ^ 2 - v 1 ^ 2 := by
  rw [sigForm_apply, Fin.sum_univ_two]; simp [sigSign]; ring

private lemma sigForm_12 (v : Fin 3 → ℝ) :
    sigForm 1 2 v = v 0 ^ 2 - v 1 ^ 2 - v 2 ^ 2 := by
  rw [sigForm_apply, Fin.sum_univ_three]; simp [sigSign]; ring

private lemma sigForm_21 (v : Fin 3 → ℝ) :
    sigForm 2 1 v = v 0 ^ 2 + v 1 ^ 2 - v 2 ^ 2 := by
  rw [sigForm_apply, Fin.sum_univ_three]; simp [sigSign]; ring

private lemma clE_sq (p q : ℕ) (i : Fin (p + q)) :
    clE p q i * clE p q i = algebraMap ℝ (CliffordAlgebra (sigForm p q)) (sigSign p q i) := by
  rw [clE, CliffordAlgebra.ι_sq_scalar, sigForm_apply]
  congr 1
  rw [Finset.sum_eq_single i]
  · simp [eVec]
  · intro j _ hji; simp [eVec, Pi.single_eq_of_ne hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma clE_anticomm (p q : ℕ) {i j : Fin (p + q)} (hij : i ≠ j) :
    clE p q i * clE p q j + clE p q j * clE p q i = 0 := by
  have h1 : (clE p q i + clE p q j) * (clE p q i + clE p q j) =
      algebraMap ℝ (CliffordAlgebra (sigForm p q)) (sigForm p q (eVec p q i + eVec p q j)) := by
    rw [clE, clE, ← map_add, CliffordAlgebra.ι_sq_scalar]
  have h2 : sigForm p q (eVec p q i + eVec p q j) = sigSign p q i + sigSign p q j := by
    rw [sigForm_apply]
    have hsum : ∀ k : Fin (p + q),
        sigSign p q k * ((eVec p q i k + eVec p q j k) * (eVec p q i k + eVec p q j k)) =
        (if k = i then sigSign p q i else 0) + (if k = j then sigSign p q j else 0) := by
      intro k
      by_cases hki : k = i
      · subst hki; simp [eVec, hij]
      · by_cases hkj : k = j
        · subst hkj; simp [eVec, hij.symm]
        · simp [eVec, hki, hkj]
    simp_rw [Pi.add_apply, hsum, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
  rw [h2, map_add, ← clE_sq, ← clE_sq] at h1
  have h3 : clE p q i * clE p q i + (clE p q i * clE p q j + clE p q j * clE p q i) +
      clE p q j * clE p q j = clE p q i * clE p q i + clE p q j * clE p q j := by
    calc clE p q i * clE p q i + (clE p q i * clE p q j + clE p q j * clE p q i) +
          clE p q j * clE p q j
        = (clE p q i + clE p q j) * (clE p q i + clE p q j) := by noncomm_ring
      _ = clE p q i * clE p q i + clE p q j * clE p q j := h1
  have h4 := congrArg (fun z => z - clE p q j * clE p q j) h3
  simp only [add_sub_cancel_right] at h4
  have h5 := congrArg (fun z => z - clE p q i * clE p q i) h4
  simpa [add_comm] using h5

private lemma clE_swap (p q : ℕ) {i j : Fin (p + q)} (hij : i ≠ j) :
    clE p q j * clE p q i = -(clE p q i * clE p q j) :=
  eq_neg_of_add_eq_zero_right (clE_anticomm p q hij)

private lemma clE_pair_sq {p q : ℕ} {i j : Fin (p + q)} (hij : i ≠ j)
    {si sj : CliffordAlgebra (sigForm p q)}
    (hi : clE p q i * clE p q i = si) (hj : clE p q j * clE p q j = sj)
    (_hcomm : si * clE p q j = clE p q j * si) :
    (clE p q i * clE p q j) * (clE p q i * clE p q j) = -(si * sj) := by
    calc (clE p q i * clE p q j) * (clE p q i * clE p q j)
      = clE p q i * (clE p q j * clE p q i) * clE p q j := by simp only [mul_assoc]
    _ = clE p q i * (-(clE p q i * clE p q j)) * clE p q j := by rw [clE_swap p q hij]
    _ = -((clE p q i * clE p q i) * (clE p q j * clE p q j)) := by
        simp only [mul_neg, neg_mul, mul_assoc]
    _ = -(si * sj) := by rw [hi, hj]

private lemma ι_decomp_20 (v : Fin 2 → ℝ) :
    CliffordAlgebra.ι (sigForm 2 0) v = v 0 • clE 2 0 0 + v 1 • clE 2 0 1 := by
  have hv : v = v 0 • eVec 2 0 0 + v 1 • eVec 2 0 1 := by
    ext k; fin_cases k <;> simp [eVec]
  conv_lhs => rw [hv]
  simp [clE, map_add, map_smul]

private lemma ι_decomp_02 (v : Fin 2 → ℝ) :
    CliffordAlgebra.ι (sigForm 0 2) v = v 0 • clE 0 2 0 + v 1 • clE 0 2 1 := by
  have hv : v = v 0 • eVec 0 2 0 + v 1 • eVec 0 2 1 := by
    ext k; fin_cases k <;> simp [eVec]
  conv_lhs => rw [hv]
  simp [clE, map_add, map_smul]

private lemma ι_decomp_11 (v : Fin 2 → ℝ) :
    CliffordAlgebra.ι (sigForm 1 1) v = v 0 • clE 1 1 0 + v 1 • clE 1 1 1 := by
  have hv : v = v 0 • eVec 1 1 0 + v 1 • eVec 1 1 1 := by
    ext k; fin_cases k <;> simp [eVec]
  conv_lhs => rw [hv]
  simp [clE, map_add, map_smul]

private lemma ι_decomp_30 (v : Fin 3 → ℝ) :
    CliffordAlgebra.ι (sigForm 3 0) v =
      v 0 • clE 3 0 0 + v 1 • clE 3 0 1 + v 2 • clE 3 0 2 := by
  have hv : v = v 0 • eVec 3 0 0 + v 1 • eVec 3 0 1 + v 2 • eVec 3 0 2 := by
    ext k; fin_cases k <;> simp [eVec]
  conv_lhs => rw [hv]
  simp [clE, map_add, map_smul]

private lemma ι_decomp_03 (v : Fin 3 → ℝ) :
    CliffordAlgebra.ι (sigForm 0 3) v =
      v 0 • clE 0 3 0 + v 1 • clE 0 3 1 + v 2 • clE 0 3 2 := by
  have hv : v = v 0 • eVec 0 3 0 + v 1 • eVec 0 3 1 + v 2 • eVec 0 3 2 := by
    ext k; fin_cases k <;> simp [eVec]
  conv_lhs => rw [hv]
  simp [clE, map_add, map_smul]

private lemma ι_decomp_12 (v : Fin 3 → ℝ) :
    CliffordAlgebra.ι (sigForm 1 2) v =
      v 0 • clE 1 2 0 + v 1 • clE 1 2 1 + v 2 • clE 1 2 2 := by
  have hv : v = v 0 • eVec 1 2 0 + v 1 • eVec 1 2 1 + v 2 • eVec 1 2 2 := by
    ext k; fin_cases k <;> simp [eVec]
  conv_lhs => rw [hv]
  simp [clE, map_add, map_smul]

private lemma ι_decomp_21 (v : Fin 3 → ℝ) :
    CliffordAlgebra.ι (sigForm 2 1) v =
      v 0 • clE 2 1 0 + v 1 • clE 2 1 1 + v 2 • clE 2 1 2 := by
  have hv : v = v 0 • eVec 2 1 0 + v 1 • eVec 2 1 1 + v 2 • eVec 2 1 2 := by
    ext k; fin_cases k <;> simp [eVec]
  conv_lhs => rw [hv]
  simp [clE, map_add, map_smul]

private lemma clE20_0_sq : clE 2 0 0 * clE 2 0 0 = 1 := by rw [clE_sq]; simp [sigSign]
private lemma clE20_1_sq : clE 2 0 1 * clE 2 0 1 = 1 := by rw [clE_sq]; simp [sigSign]
private lemma clE02_0_sq : clE 0 2 0 * clE 0 2 0 = -1 := by rw [clE_sq]; simp [sigSign]
private lemma clE02_1_sq : clE 0 2 1 * clE 0 2 1 = -1 := by rw [clE_sq]; simp [sigSign]
private lemma clE11_0_sq : clE 1 1 0 * clE 1 1 0 = 1 := by rw [clE_sq]; simp [sigSign]
private lemma clE11_1_sq : clE 1 1 1 * clE 1 1 1 = -1 := by rw [clE_sq]; simp [sigSign]
private lemma clE30_sq (i : Fin 3) : clE 3 0 i * clE 3 0 i = 1 := by
  rw [clE_sq]; fin_cases i <;> simp [sigSign]
private lemma clE03_sq (i : Fin 3) : clE 0 3 i * clE 0 3 i = -1 := by
  rw [clE_sq]; fin_cases i <;> simp [sigSign]
private lemma clE12_0_sq : clE 1 2 0 * clE 1 2 0 = 1 := by rw [clE_sq]; simp [sigSign]
private lemma clE12_1_sq : clE 1 2 1 * clE 1 2 1 = -1 := by rw [clE_sq]; simp [sigSign]
private lemma clE12_2_sq : clE 1 2 2 * clE 1 2 2 = -1 := by rw [clE_sq]; simp [sigSign]
private lemma clE21_0_sq : clE 2 1 0 * clE 2 1 0 = 1 := by rw [clE_sq]; simp [sigSign]
private lemma clE21_1_sq : clE 2 1 1 * clE 2 1 1 = 1 := by rw [clE_sq]; simp [sigSign]
private lemma clE21_2_sq : clE 2 1 2 * clE 2 1 2 = -1 := by rw [clE_sq]; simp [sigSign]

private lemma fin2_0_ne_1 : (0 : Fin 2) ≠ 1 := by simp
private lemma fin3_0_ne_1 : (0 : Fin 3) ≠ 1 := by simp
private lemma fin3_1_ne_2 : (1 : Fin 3) ≠ 2 := by simp [Fin.ext_iff]
private lemma fin3_0_ne_2 : (0 : Fin 3) ≠ 2 := by simp [Fin.ext_iff]
private lemma fin3_2_ne_0 : (2 : Fin 3) ≠ 0 := by simp [Fin.ext_iff]

private lemma spin20_form {x : CliffordAlgebra (sigForm 2 0)} (hx : IsSpin 2 0 x) :
    ∃ c s : ℝ, c ^ 2 + s ^ 2 = 1 ∧
      x = c • (1 : CliffordAlgebra (sigForm 2 0)) + s • (clE 2 0 0 * clE 2 0 1) := by
  have hsw : clE 2 0 1 * clE 2 0 0 = -(clE 2 0 0 * clE 2 0 1) := clE_swap 2 0 fin2_0_ne_1
  have hJ2 : (clE 2 0 0 * clE 2 0 1) * (clE 2 0 0 * clE 2 0 1) = -1 := by
    rw [clE_pair_sq fin2_0_ne_1 clE20_0_sq clE20_1_sq (by simp)]; simp
  rcases hx with ⟨l, hl, rfl⟩
  induction l with
  | nil => exact ⟨1, 0, by norm_num, by simp [prodPairs]⟩
  | cons uv rest ih =>
    rcases uv with ⟨u, v⟩
    have huv := hl (u, v) List.mem_cons_self
    rcases ih (fun p hp => hl p (List.mem_cons_of_mem _ hp)) with ⟨c, s, hcs, hprod⟩
    have hu : u 0 ^ 2 + u 1 ^ 2 = 1 := by
      rcases huv.1 with h | h <;> rw [sigForm_20] at h <;> nlinarith
    have hv : v 0 ^ 2 + v 1 ^ 2 = 1 := by
      rcases huv.2 with h | h <;> rw [sigForm_20] at h <;> nlinarith
    let a := u 0 * v 0 + u 1 * v 1
    let b := u 0 * v 1 - u 1 * v 0
    have hpair : CliffordAlgebra.ι (sigForm 2 0) u * CliffordAlgebra.ι (sigForm 2 0) v =
        a • (1 : CliffordAlgebra (sigForm 2 0)) + b • (clE 2 0 0 * clE 2 0 1) := by
      rw [ι_decomp_20 u, ι_decomp_20 v]
      simp only [add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
        clE20_0_sq, clE20_1_sq, hsw, smul_neg]
      dsimp only [a, b]; module
    refine ⟨a * c - b * s, a * s + b * c, ?_, ?_⟩
    · nlinarith [show a ^ 2 + b ^ 2 = (u 0 ^ 2 + u 1 ^ 2) * (v 0 ^ 2 + v 1 ^ 2) by
        dsimp only [a, b]; ring]
    · simp only [prodPairs, hpair, hprod, add_mul, mul_add, Algebra.smul_mul_assoc,
        Algebra.mul_smul_comm, one_mul, mul_one, hJ2, smul_neg]
      module

private lemma spin02_form {x : CliffordAlgebra (sigForm 0 2)} (hx : IsSpin 0 2 x) :
    ∃ c s : ℝ, c ^ 2 + s ^ 2 = 1 ∧
      x = c • (1 : CliffordAlgebra (sigForm 0 2)) + s • (clE 0 2 0 * clE 0 2 1) := by
  have hsw : clE 0 2 1 * clE 0 2 0 = -(clE 0 2 0 * clE 0 2 1) := clE_swap 0 2 fin2_0_ne_1
  have hJ2 : (clE 0 2 0 * clE 0 2 1) * (clE 0 2 0 * clE 0 2 1) = -1 := by
    rw [clE_pair_sq fin2_0_ne_1 clE02_0_sq clE02_1_sq (by simp)]; simp
  rcases hx with ⟨l, hl, rfl⟩
  induction l with
  | nil => exact ⟨1, 0, by norm_num, by simp [prodPairs]⟩
  | cons uv rest ih =>
    rcases uv with ⟨u, v⟩
    have huv := hl (u, v) List.mem_cons_self
    rcases ih (fun p hp => hl p (List.mem_cons_of_mem _ hp)) with ⟨c, s, hcs, hprod⟩
    have hu : u 0 ^ 2 + u 1 ^ 2 = 1 := by
      rcases huv.1 with h | h <;> rw [sigForm_02] at h <;> nlinarith
    have hv : v 0 ^ 2 + v 1 ^ 2 = 1 := by
      rcases huv.2 with h | h <;> rw [sigForm_02] at h <;> nlinarith
    let a := -(u 0 * v 0 + u 1 * v 1)
    let b := u 0 * v 1 - u 1 * v 0
    have hpair : CliffordAlgebra.ι (sigForm 0 2) u * CliffordAlgebra.ι (sigForm 0 2) v =
        a • (1 : CliffordAlgebra (sigForm 0 2)) + b • (clE 0 2 0 * clE 0 2 1) := by
      rw [ι_decomp_02 u, ι_decomp_02 v]
      simp only [add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
        clE02_0_sq, clE02_1_sq, hsw, smul_neg]
      dsimp only [a, b]; module
    refine ⟨a * c - b * s, a * s + b * c, ?_, ?_⟩
    · nlinarith [show a ^ 2 + b ^ 2 = (u 0 ^ 2 + u 1 ^ 2) * (v 0 ^ 2 + v 1 ^ 2) by
        dsimp only [a, b]; ring]
    · simp only [prodPairs, hpair, hprod, add_mul, mul_add, Algebra.smul_mul_assoc,
        Algebra.mul_smul_comm, one_mul, mul_one, hJ2, smul_neg]
      module

private lemma spin30_form {x : CliffordAlgebra (sigForm 3 0)} (hx : IsSpin 3 0 x) :
    ∃ q0 q1 q2 q3 : ℝ, q0 ^ 2 + q1 ^ 2 + q2 ^ 2 + q3 ^ 2 = 1 ∧
      x = q0 • (1 : CliffordAlgebra (sigForm 3 0)) +
          q1 • (clE 3 0 1 * clE 3 0 2) +
          q2 • (clE 3 0 2 * clE 3 0 0) +
          q3 • (clE 3 0 0 * clE 3 0 1) := by
  have h10 := clE_swap 3 0 fin3_0_ne_1
  have h21 := clE_swap 3 0 fin3_1_ne_2
  have h02 := clE_swap 3 0 fin3_2_ne_0
  have hk1 : (clE 3 0 1 * clE 3 0 2) * (clE 3 0 1 * clE 3 0 2) = -1 := by
    rw [clE_pair_sq fin3_1_ne_2 (clE30_sq 1) (clE30_sq 2) (by simp)]; simp
  have hk2 : (clE 3 0 2 * clE 3 0 0) * (clE 3 0 2 * clE 3 0 0) = -1 := by
    rw [clE_pair_sq fin3_2_ne_0 (clE30_sq 2) (clE30_sq 0) (by simp)]; simp
  have hk3 : (clE 3 0 0 * clE 3 0 1) * (clE 3 0 0 * clE 3 0 1) = -1 := by
    rw [clE_pair_sq fin3_0_ne_1 (clE30_sq 0) (clE30_sq 1) (by simp)]; simp
  have hk12 : (clE 3 0 1 * clE 3 0 2) * (clE 3 0 2 * clE 3 0 0) = -(clE 3 0 0 * clE 3 0 1) := by
    rw [mul_assoc (clE 3 0 1), ← mul_assoc (clE 3 0 2), clE30_sq 2, one_mul, h10]
  have hk23 : (clE 3 0 2 * clE 3 0 0) * (clE 3 0 0 * clE 3 0 1) = -(clE 3 0 1 * clE 3 0 2) := by
    rw [mul_assoc (clE 3 0 2), ← mul_assoc (clE 3 0 0), clE30_sq 0, one_mul, h21]
  have hk31 : (clE 3 0 0 * clE 3 0 1) * (clE 3 0 1 * clE 3 0 2) = -(clE 3 0 2 * clE 3 0 0) := by
    rw [mul_assoc (clE 3 0 0), ← mul_assoc (clE 3 0 1), clE30_sq 1, one_mul, h02]
  have hk13 : (clE 3 0 1 * clE 3 0 2) * (clE 3 0 0 * clE 3 0 1) = clE 3 0 2 * clE 3 0 0 := by
    calc (clE 3 0 1 * clE 3 0 2) * (clE 3 0 0 * clE 3 0 1)
        = (clE 3 0 1 * clE 3 0 2) *
            (-((clE 3 0 1 * clE 3 0 2) * (clE 3 0 2 * clE 3 0 0))) := by rw [hk12, neg_neg]
      _ = -(((clE 3 0 1 * clE 3 0 2) * (clE 3 0 1 * clE 3 0 2)) *
            (clE 3 0 2 * clE 3 0 0)) := by simp only [mul_neg, mul_assoc]
      _ = clE 3 0 2 * clE 3 0 0 := by rw [hk1, neg_mul, one_mul, neg_neg]
  have hk21 : (clE 3 0 2 * clE 3 0 0) * (clE 3 0 1 * clE 3 0 2) = clE 3 0 0 * clE 3 0 1 := by
    calc (clE 3 0 2 * clE 3 0 0) * (clE 3 0 1 * clE 3 0 2)
        = (clE 3 0 2 * clE 3 0 0) *
            (-((clE 3 0 2 * clE 3 0 0) * (clE 3 0 0 * clE 3 0 1))) := by rw [hk23, neg_neg]
      _ = -(((clE 3 0 2 * clE 3 0 0) * (clE 3 0 2 * clE 3 0 0)) *
            (clE 3 0 0 * clE 3 0 1)) := by simp only [mul_neg, mul_assoc]
      _ = clE 3 0 0 * clE 3 0 1 := by rw [hk2, neg_mul, one_mul, neg_neg]
  have hk32 : (clE 3 0 0 * clE 3 0 1) * (clE 3 0 2 * clE 3 0 0) = clE 3 0 1 * clE 3 0 2 := by
    calc (clE 3 0 0 * clE 3 0 1) * (clE 3 0 2 * clE 3 0 0)
        = (clE 3 0 0 * clE 3 0 1) *
            (-((clE 3 0 0 * clE 3 0 1) * (clE 3 0 1 * clE 3 0 2))) := by rw [hk31, neg_neg]
      _ = -(((clE 3 0 0 * clE 3 0 1) * (clE 3 0 0 * clE 3 0 1)) *
            (clE 3 0 1 * clE 3 0 2)) := by simp only [mul_neg, mul_assoc]
      _ = clE 3 0 1 * clE 3 0 2 := by rw [hk3, neg_mul, one_mul, neg_neg]
  rcases hx with ⟨l, hl, rfl⟩
  induction l with
  | nil => exact ⟨1, 0, 0, 0, by norm_num, by simp [prodPairs]⟩
  | cons uv rest ih =>
    rcases uv with ⟨u, v⟩
    have huv := hl (u, v) List.mem_cons_self
    rcases ih (fun p hp => hl p (List.mem_cons_of_mem _ hp)) with ⟨c0, c1, c2, c3, hc, hprod⟩
    have hu : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by
      rcases huv.1 with h | h <;> rw [sigForm_30] at h <;> nlinarith
    have hv : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 := by
      rcases huv.2 with h | h <;> rw [sigForm_30] at h <;> nlinarith
    let a0 := u 0 * v 0 + u 1 * v 1 + u 2 * v 2
    let a1 := u 1 * v 2 - u 2 * v 1
    let a2 := u 2 * v 0 - u 0 * v 2
    let a3 := u 0 * v 1 - u 1 * v 0
    have hpair : CliffordAlgebra.ι (sigForm 3 0) u * CliffordAlgebra.ι (sigForm 3 0) v =
        a0 • (1 : CliffordAlgebra (sigForm 3 0)) + a1 • (clE 3 0 1 * clE 3 0 2) +
        a2 • (clE 3 0 2 * clE 3 0 0) + a3 • (clE 3 0 0 * clE 3 0 1) := by
      rw [ι_decomp_30 u, ι_decomp_30 v]
      simp only [add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
        clE30_sq, h10, h21, h02, smul_neg]
      dsimp only [a0, a1, a2, a3]; module
    refine ⟨a0 * c0 - a1 * c1 - a2 * c2 - a3 * c3,
            a0 * c1 + a1 * c0 - a2 * c3 + a3 * c2,
            a0 * c2 + a1 * c3 + a2 * c0 - a3 * c1,
            a0 * c3 - a1 * c2 + a2 * c1 + a3 * c0, ?_, ?_⟩
    · calc (a0 * c0 - a1 * c1 - a2 * c2 - a3 * c3) ^ 2 +
            (a0 * c1 + a1 * c0 - a2 * c3 + a3 * c2) ^ 2 +
            (a0 * c2 + a1 * c3 + a2 * c0 - a3 * c1) ^ 2 +
            (a0 * c3 - a1 * c2 + a2 * c1 + a3 * c0) ^ 2
          = (a0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2) * (c0 ^ 2 + c1 ^ 2 + c2 ^ 2 + c3 ^ 2) := by ring
        _ = (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) *
            (c0 ^ 2 + c1 ^ 2 + c2 ^ 2 + c3 ^ 2) := by dsimp only [a0, a1, a2, a3]; ring
        _ = 1 := by rw [hu, hv, hc]; norm_num
    · simp only [prodPairs, hpair, hprod, add_mul, mul_add, Algebra.smul_mul_assoc,
        Algebra.mul_smul_comm, one_mul, mul_one,
        hk1, hk2, hk3, hk12, hk21, hk23, hk32, hk31, hk13, smul_neg]
      module

private lemma spin03_form {x : CliffordAlgebra (sigForm 0 3)} (hx : IsSpin 0 3 x) :
    ∃ q0 q1 q2 q3 : ℝ, q0 ^ 2 + q1 ^ 2 + q2 ^ 2 + q3 ^ 2 = 1 ∧
      x = q0 • (1 : CliffordAlgebra (sigForm 0 3)) +
          q1 • (clE 0 3 1 * clE 0 3 2) +
          q2 • (clE 0 3 2 * clE 0 3 0) +
          q3 • (clE 0 3 0 * clE 0 3 1) := by
  have h10 := clE_swap 0 3 fin3_0_ne_1
  have h21 := clE_swap 0 3 fin3_1_ne_2
  have h02 := clE_swap 0 3 fin3_2_ne_0
  have hk1 : (clE 0 3 1 * clE 0 3 2) * (clE 0 3 1 * clE 0 3 2) = -1 := by
    rw [clE_pair_sq fin3_1_ne_2 (clE03_sq 1) (clE03_sq 2) (by simp)]; simp
  have hk2 : (clE 0 3 2 * clE 0 3 0) * (clE 0 3 2 * clE 0 3 0) = -1 := by
    rw [clE_pair_sq fin3_2_ne_0 (clE03_sq 2) (clE03_sq 0) (by simp)]; simp
  have hk3 : (clE 0 3 0 * clE 0 3 1) * (clE 0 3 0 * clE 0 3 1) = -1 := by
    rw [clE_pair_sq fin3_0_ne_1 (clE03_sq 0) (clE03_sq 1) (by simp)]; simp
  have hk12 : (clE 0 3 1 * clE 0 3 2) * (clE 0 3 2 * clE 0 3 0) = clE 0 3 0 * clE 0 3 1 := by
    rw [mul_assoc (clE 0 3 1), ← mul_assoc (clE 0 3 2), clE03_sq 2, neg_mul, one_mul,
      mul_neg, h10, neg_neg]
  have hk23 : (clE 0 3 2 * clE 0 3 0) * (clE 0 3 0 * clE 0 3 1) = clE 0 3 1 * clE 0 3 2 := by
    rw [mul_assoc (clE 0 3 2), ← mul_assoc (clE 0 3 0), clE03_sq 0, neg_mul, one_mul,
      mul_neg, h21, neg_neg]
  have hk31 : (clE 0 3 0 * clE 0 3 1) * (clE 0 3 1 * clE 0 3 2) = clE 0 3 2 * clE 0 3 0 := by
    rw [mul_assoc (clE 0 3 0), ← mul_assoc (clE 0 3 1), clE03_sq 1, neg_mul, one_mul,
      mul_neg, h02, neg_neg]
  have hk21 : (clE 0 3 2 * clE 0 3 0) * (clE 0 3 1 * clE 0 3 2) = -(clE 0 3 0 * clE 0 3 1) := by
    rw [← hk23, ← mul_assoc, hk2, neg_mul, one_mul]
  have hk32 : (clE 0 3 0 * clE 0 3 1) * (clE 0 3 2 * clE 0 3 0) = -(clE 0 3 1 * clE 0 3 2) := by
    rw [← hk31, ← mul_assoc, hk3, neg_mul, one_mul]
  have hk13 : (clE 0 3 1 * clE 0 3 2) * (clE 0 3 0 * clE 0 3 1) = -(clE 0 3 2 * clE 0 3 0) := by
    rw [← hk12, ← mul_assoc, hk1, neg_mul, one_mul]
  rcases hx with ⟨l, hl, rfl⟩
  induction l with
  | nil => exact ⟨1, 0, 0, 0, by norm_num, by simp [prodPairs]⟩
  | cons uv rest ih =>
    rcases uv with ⟨u, v⟩
    have huv := hl (u, v) List.mem_cons_self
    rcases ih (fun p hp => hl p (List.mem_cons_of_mem _ hp)) with ⟨c0, c1, c2, c3, hc, hprod⟩
    have hu : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by
      rcases huv.1 with h | h <;> rw [sigForm_03] at h <;> nlinarith
    have hv : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 := by
      rcases huv.2 with h | h <;> rw [sigForm_03] at h <;> nlinarith
    let a0 := -(u 0 * v 0 + u 1 * v 1 + u 2 * v 2)
    let a1 := u 1 * v 2 - u 2 * v 1
    let a2 := u 2 * v 0 - u 0 * v 2
    let a3 := u 0 * v 1 - u 1 * v 0
    have hpair : CliffordAlgebra.ι (sigForm 0 3) u * CliffordAlgebra.ι (sigForm 0 3) v =
        a0 • (1 : CliffordAlgebra (sigForm 0 3)) + a1 • (clE 0 3 1 * clE 0 3 2) +
        a2 • (clE 0 3 2 * clE 0 3 0) + a3 • (clE 0 3 0 * clE 0 3 1) := by
      rw [ι_decomp_03 u, ι_decomp_03 v]
      simp only [add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
        clE03_sq, h10, h21, h02, smul_neg]
      dsimp only [a0, a1, a2, a3]; module
    refine ⟨a0 * c0 - a1 * c1 - a2 * c2 - a3 * c3,
            a0 * c1 + a1 * c0 + a2 * c3 - a3 * c2,
            a0 * c2 - a1 * c3 + a2 * c0 + a3 * c1,
            a0 * c3 + a1 * c2 - a2 * c1 + a3 * c0, ?_, ?_⟩
    · calc (a0 * c0 - a1 * c1 - a2 * c2 - a3 * c3) ^ 2 +
            (a0 * c1 + a1 * c0 + a2 * c3 - a3 * c2) ^ 2 +
            (a0 * c2 - a1 * c3 + a2 * c0 + a3 * c1) ^ 2 +
            (a0 * c3 + a1 * c2 - a2 * c1 + a3 * c0) ^ 2
          = (a0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2) * (c0 ^ 2 + c1 ^ 2 + c2 ^ 2 + c3 ^ 2) := by ring
        _ = (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) *
            (c0 ^ 2 + c1 ^ 2 + c2 ^ 2 + c3 ^ 2) := by dsimp only [a0, a1, a2, a3]; ring
        _ = 1 := by rw [hu, hv, hc]; norm_num
    · simp only [prodPairs, hpair, hprod, add_mul, mul_add, Algebra.smul_mul_assoc,
        Algebra.mul_smul_comm, one_mul, mul_one,
        hk1, hk2, hk3, hk12, hk21, hk23, hk32, hk31, hk13, smul_neg]
      module

private lemma spin11_form {x : CliffordAlgebra (sigForm 1 1)} (hx : IsSpin 1 1 x) :
    ∃ a b : ℝ, (a ^ 2 - b ^ 2 = 1 ∨ a ^ 2 - b ^ 2 = -1) ∧
      x = a • (1 : CliffordAlgebra (sigForm 1 1)) + b • (clE 1 1 0 * clE 1 1 1) := by
  have hsw := clE_swap 1 1 fin2_0_ne_1
  have hH2 : (clE 1 1 0 * clE 1 1 1) * (clE 1 1 0 * clE 1 1 1) = 1 := by
    rw [clE_pair_sq fin2_0_ne_1 clE11_0_sq clE11_1_sq (by simp)]; simp
  rcases hx with ⟨l, hl, rfl⟩
  induction l with
  | nil => exact ⟨1, 0, Or.inl (by norm_num), by simp [prodPairs]⟩
  | cons uv rest ih =>
    rcases uv with ⟨u, v⟩
    have huv := hl (u, v) List.mem_cons_self
    rcases ih (fun p hp => hl p (List.mem_cons_of_mem _ hp)) with ⟨c, d, hcd, hprod⟩
    let a := u 0 * v 0 - u 1 * v 1
    let b := u 0 * v 1 - u 1 * v 0
    have hab : a ^ 2 - b ^ 2 = (u 0 ^ 2 - u 1 ^ 2) * (v 0 ^ 2 - v 1 ^ 2) := by
      dsimp only [a, b]; ring
    have hab1 : a ^ 2 - b ^ 2 = 1 ∨ a ^ 2 - b ^ 2 = -1 := by
      rcases huv.1 with hu | hu <;> rcases huv.2 with hv | hv <;>
        rw [sigForm_11] at hu hv <;> [left; right; right; left] <;> nlinarith
    have hpair : CliffordAlgebra.ι (sigForm 1 1) u * CliffordAlgebra.ι (sigForm 1 1) v =
        a • (1 : CliffordAlgebra (sigForm 1 1)) + b • (clE 1 1 0 * clE 1 1 1) := by
      rw [ι_decomp_11 u, ι_decomp_11 v]
      simp only [add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
        clE11_0_sq, clE11_1_sq, hsw, smul_neg]
      dsimp only [a, b]; module
    refine ⟨a * c + b * d, a * d + b * c, ?_, ?_⟩
    · have hmul : (a * c + b * d) ^ 2 - (a * d + b * c) ^ 2 =
          (a ^ 2 - b ^ 2) * (c ^ 2 - d ^ 2) := by ring
      rcases hab1 with h1 | h1 <;> rcases hcd with h2 | h2 <;>
        [left; right; right; left] <;> nlinarith
    · simp only [prodPairs, hpair, hprod, add_mul, mul_add, Algebra.smul_mul_assoc,
        Algebra.mul_smul_comm, one_mul, mul_one, hH2]
      module

/-! ### Explicit Clifford algebra representations (Part 1) -/

private noncomputable def rep20R :
    CliffordAlgebra (sigForm 2 0) →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
  CliffordAlgebra.lift (sigForm 2 0)
    ⟨{ toFun := fun v => !![v 0, v 1; v 1, -v 0]
       map_add' := fun u v => by ext i j; fin_cases i <;> fin_cases j <;> simp; ring
       map_smul' := fun r v => by ext i j; fin_cases i <;> fin_cases j <;> simp },
     fun v => by
       rw [sigForm_20]
       ext i j; fin_cases i <;> fin_cases j <;>
         simp [Matrix.mul_apply, Algebra.algebraMap_eq_smul_one] <;> ring⟩

private noncomputable def matRtoC : Matrix (Fin 2) (Fin 2) ℝ →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun A := A.map Complex.ofReal
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_mul' A B := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  map_zero' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_add' A B := by ext i j; fin_cases i <;> fin_cases j <;> simp
  commutes' r := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Algebra.algebraMap_eq_smul_one, Complex.real_smul]

private noncomputable def rep20C :
    CliffordAlgebra (sigForm 2 0) →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  matRtoC.comp rep20R

private noncomputable def rep02C :
    CliffordAlgebra (sigForm 0 2) →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  CliffordAlgebra.lift (sigForm 0 2)
    ⟨{ toFun := fun v =>
         !![(v 0 : ℂ) * Complex.I, (v 1 : ℂ) * Complex.I;
            (v 1 : ℂ) * Complex.I, -(v 0 : ℂ) * Complex.I]
       map_add' := fun u v => by ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
       map_smul' := fun r v => by
         ext i j; fin_cases i <;> fin_cases j <;> simp [Complex.real_smul] <;> ring },
     fun v => by
       rw [sigForm_02]
       ext i j; fin_cases i <;> fin_cases j <;>
         simp [Matrix.mul_apply, Algebra.algebraMap_eq_smul_one, Complex.real_smul] <;>
         ring_nf <;> simp [Complex.I_sq] <;> ring⟩

private noncomputable def rep30C :
    CliffordAlgebra (sigForm 3 0) →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  CliffordAlgebra.lift (sigForm 3 0)
    ⟨{ toFun := fun v =>
         !![(v 2 : ℂ), (v 0 : ℂ) - (v 1 : ℂ) * Complex.I;
            (v 0 : ℂ) + (v 1 : ℂ) * Complex.I, -(v 2 : ℂ)]
       map_add' := fun u v => by ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
       map_smul' := fun r v => by
         ext i j; fin_cases i <;> fin_cases j <;> simp [Complex.real_smul] <;> ring },
     fun v => by
       rw [sigForm_30]
       ext i j; fin_cases i <;> fin_cases j <;>
         simp [Matrix.mul_apply, Algebra.algebraMap_eq_smul_one, Complex.real_smul] <;>
         ring_nf <;> simp [Complex.I_sq]⟩

private noncomputable def rep03C :
    CliffordAlgebra (sigForm 0 3) →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  CliffordAlgebra.lift (sigForm 0 3)
    ⟨{ toFun := fun v =>
         !![(v 2 : ℂ) * Complex.I, (v 0 : ℂ) * Complex.I + (v 1 : ℂ);
            (v 0 : ℂ) * Complex.I - (v 1 : ℂ), -(v 2 : ℂ) * Complex.I]
       map_add' := fun u v => by ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
       map_smul' := fun r v => by
         ext i j; fin_cases i <;> fin_cases j <;> simp [Complex.real_smul] <;> ring },
     fun v => by
       rw [sigForm_03]
       ext i j; fin_cases i <;> fin_cases j <;>
         simp [Matrix.mul_apply, Algebra.algebraMap_eq_smul_one, Complex.real_smul] <;>
         ring_nf <;> simp [Complex.I_sq] <;> ring⟩

private noncomputable def rep11R :
    CliffordAlgebra (sigForm 1 1) →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
  CliffordAlgebra.lift (sigForm 1 1)
    ⟨{ toFun := fun v => !![0, v 0 + v 1; v 0 - v 1, 0]
       map_add' := fun u v => by ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
       map_smul' := fun r v => by ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring },
     fun v => by
       rw [sigForm_11]
       ext i j; fin_cases i <;> fin_cases j <;>
         simp [Matrix.mul_apply, Algebra.algebraMap_eq_smul_one] <;> ring⟩

private noncomputable def rep11C :
    CliffordAlgebra (sigForm 1 1) →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  matRtoC.comp rep11R

private noncomputable def rep21R :
    CliffordAlgebra (sigForm 2 1) →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
  CliffordAlgebra.lift (sigForm 2 1)
    ⟨{ toFun := fun v => !![v 0, v 1 + v 2; v 1 - v 2, -v 0]
       map_add' := fun u v => by ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
       map_smul' := fun r v => by ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring },
     fun v => by
       rw [sigForm_21]
       ext i j; fin_cases i <;> fin_cases j <;>
         simp [Matrix.mul_apply, Algebra.algebraMap_eq_smul_one] <;> ring⟩

private noncomputable def rep21C :
    CliffordAlgebra (sigForm 2 1) →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  matRtoC.comp rep21R

private noncomputable def rep12C :
    CliffordAlgebra (sigForm 1 2) →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  CliffordAlgebra.lift (sigForm 1 2)
    ⟨{ toFun := fun v =>
         !![(v 2 : ℂ) * Complex.I, (v 0 : ℂ) + (v 1 : ℂ);
            (v 0 : ℂ) - (v 1 : ℂ), -(v 2 : ℂ) * Complex.I]
       map_add' := fun u v => by ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
       map_smul' := fun r v => by
         ext i j; fin_cases i <;> fin_cases j <;> simp [Complex.real_smul] <;> ring },
     fun v => by
       rw [sigForm_12]
       ext i j; fin_cases i <;> fin_cases j <;>
         simp [Matrix.mul_apply, Algebra.algebraMap_eq_smul_one, Complex.real_smul] <;>
         ring_nf <;> simp [Complex.I_sq]; ring⟩

private lemma spin11_plus_form {x : CliffordAlgebra (sigForm 1 1)} (hx : IsSpinPlus 1 1 x) :
    ∃ a b : ℝ, a ^ 2 - b ^ 2 = 1 ∧
      x = a • (1 : CliffordAlgebra (sigForm 1 1)) + b • (clE 1 1 0 * clE 1 1 1) := by
  rcases spin11_form hx.1 with ⟨a, b, hab, rfl⟩
  refine ⟨a, b, ?_, rfl⟩
  rcases hab with h | h
  · exact h
  · exfalso
    have hsw := clE_swap 1 1 fin2_0_ne_1
    have hH2 : (clE 1 1 0 * clE 1 1 1) * (clE 1 1 0 * clE 1 1 1) = 1 := by
      rw [clE_pair_sq fin2_0_ne_1 clE11_0_sq clE11_1_sq (by simp)]; simp
    have hrev : CliffordAlgebra.reverse
        (a • (1 : CliffordAlgebra (sigForm 1 1)) + b • (clE 1 1 0 * clE 1 1 1)) =
        a • 1 - b • (clE 1 1 0 * clE 1 1 1) := by
      simp only [map_add, map_smul, CliffordAlgebra.reverse.map_one,
        CliffordAlgebra.reverse.map_mul, clE, CliffordAlgebra.reverse_ι]
      change a • 1 + b • (clE 1 1 1 * clE 1 1 0) = _
      rw [hsw, smul_neg]
      change a • 1 + -(b • (clE 1 1 0 * clE 1 1 1)) =
        a • 1 - b • (clE 1 1 0 * clE 1 1 1)
      rw [sub_eq_add_neg]
    have hprod : (a • (1 : CliffordAlgebra (sigForm 1 1)) + b • (clE 1 1 0 * clE 1 1 1)) *
        CliffordAlgebra.reverse
          (a • (1 : CliffordAlgebra (sigForm 1 1)) + b • (clE 1 1 0 * clE 1 1 1)) =
        (a ^ 2 - b ^ 2) • 1 := by
      rw [hrev]
      simp only [sub_eq_add_neg, add_mul, mul_add, mul_neg,
        Algebra.smul_mul_assoc, Algebra.mul_smul_comm, one_mul, mul_one, hH2]
      module
    have h1 := hx.2
    rw [hprod, h, neg_one_smul] at h1
    have h2 := congrArg (fun z => (rep11R z) 0 0) h1
    simp at h2
    linarith

/-! ### 2×2 linear algebra helpers -/

private lemma fin2_basis_of_linIndep {K : Type} [Field K] {v1 v2 : Fin 2 → K}
    (hli : ∀ c1 c2 : K, c1 • v1 + c2 • v2 = 0 → c1 = 0 ∧ c2 = 0) :
    ∃ (c1 c2 : (Fin 2 → K) →ₗ[K] K),
      (∀ w, w = c1 w • v1 + c2 w • v2) ∧
      c1 v1 = 1 ∧ c2 v1 = 0 ∧ c1 v2 = 0 ∧ c2 v2 = 1 := by
  let d : K := v1 0 * v2 1 - v2 0 * v1 1
  have hdet : d ≠ 0 := by
    intro hd
    by_cases hv : v1 0 = 0 ∧ v1 1 = 0
    · have := hli 1 0 (by ext i; fin_cases i <;> simp [hv.1, hv.2])
      exact one_ne_zero this.1
    · by_cases h0 : v1 0 ≠ 0
      · have heq := hli (-v2 0) (v1 0) (by
          ext i; fin_cases i
          · simp; ring
          · simp; dsimp only [d] at hd; linear_combination hd)
        exact h0 heq.2
      · push Not at h0
        have h1 : v1 1 ≠ 0 := fun hz => hv ⟨h0, hz⟩
        have heq := hli (-v2 1) (v1 1) (by
          ext i; fin_cases i
          · dsimp only [d] at hd; rw [h0, zero_mul, zero_sub, neg_eq_zero] at hd
            have hv20 : v2 0 = 0 := (mul_eq_zero.mp hd).resolve_right h1
            change (-v2 1) * v1 0 + v1 1 * v2 0 = 0
            rw [h0, hv20]; ring
          · simp; ring)
        exact h1 heq.2
  let c1 : (Fin 2 → K) →ₗ[K] K :=
    { toFun := fun w => (v2 1 * w 0 - v2 0 * w 1) / d
      map_add' := fun u w => by simp; ring
      map_smul' := fun r w => by simp; ring }
  let c2 : (Fin 2 → K) →ₗ[K] K :=
    { toFun := fun w => (-v1 1 * w 0 + v1 0 * w 1) / d
      map_add' := fun u w => by simp; ring
      map_smul' := fun r w => by simp; ring }
  refine ⟨c1, c2, ?_, ?_, ?_, ?_, ?_⟩
  · intro w; ext i; fin_cases i
    · change w 0 = (v2 1 * w 0 - v2 0 * w 1) / d * v1 0 + (-v1 1 * w 0 + v1 0 * w 1) / d * v2 0
      field_simp [hdet]; dsimp only [d]; ring
    · change w 1 = (v2 1 * w 0 - v2 0 * w 1) / d * v1 1 + (-v1 1 * w 0 + v1 0 * w 1) / d * v2 1
      field_simp [hdet]; dsimp only [d]; ring
  · simp only [c1, LinearMap.coe_mk, AddHom.coe_mk]; field_simp [hdet]; dsimp only [d]; ring
  · simp only [c2, LinearMap.coe_mk, AddHom.coe_mk]; ring
  · simp only [c1, LinearMap.coe_mk, AddHom.coe_mk]; ring
  · simp only [c2, LinearMap.coe_mk, AddHom.coe_mk]; field_simp [hdet]; dsimp only [d]; ring

private lemma exists_eigen_I {A J : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A * A = 1 ∨ A * A = -1) (hJ : J * J = -1) (hAJ : A * J = -(J * A)) :
    ∃ v1 : Fin 2 → ℂ, v1 ≠ 0 ∧ J.mulVec v1 = Complex.I • v1 ∧
      J.mulVec (A.mulVec v1) = (-Complex.I) • (A.mulVec v1) ∧
      (∀ c1 c2 : ℂ, c1 • v1 + c2 • A.mulVec v1 = 0 → c1 = 0 ∧ c2 = 0) := by
  have hne : J + Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≠ 0 := by
    intro hz
    have hJe : J = -(Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := eq_neg_of_add_eq_zero_left hz
    rw [hJe] at hAJ
    have h2 : (2 * Complex.I) • A = 0 := by
      have : A * (-(Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ))) +
          (-(Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ))) * A = 0 := by
        rw [hAJ]; simp
      simp only [mul_neg, neg_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
        mul_one, one_mul] at this
      have h3 : -(Complex.I • A + Complex.I • A) = 0 := by rwa [neg_add]
      rw [neg_eq_zero, ← add_smul, show Complex.I + Complex.I = 2 * Complex.I by ring] at h3
      exact h3
    have hA0 : A = 0 :=
      (smul_eq_zero.mp h2).resolve_left (mul_ne_zero (by norm_num) Complex.I_ne_zero)
    rcases hA with h | h <;> rw [hA0, mul_zero] at h
    · exact zero_ne_one h
    · exact zero_ne_one (neg_eq_zero.mp h.symm).symm
  have hw : ∃ w : Fin 2 → ℂ, (J + Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)).mulVec w ≠ 0 := by
    by_contra hall; push Not at hall; apply hne; ext i j
    have := congrFun (hall (Pi.single j 1)) i
    simpa [Matrix.mulVec_single] using this
  rcases hw with ⟨w, hwne⟩
  let v1 := (J + Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)).mulVec w
  have hv1 : J.mulVec v1 = Complex.I • v1 := by
    have hsub : (J - Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)).mulVec v1 = 0 := by
      dsimp only [v1]; rw [Matrix.mulVec_mulVec]
      have hfac : (J - Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
          (J + Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 0 := by
        rw [sub_mul, mul_add, mul_add, hJ, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
          mul_smul_comm, one_mul, mul_one, one_mul, smul_smul, Complex.I_mul_I, neg_one_smul]
        abel
      rw [hfac, Matrix.zero_mulVec]
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hsub
    exact hsub
  have hv2 : J.mulVec (A.mulVec v1) = (-Complex.I) • (A.mulVec v1) := by
    rw [Matrix.mulVec_mulVec, show J * A = -(A * J) by rw [hAJ, neg_neg],
      Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, hv1, Matrix.mulVec_smul, neg_smul]
  have hAv1 : A.mulVec v1 ≠ 0 := by
    intro hz; have := congrArg A.mulVec hz
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_zero] at this
    rcases hA with h | h <;> rw [h] at this
    · rw [Matrix.one_mulVec] at this; exact hwne this
    · rw [Matrix.neg_mulVec, Matrix.one_mulVec, neg_eq_zero] at this; exact hwne this
  refine ⟨v1, hwne, hv1, hv2, ?_⟩
  intro c1 c2 hlin
  have hJlin := congrArg J.mulVec hlin
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hv1, hv2,
    Matrix.mulVec_zero, smul_smul, smul_smul] at hJlin
  have h1 : (2 * Complex.I * c1) • v1 = 0 := by
    have := congrArg₂ (· + ·) hJlin (congrArg (Complex.I • ·) hlin)
    simp only [smul_add, smul_smul, add_zero, smul_zero] at this
    convert this using 1; module
  have hc1 : c1 = 0 :=
    (mul_eq_zero.mp ((smul_eq_zero.mp h1).resolve_right hwne)).resolve_left
      (mul_ne_zero (by norm_num) Complex.I_ne_zero)
  rw [hc1, zero_smul, zero_add] at hlin
  exact ⟨hc1, (smul_eq_zero.mp hlin).resolve_right hAv1⟩

private lemma exists_eigen_pm1 {K : Type} [RCLike K] {A H : Matrix (Fin 2) (Fin 2) K}
    (hA : A * A = 1) (hH : H * H = 1) (hAH : A * H = -(H * A)) :
    ∃ v1 : Fin 2 → K, v1 ≠ 0 ∧ H.mulVec v1 = v1 ∧
      H.mulVec (A.mulVec v1) = -(A.mulVec v1) ∧
      (∀ c1 c2 : K, c1 • v1 + c2 • A.mulVec v1 = 0 → c1 = 0 ∧ c2 = 0) := by
  have htwo : (2 : K) ≠ 0 := by norm_num
  have hne : H + (1 : Matrix (Fin 2) (Fin 2) K) ≠ 0 := by
    intro hz
    have hHe : H = -1 := eq_neg_of_add_eq_zero_left hz
    rw [hHe] at hAH
    simp only [mul_neg, neg_mul, mul_one, one_mul, neg_neg] at hAH
    have h2 : (2 : K) • A = 0 := by
      rw [two_smul]
      exact add_eq_zero_iff_eq_neg.mpr hAH.symm
    have hA0 : A = 0 := (smul_eq_zero.mp h2).resolve_left htwo
    rw [hA0, mul_zero] at hA
    exact zero_ne_one hA
  have hw : ∃ w : Fin 2 → K, (H + (1 : Matrix (Fin 2) (Fin 2) K)).mulVec w ≠ 0 := by
    by_contra hall; push Not at hall; apply hne; ext i j
    have := congrFun (hall (Pi.single j 1)) i
    simpa [Matrix.mulVec_single] using this
  rcases hw with ⟨w, hwne⟩
  let v1 := (H + (1 : Matrix (Fin 2) (Fin 2) K)).mulVec w
  have hv1 : H.mulVec v1 = v1 := by
    have hsub : (H - (1 : Matrix (Fin 2) (Fin 2) K)).mulVec v1 = 0 := by
      dsimp only [v1]; rw [Matrix.mulVec_mulVec]
      have hfac : (H - 1) * (H + 1) = (0 : Matrix (Fin 2) (Fin 2) K) := by
        simp only [sub_mul, mul_add, mul_one, one_mul, hH]; abel
      rw [hfac, Matrix.zero_mulVec]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hsub
    exact hsub
  have hv2 : H.mulVec (A.mulVec v1) = -(A.mulVec v1) := by
    rw [Matrix.mulVec_mulVec, show H * A = -(A * H) by rw [hAH, neg_neg],
      Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, hv1]
  have hAv1 : A.mulVec v1 ≠ 0 := by
    intro hz; have := congrArg A.mulVec hz
    rw [Matrix.mulVec_mulVec, hA, Matrix.one_mulVec, Matrix.mulVec_zero] at this
    exact hwne this
  refine ⟨v1, hwne, hv1, hv2, ?_⟩
  intro c1 c2 hlin
  have hHlin := congrArg H.mulVec hlin
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hv1, hv2,
    Matrix.mulVec_zero, smul_neg] at hHlin
  have h1 : (2 * c1) • v1 = 0 := by
    have := congrArg₂ (· + ·) hHlin hlin
    simp only [add_zero] at this
    convert this using 1; module
  have hc1 : c1 = 0 :=
    (mul_eq_zero.mp ((smul_eq_zero.mp h1).resolve_right hwne)).resolve_left htwo
  rw [hc1, zero_smul, zero_add] at hlin
  exact ⟨hc1, (smul_eq_zero.mp hlin).resolve_right hAv1⟩

private def fixSub {K : Type} [RCLike K] (M : Matrix (Fin 2) (Fin 2) K) :
    Submodule K (Fin 2 → K) where
  carrier := { v | M.mulVec v = v }
  zero_mem' := Matrix.mulVec_zero M
  add_mem' := fun hu hv => by change M.mulVec (_ + _) = _; rw [Matrix.mulVec_add, hu, hv]
  smul_mem' := fun r _ hv => by change M.mulVec (r • _) = _; rw [Matrix.mulVec_smul, hv]

private def kerSub {K : Type} [RCLike K] (M : Matrix (Fin 2) (Fin 2) K) :
    Submodule K (Fin 2 → K) where
  carrier := { v | M.mulVec v = 0 }
  zero_mem' := Matrix.mulVec_zero M
  add_mem' := fun hu hv => by change M.mulVec (_ + _) = _; rw [Matrix.mulVec_add, hu, hv, add_zero]
  smul_mem' := fun r _ hv => by
    change M.mulVec (r • _) = _; rw [Matrix.mulVec_smul, hv, smul_zero]

private lemma finrank_fixSub_eigen_pm1 {K : Type} [RCLike K] {A H : Matrix (Fin 2) (Fin 2) K}
    (hA : A * A = 1) (hH : H * H = 1) (hAH : A * H = -(H * A)) :
    Module.finrank K (fixSub H) = 1 := by
  rcases exists_eigen_pm1 hA hH hAH with ⟨v1, _, hv1, hv2, hli⟩
  rcases fin2_basis_of_linIndep hli with ⟨c1, c2, hdecomp, hc11, _, _, _⟩
  let e : fixSub H ≃ₗ[K] K :=
    { toFun := fun v => c1 v.val
      map_add' := fun u v => c1.map_add u.val v.val
      map_smul' := fun r v => c1.map_smul r v.val
      invFun := fun r => ⟨r • v1, by
        change H.mulVec (r • v1) = r • v1; rw [Matrix.mulVec_smul, hv1]⟩
      left_inv := fun v => by
        apply Subtype.ext
        have hd := hdecomp v.val
        have hHv : H.mulVec v.val = c1 v.val • v1 - c2 v.val • A.mulVec v1 := by
          conv_lhs => rw [hd]
          rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hv1, hv2, smul_neg,
            sub_eq_add_neg]
        have hdiff : (0 : K) • v1 + (2 * c2 v.val) • A.mulVec v1 = 0 := by
          have : v.val - H.mulVec v.val = 0 := sub_eq_zero.mpr v.property.symm
          conv_lhs at this => rhs; rw [hHv]
          conv_lhs at this => lhs; rw [hd]
          convert this using 1; module
        have hc20 : c2 v.val = 0 :=
          (mul_eq_zero.mp (hli 0 (2 * c2 v.val) hdiff).2).resolve_left (by norm_num)
        rw [hd, hc20, zero_smul, add_zero]
      right_inv := fun r => by simp [hc11] }
  rw [LinearEquiv.finrank_eq e, Module.finrank_self]

private lemma finrank_kerSub_nilp {K : Type} [RCLike K] {N : Matrix (Fin 2) (Fin 2) K}
    (hN2 : N * N = 0) (hN0 : N ≠ 0) :
    Module.finrank K (kerSub N) = 1 := by
  have hw : ∃ w : Fin 2 → K, N.mulVec w ≠ 0 := by
    by_contra hall; push Not at hall; apply hN0; ext i j
    have := congrFun (hall (Pi.single j 1)) i
    simpa [Matrix.mulVec_single] using this
  rcases hw with ⟨w, hwne⟩
  let u := N.mulVec w
  have hu : N.mulVec u = 0 := by dsimp only [u]; rw [Matrix.mulVec_mulVec, hN2, Matrix.zero_mulVec]
  have hli : ∀ a b : K, a • u + b • w = 0 → a = 0 ∧ b = 0 := by
    intro a b hab
    have hN := congrArg N.mulVec hab
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hu, smul_zero, zero_add,
      Matrix.mulVec_zero] at hN
    have hb : b = 0 := (smul_eq_zero.mp hN).resolve_right hwne
    rw [hb, zero_smul, add_zero] at hab
    exact ⟨(smul_eq_zero.mp hab).resolve_right hwne, hb⟩
  rcases fin2_basis_of_linIndep hli with ⟨c1, c2, hdecomp, hc11, _, _, _⟩
  let e : kerSub N ≃ₗ[K] K :=
    { toFun := fun v => c1 v.val
      map_add' := fun x y => c1.map_add x.val y.val
      map_smul' := fun r x => c1.map_smul r x.val
      invFun := fun r => ⟨r • u, by
        change N.mulVec (r • u) = 0; rw [Matrix.mulVec_smul, hu, smul_zero]⟩
      left_inv := fun v => by
        apply Subtype.ext
        have hd := hdecomp v.val
        have hNv : N.mulVec v.val = 0 := v.property
        conv_lhs at hNv => rw [hd]
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hu, smul_zero, zero_add]
          at hNv
        have hc20 : c2 v.val = 0 := (smul_eq_zero.mp hNv).resolve_right hwne
        rw [hd, hc20, zero_smul, add_zero]
      right_inv := fun r => by simp [hc11] }
  rw [LinearEquiv.finrank_eq e, Module.finrank_self]

/-! ### General FlatSpinStructure parallel spinor theory -/

private lemma parallel_locally_const {p q : ℕ} {K : Type} [RCLike K] {X : Type}
    [TopologicalSpace X]
    {ρ : CliffordAlgebra (sigForm p q) →ₐ[ℝ] Matrix (Fin 2) (Fin 2) K}
    {S : FlatSpinStructure p q X}
    {ψ : S.Idx → X → Fin 2 → K} (hψ : ψ ∈ parallelSpinors ρ S)
    (i : S.Idx) {x : X} (hx : x ∈ (S.chart i).source) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U ⊆ (S.chart i).source ∧ ∀ y ∈ U, ψ i y = ψ i x := by
  have hmem : S.chart i x ∈ (S.chart i).target := (S.chart i).map_source hx
  rcases Metric.isOpen_iff.mp (S.chart i).open_target (S.chart i x) hmem with ⟨r, hr, hball⟩
  let f : (Fin (p + q) → ℝ) → (Fin 2 → K) := fun u => ψ i ((S.chart i).symm u)
  have hf_diff : ∀ u ∈ Metric.ball (S.chart i x) r, HasFDerivAt f (0 : _ →L[ℝ] _) u := by
    intro u hu
    have hut : u ∈ (S.chart i).target := hball hu
    have hys : (S.chart i).symm u ∈ (S.chart i).source := (S.chart i).map_target hut
    have := hψ.2.1 i ((S.chart i).symm u) hys
    rwa [(S.chart i).right_inv hut] at this
  have hconst : ∀ u ∈ Metric.ball (S.chart i x) r, f u = f (S.chart i x) := by
    intro u hu
    exact Convex.is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) (convex_ball (S.chart i x) r)
      (fun z hz => (hf_diff z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (hf_diff z hz).hasFDerivWithinAt.fderivWithin
        (Metric.isOpen_ball.uniqueDiffWithinAt hz))
      hu (Metric.mem_ball_self hr)
  refine ⟨(S.chart i).source ∩ S.chart i ⁻¹' Metric.ball (S.chart i x) r,
    (S.chart i).continuousOn.isOpen_inter_preimage (S.chart i).open_source Metric.isOpen_ball,
    ⟨hx, Metric.mem_ball_self hr⟩, Set.inter_subset_left, ?_⟩
  intro y ⟨hys, hyb⟩
  have h1 := hconst (S.chart i y) hyb
  simp only [f, (S.chart i).left_inv hys, (S.chart i).left_inv hx] at h1
  exact h1

private lemma parallel_const_on_convex_chart {p q : ℕ} {K : Type} [RCLike K] {X : Type}
    [TopologicalSpace X]
    {ρ : CliffordAlgebra (sigForm p q) →ₐ[ℝ] Matrix (Fin 2) (Fin 2) K}
    {S : FlatSpinStructure p q X}
    {ψ : S.Idx → X → Fin 2 → K} (hψ : ψ ∈ parallelSpinors ρ S)
    (i : S.Idx) (hconv : Convex ℝ (S.chart i).target)
    {x y : X} (hx : x ∈ (S.chart i).source) (hy : y ∈ (S.chart i).source) :
    ψ i y = ψ i x := by
  let f : (Fin (p + q) → ℝ) → (Fin 2 → K) := fun u => ψ i ((S.chart i).symm u)
  have hf_diff : ∀ u ∈ (S.chart i).target, HasFDerivAt f (0 : _ →L[ℝ] _) u := by
    intro u hu
    have hys : (S.chart i).symm u ∈ (S.chart i).source := (S.chart i).map_target hu
    have := hψ.2.1 i ((S.chart i).symm u) hys
    rwa [(S.chart i).right_inv hu] at this
  have h := Convex.is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) hconv
    (fun z hz => (hf_diff z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (hf_diff z hz).hasFDerivWithinAt.fderivWithin
      ((S.chart i).open_target.uniqueDiffWithinAt hz))
    ((S.chart i).map_source hx) ((S.chart i).map_source hy)
  simp only [f, (S.chart i).left_inv hx, (S.chart i).left_inv hy] at h
  exact h.symm

private lemma hasFDerivAt_zero_of_locally_const {p q : ℕ} {K : Type} [RCLike K] {X : Type}
    [TopologicalSpace X]
    {S : FlatSpinStructure p q X}
    {ψ : S.Idx → X → Fin 2 → K} (i : S.Idx) {x : X} (hx : x ∈ (S.chart i).source)
    (hloc : ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U ⊆ (S.chart i).source ∧
      ∀ y ∈ U, ψ i y = ψ i x) :
    HasFDerivAt (fun u => ψ i ((S.chart i).symm u))
      (0 : (Fin (p + q) → ℝ) →L[ℝ] (Fin 2 → K)) (S.chart i x) := by
  rcases hloc with ⟨U, hUo, hxU, _, hUeq⟩
  have hVopen : IsOpen ((S.chart i).target ∩ (S.chart i).symm ⁻¹' U) :=
    (S.chart i).symm.continuousOn.isOpen_inter_preimage (S.chart i).open_target hUo
  have hxV : S.chart i x ∈ (S.chart i).target ∩ (S.chart i).symm ⁻¹' U :=
    ⟨(S.chart i).map_source hx, by simp [(S.chart i).left_inv hx, hxU]⟩
  have hev : (fun u => ψ i ((S.chart i).symm u)) =ᶠ[nhds (S.chart i x)] (fun _ => ψ i x) := by
    filter_upwards [hVopen.mem_nhds hxV] with u ⟨_, huU⟩
    exact hUeq ((S.chart i).symm u) huU
  exact (hasFDerivAt_const (ψ i x) (S.chart i x)).congr_of_eventuallyEq hev

private lemma parallel_zero_of_eval_zero {p q : ℕ} {K : Type} [RCLike K] {X : Type}
    [TopologicalSpace X] [ConnectedSpace X]
    {ρ : CliffordAlgebra (sigForm p q) →ₐ[ℝ] Matrix (Fin 2) (Fin 2) K}
    {S : FlatSpinStructure p q X}
    {ψ : S.Idx → X → Fin 2 → K} (hψ : ψ ∈ parallelSpinors ρ S)
    {i0 : S.Idx} {x0 : X} (hx0 : x0 ∈ (S.chart i0).source) (h0 : ψ i0 x0 = 0) :
    ψ = 0 := by
  let Z : Set X := { x | ∀ i, x ∈ (S.chart i).source → ψ i x = 0 }
  have hZ_iff : ∀ x i, x ∈ (S.chart i).source → (x ∈ Z ↔ ψ i x = 0) := by
    intro x i hi
    exact ⟨fun hx => hx i hi, fun hix j hj => by rw [hψ.2.2 i j x hi hj, hix, Matrix.mulVec_zero]⟩
  have hZ_open : IsOpen Z := by
    rw [isOpen_iff_forall_mem_open]
    intro x hx; rcases S.cover x with ⟨i, hi⟩
    rcases parallel_locally_const hψ i hi with ⟨U, hUo, hxU, hUs, hUeq⟩
    exact ⟨U, fun y hy => (hZ_iff y i (hUs hy)).mpr ((hUeq y hy).trans (hx i hi)), hUo, hxU⟩
  have hZ_closed : IsClosed Z := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro x hx; rcases S.cover x with ⟨i, hi⟩
    rcases parallel_locally_const hψ i hi with ⟨U, hUo, hxU, hUs, hUeq⟩
    exact ⟨U, fun y hy hyZ =>
      hx ((hZ_iff x i hi).mpr ((hUeq y hy).symm.trans (hyZ i (hUs hy)))), hUo, hxU⟩
  have hZ_ne : Z.Nonempty := ⟨x0, (hZ_iff x0 i0 hx0).mpr h0⟩
  have hZ_univ : Z = Set.univ :=
    (isClopen_iff.mp ⟨hZ_closed, hZ_open⟩).resolve_left hZ_ne.ne_empty
  funext i x
  by_cases hx : x ∈ (S.chart i).source
  · exact (hZ_univ ▸ Set.mem_univ x) i hx
  · exact hψ.1 i x hx

private lemma parallel_eval_inj_and_finite {p q : ℕ} {K : Type} [RCLike K] {X : Type}
    [TopologicalSpace X] [ConnectedSpace X]
    (ρ : CliffordAlgebra (sigForm p q) →ₐ[ℝ] Matrix (Fin 2) (Fin 2) K)
    (S : FlatSpinStructure p q X) :
    Module.Finite K (parallelSpinors ρ S) ∧
      Module.finrank K (parallelSpinors ρ S) ≤ 2 := by
  obtain ⟨x0⟩ := ‹ConnectedSpace X›.toNonempty
  rcases S.cover x0 with ⟨i0, hi0⟩
  let ev : parallelSpinors ρ S →ₗ[K] (Fin 2 → K) :=
    { toFun := fun ψ => ψ.val i0 x0
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective ev := by
    rw [injective_iff_map_eq_zero]
    intro ψ hψ
    exact Subtype.ext (parallel_zero_of_eval_zero ψ.property hi0 hψ)
  refine ⟨Module.Finite.of_injective ev hinj, ?_⟩
  calc Module.finrank K (parallelSpinors ρ S)
      ≤ Module.finrank K (Fin 2 → K) := LinearMap.finrank_le_finrank_of_injective hinj
    _ = 2 := by simp

private lemma finrank_zero_or_two_of_pair {K : Type} [RCLike K] {V : Type}
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    (hle : Module.finrank K V ≤ 2)
    (hpair : ∀ v : V, v ≠ 0 → ∃ w : V, ∀ a b : K, a • v + b • w = 0 → a = 0 ∧ b = 0) :
    Module.finrank K V = 0 ∨ Module.finrank K V = 2 := by
  by_cases h0 : ∀ v : V, v = 0
  · left
    let e0 : V ≃ₗ[K] PUnit.{1} :=
      { toFun := fun _ => PUnit.unit
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun _ => 0
        left_inv := fun x => (h0 x).symm
        right_inv := fun _ => rfl }
    rw [LinearEquiv.finrank_eq e0]; exact Module.finrank_zero_of_subsingleton
  · right
    push Not at h0
    rcases h0 with ⟨v, hv⟩
    rcases hpair v hv with ⟨w, hli⟩
    let f : (Fin 2 → K) →ₗ[K] V :=
      { toFun := fun c => c 0 • v + c 1 • w
        map_add' := fun c d => by simp; module
        map_smul' := fun r c => by simp; module }
    have hinj : Function.Injective f := by
      rw [injective_iff_map_eq_zero]
      intro c hc
      have := hli (c 0) (c 1) hc
      ext i; fin_cases i <;> [exact this.1; exact this.2]
    have hge : 2 ≤ Module.finrank K V := by
      have := LinearMap.finrank_le_finrank_of_injective (R := K) (M := Fin 2 → K) (M' := V) hinj
      simpa using this
    omega

private lemma finrank_zero_or_two_of_quat {p q : ℕ} {X : Type}
    [TopologicalSpace X] [ConnectedSpace X]
    (ρ : CliffordAlgebra (sigForm p q) →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℂ)
    (S : FlatSpinStructure p q X)
    (Q : (Fin 2 → ℂ) → (Fin 2 → ℂ))
    (hQ0 : Q 0 = 0)
    (hQcomm : ∀ g, IsSpin p q g → ∀ v, Q ((ρ g).mulVec v) = (ρ g).mulVec (Q v))
    (hQli : ∀ v : Fin 2 → ℂ, v ≠ 0 → ∀ a b : ℂ, a • v + b • Q v = 0 → a = 0 ∧ b = 0) :
    Module.finrank ℂ (parallelSpinors ρ S) = 0 ∨
      Module.finrank ℂ (parallelSpinors ρ S) = 2 := by
  have ⟨hfin, hle⟩ := parallel_eval_inj_and_finite ρ S
  let _ := hfin
  apply finrank_zero_or_two_of_pair hle
  intro ψ hψ
  let φ : S.Idx → X → Fin 2 → ℂ := fun i x => Q (ψ.val i x)
  have hφ : φ ∈ parallelSpinors ρ S := by
    refine ⟨fun i x hx => by simp [φ, ψ.property.1 i x hx, hQ0], ?_, ?_⟩
    · intro i x hx
      apply hasFDerivAt_zero_of_locally_const i hx
      rcases parallel_locally_const ψ.property i hx with ⟨U, hUo, hxU, hUs, hUeq⟩
      exact ⟨U, hUo, hxU, hUs, fun y hy => congrArg Q (hUeq y hy)⟩
    · intro i j x hi hj
      simp only [φ, ψ.property.2.2 i j x hi hj]
      exact hQcomm _ (S.spinCocycle_isSpin i j x hi hj) _
  refine ⟨⟨φ, hφ⟩, ?_⟩
  intro a b hab
  obtain ⟨x0⟩ := ‹ConnectedSpace X›.toNonempty
  rcases S.cover x0 with ⟨i0, hi0⟩
  have hvne : ψ.val i0 x0 ≠ 0 := fun hz =>
    hψ (Subtype.ext (parallel_zero_of_eval_zero ψ.property hi0 hz))
  exact hQli _ hvne a b (congrArg (fun z : parallelSpinors ρ S => z.val i0 x0) hab)

/-! ### Parts 2 & 3: Euclidean 2D and 3D nonexistence -/

private lemma quat_of_eigen_I {v1 v2 : Fin 2 → ℂ}
    (hli : ∀ c1 c2 : ℂ, c1 • v1 + c2 • v2 = 0 → c1 = 0 ∧ c2 = 0) :
    ∃ (c1 c2 : (Fin 2 → ℂ) →ₗ[ℂ] ℂ) (Q : (Fin 2 → ℂ) → (Fin 2 → ℂ)),
      (∀ w, w = c1 w • v1 + c2 w • v2) ∧
      (∀ w, Q w = (-star (c2 w)) • v1 + star (c1 w) • v2) ∧
      Q 0 = 0 ∧
      (∀ w, w ≠ 0 → ∀ a b : ℂ, a • w + b • Q w = 0 → a = 0 ∧ b = 0) := by
  rcases fin2_basis_of_linIndep hli with ⟨c1, c2, hdecomp, _, _, _, _⟩
  let Q : (Fin 2 → ℂ) → (Fin 2 → ℂ) := fun w => (-star (c2 w)) • v1 + star (c1 w) • v2
  refine ⟨c1, c2, Q, hdecomp, fun _ => rfl, by simp [Q], ?_⟩
  intro w hw a b hab
  have h1 : (a * c1 w - b * star (c2 w)) • v1 + (a * c2 w + b * star (c1 w)) • v2 = 0 := by
    have h0 := hab
    conv_lhs at h0 => lhs; rw [hdecomp w]
    dsimp only [Q] at h0
    convert h0 using 1; module
  have ⟨e1, e2⟩ := hli _ _ h1
  have hnorm : c1 w * star (c1 w) + c2 w * star (c2 w) ≠ 0 := by
    intro hz
    have hre := congrArg Complex.re hz
    simp only [Complex.add_re, Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
      Complex.zero_re] at hre
    have hsq1 : Complex.normSq (c1 w) = 0 := by
      linarith [Complex.normSq_nonneg (c1 w), Complex.normSq_nonneg (c2 w)]
    have hsq2 : Complex.normSq (c2 w) = 0 := by
      linarith [Complex.normSq_nonneg (c1 w), Complex.normSq_nonneg (c2 w)]
    apply hw
    rw [hdecomp w, Complex.normSq_eq_zero.mp hsq1, Complex.normSq_eq_zero.mp hsq2]
    simp
  have ha : a * (c1 w * star (c1 w) + c2 w * star (c2 w)) = 0 := by
    linear_combination star (c1 w) * e1 + star (c2 w) * e2
  have hb : b * (c1 w * star (c1 w) + c2 w * star (c2 w)) = 0 := by
    linear_combination -c2 w * e1 + c1 w * e2
  exact ⟨(mul_eq_zero.mp ha).resolve_right hnorm, (mul_eq_zero.mp hb).resolve_right hnorm⟩

private lemma euclid20_R {X : Type} [TopologicalSpace X] [ConnectedSpace X]
    (S : FlatSpinStructure 2 0 X)
    (ρ : CliffordAlgebra (sigForm 2 0) →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ) :
    Module.finrank ℝ (parallelSpinors ρ S) = 0 ∨
      Module.finrank ℝ (parallelSpinors ρ S) = 2 := by
  let J := ρ (clE 2 0 0 * clE 2 0 1)
  have hJ2 : J * J = -1 := by
    dsimp only [J]
    rw [← map_mul, clE_pair_sq fin2_0_ne_1 clE20_0_sq clE20_1_sq (by simp),
      mul_one, map_neg, map_one]
  have ⟨hfin, hle⟩ := parallel_eval_inj_and_finite ρ S
  let _ := hfin
  apply finrank_zero_or_two_of_pair hle
  intro ψ hψ
  let φ : S.Idx → X → Fin 2 → ℝ := fun i x => J.mulVec (ψ.val i x)
  have hφ : φ ∈ parallelSpinors ρ S := by
    refine ⟨fun i x hx => by simp [φ, ψ.property.1 i x hx], ?_, ?_⟩
    · intro i x hx
      apply hasFDerivAt_zero_of_locally_const i hx
      rcases parallel_locally_const ψ.property i hx with ⟨U, hUo, hxU, hUs, hUeq⟩
      exact ⟨U, hUo, hxU, hUs, fun y hy => congrArg J.mulVec (hUeq y hy)⟩
    · intro i j x hi hj
      rcases spin20_form (S.spinCocycle_isSpin i j x hi hj) with ⟨c, s, _, hgx⟩
      simp only [φ, ψ.property.2.2 i j x hi hj, Matrix.mulVec_mulVec, hgx, map_add, map_smul,
        map_one]
      have hcomm : J * (c • (1 : Matrix (Fin 2) (Fin 2) ℝ) + s • J) =
          (c • (1 : Matrix (Fin 2) (Fin 2) ℝ) + s • J) * J := by
        simp only [mul_add, add_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
          mul_one, one_mul]
      exact congrArg (fun M => M.mulVec (ψ.val i x)) hcomm
  refine ⟨⟨φ, hφ⟩, ?_⟩
  intro a b hab
  obtain ⟨x0⟩ := ‹ConnectedSpace X›.toNonempty
  rcases S.cover x0 with ⟨i0, hi0⟩
  have hvne : ψ.val i0 x0 ≠ 0 := fun hz =>
    hψ (Subtype.ext (parallel_zero_of_eval_zero ψ.property hi0 hz))
  have hev : a • ψ.val i0 x0 + b • J.mulVec (ψ.val i0 x0) = 0 :=
    congrArg (fun z : parallelSpinors ρ S => z.val i0 x0) hab
  have hJev := congrArg J.mulVec hev
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hJ2,
    Matrix.neg_mulVec, Matrix.one_mulVec, smul_neg, Matrix.mulVec_zero] at hJev
  have hsq : (a ^ 2 + b ^ 2) • ψ.val i0 x0 = 0 := by
    have := congrArg₂ (· + ·) (congrArg (a • ·) hev) (congrArg (fun v => (-b) • v) hJev)
    simp only [smul_add, smul_neg, smul_smul, add_zero, smul_zero] at this
    convert this using 1; module
  have hzero : a ^ 2 + b ^ 2 = 0 := (smul_eq_zero.mp hsq).resolve_right hvne
  exact ⟨by nlinarith, by nlinarith⟩

private lemma quat_comm_one {A J : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A * A = 1 ∨ A * A = -1) (hJ : J * J = -1) (hAJ : A * J = -(J * A)) :
    ∃ Q : (Fin 2 → ℂ) → (Fin 2 → ℂ),
      Q 0 = 0 ∧
      (∀ u w, Q (u + w) = Q u + Q w) ∧
      (∀ (r : ℝ) w, Q ((r : ℂ) • w) = (r : ℂ) • Q w) ∧
      (∀ w, Q (J.mulVec w) = J.mulVec (Q w)) ∧
      (∀ w, w ≠ 0 → ∀ a b : ℂ, a • w + b • Q w = 0 → a = 0 ∧ b = 0) := by
  rcases exists_eigen_I hA hJ hAJ with ⟨v1, _, hv1, hv2, hli⟩
  rcases quat_of_eigen_I hli with ⟨c1, c2, Q, hdecomp, hQdef, hQ0, hQli⟩
  refine ⟨Q, hQ0,
    fun u w => by simp only [hQdef, map_add, star_add, neg_add]; module,
    fun r w => by
      simp only [hQdef, map_smul, smul_eq_mul, star_mul', Complex.star_def, Complex.conj_ofReal,
        neg_mul_eq_mul_neg]; module,
    ?_, hQli⟩
  intro w
  have hJw : J.mulVec w = (Complex.I * c1 w) • v1 + (-Complex.I * c2 w) • A.mulVec v1 := by
    conv_lhs => rw [hdecomp w]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hv1, hv2, smul_smul, smul_smul]
    congr 1 <;> congr 1 <;> ring
  have hsub : (c1 (J.mulVec w) - Complex.I * c1 w) • v1 +
      (c2 (J.mulVec w) - (-Complex.I * c2 w)) • A.mulVec v1 = 0 := by
    have : J.mulVec w - J.mulVec w = 0 := sub_self _
    conv_lhs at this => lhs; rw [hdecomp (J.mulVec w)]
    conv_lhs at this => rhs; rw [hJw]
    convert this using 1; module
  have ⟨hc1J, hc2J⟩ := hli _ _ hsub
  rw [hQdef, hQdef, sub_eq_zero.mp hc1J, sub_eq_zero.mp hc2J, Matrix.mulVec_add,
    Matrix.mulVec_smul, Matrix.mulVec_smul, hv1, hv2]
  simp only [star_mul', Complex.star_def, star_neg, Complex.conj_I, neg_neg, smul_smul]
  congr 1 <;> congr 1 <;> ring

private lemma rsmul_mulVec_C (r : ℝ) (M : Matrix (Fin 2) (Fin 2) ℂ) (w : Fin 2 → ℂ) :
    (r • M).mulVec w = (r : ℂ) • M.mulVec w := by
  ext i; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Complex.real_smul]; ring

private lemma euclid20_C {X : Type} [TopologicalSpace X] [ConnectedSpace X]
    (S : FlatSpinStructure 2 0 X)
    (ρ : CliffordAlgebra (sigForm 2 0) →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℂ) :
    Module.finrank ℂ (parallelSpinors ρ S) = 0 ∨
      Module.finrank ℂ (parallelSpinors ρ S) = 2 := by
  have hsw := clE_swap 2 0 fin2_0_ne_1
  have hA : ρ (clE 2 0 0) * ρ (clE 2 0 0) = 1 := by rw [← map_mul, clE20_0_sq, map_one]
  have hJ : ρ (clE 2 0 0 * clE 2 0 1) * ρ (clE 2 0 0 * clE 2 0 1) = -1 := by
    rw [← map_mul, clE_pair_sq fin2_0_ne_1 clE20_0_sq clE20_1_sq (by simp),
      mul_one, map_neg, map_one]
  have hAJ : ρ (clE 2 0 0) * ρ (clE 2 0 0 * clE 2 0 1) =
      -(ρ (clE 2 0 0 * clE 2 0 1) * ρ (clE 2 0 0)) := by
    rw [← map_mul, ← map_mul, ← map_neg]; congr 1
    rw [← mul_assoc, clE20_0_sq, one_mul, mul_assoc, hsw, mul_neg, ← mul_assoc, clE20_0_sq,
      one_mul, neg_neg]
  rcases quat_comm_one (Or.inl hA) hJ hAJ with ⟨Q, hQ0, hQadd, hQsmul, hQJ, hQli⟩
  refine finrank_zero_or_two_of_quat ρ S Q hQ0 ?_ hQli
  intro g hg v
  rcases spin20_form hg with ⟨c, s, _, rfl⟩
  simp only [map_add, map_smul, map_one, Matrix.add_mulVec, rsmul_mulVec_C, Matrix.one_mulVec]
  rw [hQadd, hQsmul, hQsmul, hQJ]

private lemma euclid02_C {X : Type} [TopologicalSpace X] [ConnectedSpace X]
    (S : FlatSpinStructure 0 2 X)
    (ρ : CliffordAlgebra (sigForm 0 2) →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℂ) :
    Module.finrank ℂ (parallelSpinors ρ S) = 0 ∨
      Module.finrank ℂ (parallelSpinors ρ S) = 2 := by
  have hsw := clE_swap 0 2 fin2_0_ne_1
  have hA : ρ (clE 0 2 0) * ρ (clE 0 2 0) = -1 := by
    rw [← map_mul, clE02_0_sq, map_neg, map_one]
  have hJ : ρ (clE 0 2 0 * clE 0 2 1) * ρ (clE 0 2 0 * clE 0 2 1) = -1 := by
    rw [← map_mul, clE_pair_sq fin2_0_ne_1 clE02_0_sq clE02_1_sq (by simp),
      neg_mul_neg, mul_one, map_neg, map_one]
  have hAJ : ρ (clE 0 2 0) * ρ (clE 0 2 0 * clE 0 2 1) =
      -(ρ (clE 0 2 0 * clE 0 2 1) * ρ (clE 0 2 0)) := by
    rw [← map_mul, ← map_mul, ← map_neg]; congr 1
    rw [← mul_assoc, clE02_0_sq, neg_mul, one_mul, mul_assoc, hsw, mul_neg, ← mul_assoc,
      clE02_0_sq, neg_mul, one_mul, neg_neg]
  rcases quat_comm_one (Or.inr hA) hJ hAJ with ⟨Q, hQ0, hQadd, hQsmul, hQJ, hQli⟩
  refine finrank_zero_or_two_of_quat ρ S Q hQ0 ?_ hQli
  intro g hg v
  rcases spin02_form hg with ⟨c, s, _, rfl⟩
  simp only [map_add, map_smul, map_one, Matrix.add_mulVec, rsmul_mulVec_C, Matrix.one_mulVec]
  rw [hQadd, hQsmul, hQsmul, hQJ]

private lemma quat_comm_three {I1 I2 I3 : Matrix (Fin 2) (Fin 2) ℂ}
    (h1 : I1 * I1 = -1) (h3 : I3 * I3 = -1) (h13 : I1 * I3 = -(I3 * I1))
    (h2eq : I2 = I1 * I3 ∨ I2 = -(I1 * I3)) :
    ∃ Q : (Fin 2 → ℂ) → (Fin 2 → ℂ),
      Q 0 = 0 ∧
      (∀ u w, Q (u + w) = Q u + Q w) ∧
      (∀ (r : ℝ) w, Q ((r : ℂ) • w) = (r : ℂ) • Q w) ∧
      (∀ w, Q (I1.mulVec w) = I1.mulVec (Q w)) ∧
      (∀ w, Q (I2.mulVec w) = I2.mulVec (Q w)) ∧
      (∀ w, Q (I3.mulVec w) = I3.mulVec (Q w)) ∧
      (∀ w, w ≠ 0 → ∀ a b : ℂ, a • w + b • Q w = 0 → a = 0 ∧ b = 0) := by
  rcases exists_eigen_I (Or.inr h1) h3 h13 with ⟨v1, _, hv1, hv2, hli⟩
  rcases quat_of_eigen_I hli with ⟨c1, c2, Q, hdecomp, hQdef, hQ0, hQli⟩
  have hcoord : ∀ (w : Fin 2 → ℂ) (a b : ℂ), w = a • v1 + b • I1.mulVec v1 →
      c1 w = a ∧ c2 w = b := by
    intro w a b hw
    have hs : (c1 w - a) • v1 + (c2 w - b) • I1.mulVec v1 = 0 := by
      have : w - w = 0 := sub_self w
      conv_lhs at this => lhs; rw [hdecomp w]
      conv_lhs at this => rhs; rw [hw]
      convert this using 1; module
    exact ⟨sub_eq_zero.mp (hli _ _ hs).1, sub_eq_zero.mp (hli _ _ hs).2⟩
  have hQadd : ∀ u w, Q (u + w) = Q u + Q w := fun u w => by
    simp only [hQdef, map_add, star_add, neg_add]; module
  have hQsmul : ∀ (r : ℝ) w, Q ((r : ℂ) • w) = (r : ℂ) • Q w := fun r w => by
    simp only [hQdef, map_smul, smul_eq_mul, star_mul', Complex.star_def, Complex.conj_ofReal,
      neg_mul_eq_mul_neg]; module
  have hQI1 : ∀ w, Q (I1.mulVec w) = I1.mulVec (Q w) := by
    intro w
    have hI1v2 : I1.mulVec (I1.mulVec v1) = -v1 := by
      rw [Matrix.mulVec_mulVec, h1, Matrix.neg_mulVec, Matrix.one_mulVec]
    have hIw : I1.mulVec w = (-c2 w) • v1 + c1 w • I1.mulVec v1 := by
      conv_lhs => rw [hdecomp w]
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hI1v2, smul_neg, neg_smul,
        add_comm]
    have ⟨hc1, hc2⟩ := hcoord (I1.mulVec w) (-c2 w) (c1 w) hIw
    rw [hQdef, hQdef, hc1, hc2, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hI1v2]
    simp only [star_neg, smul_neg, neg_smul]; module
  have hQI3 : ∀ w, Q (I3.mulVec w) = I3.mulVec (Q w) := by
    intro w
    have hIw : I3.mulVec w = (Complex.I * c1 w) • v1 + (-Complex.I * c2 w) • I1.mulVec v1 := by
      conv_lhs => rw [hdecomp w]
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hv1, hv2, smul_smul, smul_smul]
      congr 1 <;> congr 1 <;> ring
    have ⟨hc1, hc2⟩ := hcoord (I3.mulVec w) (Complex.I * c1 w) (-Complex.I * c2 w) hIw
    rw [hQdef, hQdef, hc1, hc2, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hv1, hv2]
    simp only [star_mul', Complex.star_def, star_neg, Complex.conj_I, neg_neg, smul_smul]
    congr 1 <;> congr 1 <;> ring
  have hQI2 : ∀ w, Q (I2.mulVec w) = I2.mulVec (Q w) := by
    intro w
    rcases h2eq with rfl | rfl
    · rw [← Matrix.mulVec_mulVec, hQI1, hQI3, Matrix.mulVec_mulVec]
    · rw [Matrix.neg_mulVec, Matrix.neg_mulVec]
      have hQneg : ∀ u, Q (-u) = -Q u := fun u => by simpa using hQsmul (-1) u
      rw [hQneg, ← Matrix.mulVec_mulVec, hQI1, hQI3, Matrix.mulVec_mulVec]
  exact ⟨Q, hQ0, hQadd, hQsmul, hQI1, hQI2, hQI3, hQli⟩

private lemma euclid30_C {X : Type} [TopologicalSpace X] [ConnectedSpace X]
    (S : FlatSpinStructure 3 0 X)
    (ρ : CliffordAlgebra (sigForm 3 0) →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℂ) :
    Module.finrank ℂ (parallelSpinors ρ S) = 0 ∨
      Module.finrank ℂ (parallelSpinors ρ S) = 2 := by
  have h10 := clE_swap 3 0 fin3_0_ne_1
  have h02 := clE_swap 3 0 fin3_2_ne_0
  have hk1 : (clE 3 0 1 * clE 3 0 2) * (clE 3 0 1 * clE 3 0 2) = -1 := by
    rw [clE_pair_sq fin3_1_ne_2 (clE30_sq 1) (clE30_sq 2) (by simp)]; simp
  have hk3 : (clE 3 0 0 * clE 3 0 1) * (clE 3 0 0 * clE 3 0 1) = -1 := by
    rw [clE_pair_sq fin3_0_ne_1 (clE30_sq 0) (clE30_sq 1) (by simp)]; simp
  have hk12 : (clE 3 0 1 * clE 3 0 2) * (clE 3 0 2 * clE 3 0 0) = -(clE 3 0 0 * clE 3 0 1) := by
    rw [mul_assoc (clE 3 0 1), ← mul_assoc (clE 3 0 2), clE30_sq 2, one_mul, h10]
  have hk31 : (clE 3 0 0 * clE 3 0 1) * (clE 3 0 1 * clE 3 0 2) = -(clE 3 0 2 * clE 3 0 0) := by
    rw [mul_assoc (clE 3 0 0), ← mul_assoc (clE 3 0 1), clE30_sq 1, one_mul, h02]
  have hk13 : (clE 3 0 1 * clE 3 0 2) * (clE 3 0 0 * clE 3 0 1) = clE 3 0 2 * clE 3 0 0 := by
    calc _ = (clE 3 0 1 * clE 3 0 2) *
            (-((clE 3 0 1 * clE 3 0 2) * (clE 3 0 2 * clE 3 0 0))) := by rw [hk12, neg_neg]
      _ = -(((clE 3 0 1 * clE 3 0 2) * (clE 3 0 1 * clE 3 0 2)) *
            (clE 3 0 2 * clE 3 0 0)) := by simp only [mul_neg, mul_assoc]
      _ = _ := by rw [hk1, neg_mul, one_mul, neg_neg]
  have hI1 : ρ (clE 3 0 1 * clE 3 0 2) * ρ (clE 3 0 1 * clE 3 0 2) = -1 := by
    rw [← map_mul, hk1, map_neg, map_one]
  have hI3 : ρ (clE 3 0 0 * clE 3 0 1) * ρ (clE 3 0 0 * clE 3 0 1) = -1 := by
    rw [← map_mul, hk3, map_neg, map_one]
  have hI13 : ρ (clE 3 0 1 * clE 3 0 2) * ρ (clE 3 0 0 * clE 3 0 1) =
      -(ρ (clE 3 0 0 * clE 3 0 1) * ρ (clE 3 0 1 * clE 3 0 2)) := by
    rw [← map_mul, ← map_mul, ← map_neg, hk13, hk31, neg_neg]
  have hI2 : ρ (clE 3 0 2 * clE 3 0 0) =
      ρ (clE 3 0 1 * clE 3 0 2) * ρ (clE 3 0 0 * clE 3 0 1) := by
    rw [← map_mul, hk13]
  rcases quat_comm_three hI1 hI3 hI13 (Or.inl hI2) with
    ⟨Q, hQ0, hQadd, hQsmul, hQ1, hQ2, hQ3, hQli⟩
  refine finrank_zero_or_two_of_quat ρ S Q hQ0 ?_ hQli
  intro g hg v
  rcases spin30_form hg with ⟨q0, q1, q2, q3, _, rfl⟩
  simp only [map_add, map_smul, map_one, Matrix.add_mulVec, rsmul_mulVec_C, Matrix.one_mulVec]
  rw [hQadd, hQadd, hQadd, hQsmul, hQsmul, hQsmul, hQsmul, hQ1, hQ2, hQ3]

private lemma euclid03_C {X : Type} [TopologicalSpace X] [ConnectedSpace X]
    (S : FlatSpinStructure 0 3 X)
    (ρ : CliffordAlgebra (sigForm 0 3) →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℂ) :
    Module.finrank ℂ (parallelSpinors ρ S) = 0 ∨
      Module.finrank ℂ (parallelSpinors ρ S) = 2 := by
  have h10 := clE_swap 0 3 fin3_0_ne_1
  have h02 := clE_swap 0 3 fin3_2_ne_0
  have hk1 : (clE 0 3 1 * clE 0 3 2) * (clE 0 3 1 * clE 0 3 2) = -1 := by
    rw [clE_pair_sq fin3_1_ne_2 (clE03_sq 1) (clE03_sq 2) (by simp)]; simp
  have hk3 : (clE 0 3 0 * clE 0 3 1) * (clE 0 3 0 * clE 0 3 1) = -1 := by
    rw [clE_pair_sq fin3_0_ne_1 (clE03_sq 0) (clE03_sq 1) (by simp)]; simp
  have hk12 : (clE 0 3 1 * clE 0 3 2) * (clE 0 3 2 * clE 0 3 0) = clE 0 3 0 * clE 0 3 1 := by
    rw [mul_assoc (clE 0 3 1), ← mul_assoc (clE 0 3 2), clE03_sq 2, neg_mul, one_mul,
      mul_neg, h10, neg_neg]
  have hk31 : (clE 0 3 0 * clE 0 3 1) * (clE 0 3 1 * clE 0 3 2) = clE 0 3 2 * clE 0 3 0 := by
    rw [mul_assoc (clE 0 3 0), ← mul_assoc (clE 0 3 1), clE03_sq 1, neg_mul, one_mul,
      mul_neg, h02, neg_neg]
  have hk13 : (clE 0 3 1 * clE 0 3 2) * (clE 0 3 0 * clE 0 3 1) = -(clE 0 3 2 * clE 0 3 0) := by
    rw [← hk12, ← mul_assoc, hk1, neg_mul, one_mul]
  rcases quat_comm_three
    (by rw [← map_mul, hk1, map_neg, map_one])
    (by rw [← map_mul, hk3, map_neg, map_one])
    (by rw [← map_mul, ← map_mul, ← map_neg, hk13, hk31])
    (Or.inr (show ρ (clE 0 3 2 * clE 0 3 0) =
      -(ρ (clE 0 3 1 * clE 0 3 2) * ρ (clE 0 3 0 * clE 0 3 1)) by
        rw [← map_mul, hk13, map_neg, neg_neg])) with
    ⟨Q, hQ0, hQadd, hQsmul, hQ1, hQ2, hQ3, hQli⟩
  refine finrank_zero_or_two_of_quat ρ S Q hQ0 ?_ hQli
  intro g hg v
  rcases spin03_form hg with ⟨q0, q1, q2, q3, _, rfl⟩
  simp only [map_add, map_smul, map_one, Matrix.add_mulVec, rsmul_mulVec_C, Matrix.one_mulVec]
  rw [hQadd, hQadd, hQadd, hQsmul, hQsmul, hQsmul, hQsmul, hQ1, hQ2, hQ3]

/-! ### Parts 4b & 4c: Time-oriented and complete obstructions in signature (1, 1) -/

private lemma rsmul_mulVec_K {K : Type} [RCLike K]
    (r : ℝ) (M : Matrix (Fin 2) (Fin 2) K) (w : Fin 2 → K) :
    (r • M).mulVec w = (algebraMap ℝ K r) • M.mulVec w := by
  ext i
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Algebra.smul_def]
  ring

private lemma lorentz11_timeOriented_obstruction {K : Type} [RCLike K] {X : Type}
    [TopologicalSpace X] [ConnectedSpace X]
    (S : FlatSpinStructure 1 1 X) (hto : IsTimeOrientedFirst 1 S)
    (ρ : CliffordAlgebra (sigForm 1 1) →ₐ[ℝ] Matrix (Fin 2) (Fin 2) K) :
    Module.finrank K (parallelSpinors ρ S) = 0 ∨
      Module.finrank K (parallelSpinors ρ S) = 2 := by
  have hsw := clE_swap 1 1 fin2_0_ne_1
  let A := ρ (clE 1 1 0)
  let H := ρ (clE 1 1 0 * clE 1 1 1)
  have hA : A * A = 1 := by dsimp only [A]; rw [← map_mul, clE11_0_sq, map_one]
  have hH : H * H = 1 := by
    dsimp only [H]
    rw [← map_mul, clE_pair_sq fin2_0_ne_1 clE11_0_sq clE11_1_sq (by simp),
      mul_neg, mul_one, neg_neg, map_one]
  have hAH : A * H = -(H * A) := by
    dsimp only [A, H]
    rw [← map_mul, ← map_mul, ← map_neg]; congr 1
    rw [← mul_assoc, clE11_0_sq, one_mul, mul_assoc, hsw, mul_neg, ← mul_assoc, clE11_0_sq,
      one_mul, neg_neg]
  rcases exists_eigen_pm1 hA hH hAH with ⟨v1, _, hv1, hv2, hli⟩
  rcases fin2_basis_of_linIndep hli with ⟨c1, c2, hdecomp, hc11, hc21, hc12, hc22⟩
  have hdiag : ∀ g, IsSpinPlus 1 1 g →
      ∃ lam : K, (ρ g).mulVec v1 = lam • v1 ∧
        (ρ g).mulVec (A.mulVec v1) = lam⁻¹ • A.mulVec v1 := by
    intro g hg
    rcases spin11_plus_form hg with ⟨a, b, hab, rfl⟩
    refine ⟨algebraMap ℝ K (a + b), ?_, ?_⟩
    · simp only [map_add, map_smul, map_one, Matrix.add_mulVec, rsmul_mulVec_K,
        Matrix.one_mulVec]
      change (algebraMap ℝ K a) • v1 + (algebraMap ℝ K b) • H.mulVec v1 = _
      rw [hv1, ← add_smul, ← map_add]
    · have hinv : (algebraMap ℝ K (a + b))⁻¹ = algebraMap ℝ K (a - b) :=
        inv_eq_of_mul_eq_one_right (by
          rw [← map_mul, show (a + b) * (a - b) = a ^ 2 - b ^ 2 by ring, hab, map_one])
      rw [hinv]
      simp only [map_add, map_smul, map_one, Matrix.add_mulVec, rsmul_mulVec_K,
        Matrix.one_mulVec]
      change (algebraMap ℝ K a) • A.mulVec v1 + (algebraMap ℝ K b) • H.mulVec (A.mulVec v1) = _
      rw [hv2, smul_neg, ← sub_eq_add_neg, ← sub_smul, ← map_sub]
  have ⟨hfin, hle⟩ := parallel_eval_inj_and_finite ρ S
  let _ := hfin
  apply finrank_zero_or_two_of_pair hle
  intro ψ hψ
  obtain ⟨x0⟩ := ‹ConnectedSpace X›.toNonempty
  rcases S.cover x0 with ⟨i0, hi0⟩
  have hvne : ψ.val i0 x0 ≠ 0 := fun hz =>
    hψ (Subtype.ext (parallel_zero_of_eval_zero ψ.property hi0 hz))
  have hne_or : c1 (ψ.val i0 x0) ≠ 0 ∨ c2 (ψ.val i0 x0) ≠ 0 := by
    by_contra hall; push Not at hall
    apply hvne; rw [hdecomp (ψ.val i0 x0), hall.1, hall.2]; simp
  classical
  rcases hne_or with hc1ne | hc2ne
  · let φ : S.Idx → X → Fin 2 → K := fun i x =>
      if x ∈ (S.chart i).source then (c1 (ψ.val i x))⁻¹ • A.mulVec v1 else 0
    have hφ : φ ∈ parallelSpinors ρ S := by
      refine ⟨fun i x hx => if_neg hx, ?_, ?_⟩
      · intro i x hx
        apply hasFDerivAt_zero_of_locally_const i hx
        rcases parallel_locally_const ψ.property i hx with ⟨U, hUo, hxU, hUs, hUeq⟩
        exact ⟨U, hUo, hxU, hUs, fun y hy => by
          simp [φ, if_pos (hUs hy), if_pos hx, hUeq y hy]⟩
      · intro i j x hi hj
        simp only [φ, if_pos hi, if_pos hj]
        rcases hdiag _ (hto i j x hi hj).2 with ⟨lam, h1, h2⟩
        have hcj : c1 (ψ.val j x) = lam * c1 (ψ.val i x) := by
          rw [ψ.property.2.2 i j x hi hj]
          conv_lhs => rw [hdecomp (ψ.val i x)]
          rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, h1, h2,
            smul_smul, smul_smul, map_add, map_smul, map_smul, hc11, hc12]
          simp [mul_comm]
        rw [hcj, mul_inv, Matrix.mulVec_smul, h2, smul_smul, mul_comm]
    refine ⟨⟨φ, hφ⟩, ?_⟩
    intro a b hab
    have hev : a • ψ.val i0 x0 + b • φ i0 x0 = 0 :=
      congrArg (fun z : parallelSpinors ρ S => z.val i0 x0) hab
    have hev' : (a * c1 (ψ.val i0 x0)) • v1 +
        (a * c2 (ψ.val i0 x0) + b * (c1 (ψ.val i0 x0))⁻¹) • A.mulVec v1 = 0 := by
      conv_lhs at hev => lhs; rw [hdecomp (ψ.val i0 x0)]
      dsimp only [φ] at hev; rw [if_pos hi0] at hev
      convert hev using 1; module
    have ⟨e1, e2⟩ := hli _ _ hev'
    have ha : a = 0 := (mul_eq_zero.mp e1).resolve_right hc1ne
    rw [ha, zero_mul, zero_add] at e2
    exact ⟨ha, (mul_eq_zero.mp e2).resolve_right (inv_ne_zero hc1ne)⟩
  · let φ : S.Idx → X → Fin 2 → K := fun i x =>
      if x ∈ (S.chart i).source then (c2 (ψ.val i x))⁻¹ • v1 else 0
    have hφ : φ ∈ parallelSpinors ρ S := by
      refine ⟨fun i x hx => if_neg hx, ?_, ?_⟩
      · intro i x hx
        apply hasFDerivAt_zero_of_locally_const i hx
        rcases parallel_locally_const ψ.property i hx with ⟨U, hUo, hxU, hUs, hUeq⟩
        exact ⟨U, hUo, hxU, hUs, fun y hy => by
          simp [φ, if_pos (hUs hy), if_pos hx, hUeq y hy]⟩
      · intro i j x hi hj
        simp only [φ, if_pos hi, if_pos hj]
        rcases hdiag _ (hto i j x hi hj).2 with ⟨lam, h1, h2⟩
        have hcj : c2 (ψ.val j x) = lam⁻¹ * c2 (ψ.val i x) := by
          rw [ψ.property.2.2 i j x hi hj]
          conv_lhs => rw [hdecomp (ψ.val i x)]
          rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, h1, h2,
            smul_smul, smul_smul, map_add, map_smul, map_smul, hc21, hc22]
          simp [mul_comm]
        rw [hcj, mul_inv, inv_inv, Matrix.mulVec_smul, h1, smul_smul, mul_comm]
    refine ⟨⟨φ, hφ⟩, ?_⟩
    intro a b hab
    have hev : a • ψ.val i0 x0 + b • φ i0 x0 = 0 :=
      congrArg (fun z : parallelSpinors ρ S => z.val i0 x0) hab
    have hev' : (a * c1 (ψ.val i0 x0) + b * (c2 (ψ.val i0 x0))⁻¹) • v1 +
        (a * c2 (ψ.val i0 x0)) • A.mulVec v1 = 0 := by
      conv_lhs at hev => lhs; rw [hdecomp (ψ.val i0 x0)]
      dsimp only [φ] at hev; rw [if_pos hi0] at hev
      convert hev using 1; module
    have ⟨e1, e2⟩ := hli _ _ hev'
    have ha : a = 0 := (mul_eq_zero.mp e2).resolve_right hc2ne
    rw [ha, zero_mul, zero_add] at e1
    exact ⟨ha, (mul_eq_zero.mp e1).resolve_right (inv_ne_zero hc2ne)⟩

private lemma so11_form {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : IsSO 1 1 M) :
    M 1 1 = M 0 0 ∧ M 1 0 = M 0 1 ∧ M 0 0 ^ 2 - M 0 1 ^ 2 = 1 := by
  have h1 := congrFun (congrFun hM.1 0) 0
  have h2 := congrFun (congrFun hM.1 1) 1
  have h3 := congrFun (congrFun hM.1 0) 1
  have hd := hM.2
  simp [Matrix.mul_apply, etaMatrix, sigSign, Matrix.diagonal_apply, Fin.sum_univ_two] at h1 h2 h3
  simp [Matrix.det_fin_two] at hd
  have hm11 : M 1 1 = M 0 0 := by
    linear_combination -M 1 1 * h1 + M 0 0 * hd + M 1 0 * h3
  have hm10 : M 1 0 = M 0 1 := by
    linear_combination M 0 1 * h1 - M 0 0 * h3 - M 1 0 * hd
  exact ⟨hm11, hm10, by rw [← hm10]; linear_combination h1⟩

private lemma free_affine_11_lin_one {G : Type} [Group G] (A : FreeAffineAction 1 1 G) (g : G) :
    A.lin g = 1 := by
  have ⟨h11, h10, hsq⟩ := so11_form (A.isSO g)
  set a := A.lin g 0 0
  set b := A.lin g 0 1
  by_cases ha : a = 1
  · have hb : b = 0 := by nlinarith
    ext i j; fin_cases i <;> fin_cases j <;> simp [a, b] at * <;> linarith
  · exfalso
    have hden : 2 * (1 - a) ≠ 0 := fun h => ha (by linarith)
    let x : Fin 2 → ℝ :=
      ![((a - 1) * (-A.vec g 0) - b * (-A.vec g 1)) / (2 * (1 - a)),
        (-b * (-A.vec g 0) + (a - 1) * (-A.vec g 1)) / (2 * (1 - a))]
    have hden' : 1 - a ≠ 0 := fun h => ha (by linarith)
    have hfix : (A.lin g).mulVec x + A.vec g = x := by
      have hrow0 : ((A.lin g).mulVec x + A.vec g) 0 = x 0 := by
        change ∑ j : Fin 2, A.lin g 0 j * x j + A.vec g 0 = x 0
        rw [Fin.sum_univ_two]
        dsimp only [x]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        change a * _ + b * _ + _ = _
        field_simp [hden']; linear_combination -A.vec g 0 * hsq
      have hrow1 : ((A.lin g).mulVec x + A.vec g) 1 = x 1 := by
        change ∑ j : Fin 2, A.lin g 1 j * x j + A.vec g 1 = x 1
        rw [Fin.sum_univ_two, h10, h11]
        dsimp only [x]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        change b * _ + a * _ + _ = _
        field_simp [hden']; linear_combination -A.vec g 1 * hsq
      ext i; fin_cases i <;> [exact hrow0; exact hrow1]
    have hg1 : g = 1 := A.free g x hfix
    have hlin1 : A.lin 1 = 1 := by
      have hv0 := A.act_one 0
      simp only [Matrix.mulVec_zero, zero_add] at hv0
      ext i j
      have := congrFun (A.act_one (Pi.single j 1)) i
      simpa [hv0, Matrix.mulVec_single, Matrix.one_apply, Pi.single_apply, eq_comm] using this
    apply ha; dsimp only [a]; rw [hg1, hlin1]; rfl

private lemma complete_11_obstruction {G : Type} [Group G] (A : FreeAffineAction 1 1 G)
    (L : SpinLift A) :
    (∀ g : G, A.lin g = 1) ∧
    (∀ ρ : CliffordAlgebra (sigForm 1 1) →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ,
      Module.finrank ℝ (fixedSpinors ρ L) = 0 ∨
        Module.finrank ℝ (fixedSpinors ρ L) = 2) ∧
    (∀ ρ : CliffordAlgebra (sigForm 1 1) →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℂ,
      Module.finrank ℂ (fixedSpinors ρ L) = 0 ∨
        Module.finrank ℂ (fixedSpinors ρ L) = 2) := by
  have hlin := free_affine_11_lin_one A
  have hpm : ∀ {K : Type} [RCLike K]
      (ρ : CliffordAlgebra (sigForm 1 1) →ₐ[ℝ] Matrix (Fin 2) (Fin 2) K),
      Module.finrank K (fixedSpinors ρ L) = 0 ∨
        Module.finrank K (fixedSpinors ρ L) = 2 := by
    intro K _ ρ
    have hsw := clE_swap 1 1 fin2_0_ne_1
    have hlift_pm : ∀ g : G, ρ (L.lift g) = 1 ∨ ρ (L.lift g) = -1 := by
      intro g
      rcases spin11_form (L.isSpin g) with ⟨a, b, hab, hge⟩
      have hcov := L.covers g (eVec 1 1 0)
      rw [hlin g, Matrix.one_mulVec] at hcov
      change L.lift g * clE 1 1 0 = clE 1 1 0 * L.lift g at hcov
      rw [hge] at hcov
      have h2b : (2 * b) • clE 1 1 1 = 0 := by
        have hleft : (a • (1 : CliffordAlgebra (sigForm 1 1)) + b • (clE 1 1 0 * clE 1 1 1)) *
            clE 1 1 0 = a • clE 1 1 0 - b • clE 1 1 1 := by
          simp only [add_mul, Algebra.smul_mul_assoc, one_mul, sub_eq_add_neg]
          congr 1
          rw [mul_assoc, hsw, mul_neg, ← mul_assoc, clE11_0_sq, one_mul, smul_neg]
        have hright : clE 1 1 0 *
            (a • (1 : CliffordAlgebra (sigForm 1 1)) + b • (clE 1 1 0 * clE 1 1 1)) =
            a • clE 1 1 0 + b • clE 1 1 1 := by
          simp only [mul_add, Algebra.mul_smul_comm, mul_one]
          congr 1
          rw [← mul_assoc, clE11_0_sq, one_mul]
        rw [hleft, hright] at hcov
        have := sub_eq_zero.mpr hcov.symm
        convert this using 1; module
      have hb0 : b = 0 := by
        by_contra hb
        have hρ1 : ρ (clE 1 1 1) = 0 := by
          have := congrArg ρ h2b
          rw [map_smul, map_zero] at this
          have h2bn : (2 * b : ℝ) ≠ 0 := mul_ne_zero (by norm_num) hb
          have := congrArg (fun M => (2 * b)⁻¹ • M) this
          rw [smul_smul, inv_mul_cancel₀ h2bn, one_smul, smul_zero] at this; exact this
        have hsq : ρ (clE 1 1 1) * ρ (clE 1 1 1) = -1 := by
          rw [← map_mul, clE11_1_sq, map_neg, map_one]
        rw [hρ1, mul_zero] at hsq
        exact zero_ne_one (neg_eq_zero.mp hsq.symm).symm
      have ha2 : a ^ 2 = 1 := by rcases hab with h | h <;> rw [hb0] at h <;> nlinarith
      rcases sq_eq_one_iff.mp ha2 with rfl | rfl <;> [left; right] <;>
        simp [hge, hb0, map_neg, map_one]
    by_cases hneg : ∃ g : G, ρ (L.lift g) = -1
    · left
      rcases hneg with ⟨g, hg⟩
      have hbot : fixedSpinors ρ L = ⊥ := by
        ext v; simp only [Submodule.mem_bot]
        refine ⟨fun hv => ?_, fun h => h ▸ fun _ => Matrix.mulVec_zero _⟩
        have := hv g
        rw [hg, Matrix.neg_mulVec, Matrix.one_mulVec] at this
        have h2v : (2 : K) • v = 0 := by rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr this.symm
        exact (smul_eq_zero.mp h2v).resolve_left (by norm_num)
      rw [hbot, finrank_bot]
    · right
      push Not at hneg
      have htop : fixedSpinors ρ L = ⊤ := by
        ext v; simp only [Submodule.mem_top, iff_true]
        intro g; rw [(hlift_pm g).resolve_right (hneg g), Matrix.one_mulVec]
      rw [htop, finrank_top]; simp
  exact ⟨hlin, hpm, hpm⟩

end PartA

section PartB

open OMA.S_mo_107984

/-! ### Generic topological helpers for open quotients & 2-chart flat spin structures -/

private lemma secondCountable_of_isOpenQuotient {Y X : Type} [TopologicalSpace Y]
    [TopologicalSpace X] [SecondCountableTopology Y]
    (q : Y → X) (hq_cont : Continuous q) (hq_open : IsOpenMap q) (hq_surj : Function.Surjective q) :
    SecondCountableTopology X := by
  obtain ⟨B, hB_count, _, hB_basis⟩ := TopologicalSpace.exists_countable_basis Y
  refine ⟨⟨(fun U => q '' U) '' B, hB_count.image _, ?_⟩⟩
  -- Build a topological basis directly
  have hmem : ∀ s ∈ (fun U => q '' U) '' B, IsOpen s := by
    rintro s ⟨U, hU, rfl⟩
    exact hq_open U (hB_basis.isOpen hU)
  refine (TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds hmem ?_).eq_generateFrom
  intro x V hxV hVopen
  rcases hq_surj x with ⟨y, rfl⟩
  have hy : y ∈ q ⁻¹' V := hxV
  rcases hB_basis.mem_nhds_iff.mp ((hVopen.preimage hq_cont).mem_nhds hy) with ⟨U, hUB, hyU, hUV⟩
  refine ⟨q '' U, ⟨U, hUB, rfl⟩, Set.mem_image_of_mem q hyU, ?_⟩
  rintro _ ⟨z, hzU, rfl⟩
  exact hUV hzU

private lemma isOpen_quotient_mk_of_open_sat {Y : Type} [TopologicalSpace Y] (s : Setoid Y)
    (hsat : ∀ U : Set Y, IsOpen U → IsOpen { y : Y | ∃ u ∈ U, s.r y u }) :
    IsOpenMap (Quotient.mk s) := by
  intro U hU
  rw [isOpen_coinduced]
  have heq : Quotient.mk s ⁻¹' (Quotient.mk s '' U) = { y : Y | ∃ u ∈ U, s.r y u } := by
    ext y
    constructor
    · rintro ⟨u, hu, heq⟩
      exact ⟨u, hu, Quotient.exact heq.symm⟩
    · rintro ⟨u, hu, hr⟩
      exact ⟨u, hu, Quotient.sound (s.symm hr)⟩
  change IsOpen (Quotient.mk s ⁻¹' (Quotient.mk s '' U))
  rw [heq]
  exact hsat U hU

private noncomputable def sectionChart {Y X : Type} {n : ℕ}
    [TopologicalSpace Y] [TopologicalSpace X]
    (q : Y → X) (hq_cont : Continuous q) (hq_open : IsOpenMap q)
    (W : Set (Fin n → ℝ)) (hW_open : IsOpen W)
    (lift : (Fin n → ℝ) → Y) (hlift_cont : ContinuousOn lift W)
    (hlift_open : ∀ U : Set (Fin n → ℝ), IsOpen U → U ⊆ W → IsOpen (lift '' U))
    (hinj : ∀ u ∈ W, ∀ v ∈ W, q (lift u) = q (lift v) → u = v) :
    OpenPartialHomeomorph X (Fin n → ℝ) :=
  let toFun : X → (Fin n → ℝ) := fun x =>
    Classical.epsilon (fun u => u ∈ W ∧ q (lift u) = x)
  let src : Set X := (q ∘ lift) '' W
  have hsrc_open : IsOpen src := by
    have : src = q '' (lift '' W) := Set.image_comp q lift W
    rw [this]
    exact hq_open _ (hlift_open W hW_open Set.Subset.rfl)
  have hto_spec : ∀ {x : X}, x ∈ src → toFun x ∈ W ∧ q (lift (toFun x)) = x := by
    intro x ⟨u, hu, hux⟩
    exact Classical.epsilon_spec (p := fun u => u ∈ W ∧ q (lift u) = x) ⟨u, hu, hux⟩
  have hleft : ∀ {u : Fin n → ℝ}, u ∈ W → toFun (q (lift u)) = u := by
    intro u hu
    have hsp := hto_spec ⟨u, hu, rfl⟩
    exact hinj _ hsp.1 u hu hsp.2
  { toFun := toFun
    invFun := q ∘ lift
    source := src
    target := W
    map_source' := fun _ hx => (hto_spec hx).1
    map_target' := fun u hu => ⟨u, hu, rfl⟩
    left_inv' := fun _ hx => (hto_spec hx).2
    right_inv' := fun _ hu => hleft hu
    open_source := hsrc_open
    open_target := hW_open
    continuousOn_toFun := by
      rw [continuousOn_open_iff hsrc_open]
      intro V hV
      have heq : src ∩ toFun ⁻¹' V = q '' (lift '' (W ∩ V)) := by
        ext x
        constructor
        · rintro ⟨hx, htx⟩
          have hsp := hto_spec hx
          exact ⟨lift (toFun x), ⟨toFun x, ⟨hsp.1, htx⟩, rfl⟩, hsp.2⟩
        · rintro ⟨_, ⟨u, ⟨huW, huV⟩, rfl⟩, rfl⟩
          refine ⟨⟨u, huW, rfl⟩, ?_⟩
          show toFun (q (lift u)) ∈ V
          rw [hleft huW]
          exact huV
      rw [heq]
      exact hq_open _ (hlift_open (W ∩ V) (hW_open.inter hV) Set.inter_subset_left)
    continuousOn_invFun := hq_cont.comp_continuousOn hlift_cont }

private lemma two_chart_finrank_eq {p q : ℕ} {K : Type} [RCLike K] {X : Type}
    [TopologicalSpace X]
    (ρ : CliffordAlgebra (sigForm p q) →ₐ[ℝ] Matrix (Fin 2) (Fin 2) K)
    (S : FlatSpinStructure p q X)
    (i0 i1 : S.Idx) (hi01 : ∀ i : S.Idx, i = i0 ∨ i = i1)
    (hconv0 : Convex ℝ (S.chart i0).target)
    (hconv1 : Convex ℝ (S.chart i1).target)
    (g : CliffordAlgebra (sigForm p q))
    (x_eq x_tw : X)
    (hx_eq0 : x_eq ∈ (S.chart i0).source) (hx_eq1 : x_eq ∈ (S.chart i1).source)
    (hx_tw0 : x_tw ∈ (S.chart i0).source) (hx_tw1 : x_tw ∈ (S.chart i1).source)
    (hceq : S.spinCocycle i1 i0 x_eq = 1)
    (hctw : S.spinCocycle i1 i0 x_tw = g)
    (hall : ∀ x, x ∈ (S.chart i0).source → x ∈ (S.chart i1).source →
      S.spinCocycle i1 i0 x = 1 ∨ S.spinCocycle i1 i0 x = g) :
    Nonempty (parallelSpinors ρ S ≃ₗ[K] fixSub (ρ g)) := by
  have hinv_g : ∀ v : Fin 2 → K, (ρ g).mulVec v = v →
      ∀ x (h0 : x ∈ (S.chart i0).source) (h1 : x ∈ (S.chart i1).source),
      (ρ (S.spinCocycle i0 i1 x)).mulVec v = v := by
    intro v hv x h0 h1
    have hmul : S.spinCocycle i0 i1 x * S.spinCocycle i1 i0 x = 1 :=
      (S.spinCocycle_comp i0 i1 i0 x h0 h1 h0).trans (S.spinCocycle_refl i0 x h0)
    have h10 : (ρ (S.spinCocycle i1 i0 x)).mulVec v = v := by
      rcases hall x h0 h1 with h | h
      · rw [h, map_one, Matrix.one_mulVec]
      · rw [h, hv]
    calc (ρ (S.spinCocycle i0 i1 x)).mulVec v
        = (ρ (S.spinCocycle i0 i1 x)).mulVec ((ρ (S.spinCocycle i1 i0 x)).mulVec v) := by
            rw [h10]
      _ = (ρ (S.spinCocycle i0 i1 x * S.spinCocycle i1 i0 x)).mulVec v := by
            rw [map_mul, Matrix.mulVec_mulVec]
      _ = v := by rw [hmul, map_one, Matrix.one_mulVec]
  let toF : parallelSpinors ρ S →ₗ[K] fixSub (ρ g) :=
    { toFun := fun ψ => ⟨ψ.val i0 x_eq, by
        change (ρ g).mulVec (ψ.val i0 x_eq) = ψ.val i0 x_eq
        have h1 : ψ.val i1 x_eq = ψ.val i0 x_eq := by
          rw [ψ.property.2.2 i0 i1 x_eq hx_eq0 hx_eq1, hceq, map_one, Matrix.one_mulVec]
        have h2 : ψ.val i1 x_tw = ψ.val i1 x_eq :=
          parallel_const_on_convex_chart ψ.property i1 hconv1 hx_eq1 hx_tw1
        have h3 : ψ.val i0 x_tw = ψ.val i0 x_eq :=
          parallel_const_on_convex_chart ψ.property i0 hconv0 hx_eq0 hx_tw0
        have h4 := ψ.property.2.2 i0 i1 x_tw hx_tw0 hx_tw1
        rw [hctw, h2, h1, h3] at h4
        exact h4.symm⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  classical
  let invF : fixSub (ρ g) → parallelSpinors ρ S := fun v =>
    ⟨fun i x => if x ∈ (S.chart i).source then v.val else 0, by
      refine ⟨fun i x hx => if_neg hx, ?_, ?_⟩
      · intro i x hx
        apply hasFDerivAt_zero_of_locally_const
          (ψ := fun k y => if y ∈ (S.chart k).source then v.val else 0) i hx
        exact ⟨(S.chart i).source, (S.chart i).open_source, hx, Set.Subset.rfl,
          fun y hy => by simp [if_pos hy, if_pos hx]⟩
      · intro i j x hi hj
        simp only [if_pos hi, if_pos hj]
        rcases hi01 i with hi' | hi' <;> rcases hi01 j with hj' | hj' <;>
          subst hi' <;> subst hj'
        · rw [S.spinCocycle_refl _ x hi, map_one, Matrix.one_mulVec]
        · rcases hall x hi hj with h | h
          · rw [h, map_one, Matrix.one_mulVec]
          · rw [h, v.property]
        · exact (hinv_g v.val v.property x hj hi).symm
        · rw [S.spinCocycle_refl _ x hi, map_one, Matrix.one_mulVec]⟩
  refine ⟨{ toFun := toF
            map_add' := toF.map_add
            map_smul' := toF.map_smul
            invFun := invF
            left_inv := fun ψ => by
              apply Subtype.ext; funext i x
              by_cases hx : x ∈ (S.chart i).source
              · simp only [invF, toF, LinearMap.coe_mk, AddHom.coe_mk, if_pos hx]
                rcases hi01 i with hi' | hi'
                · subst hi'
                  exact (parallel_const_on_convex_chart ψ.property _ hconv0 hx_eq0 hx).symm
                · subst hi'
                  have h1 : ψ.val i x_eq = ψ.val i0 x_eq := by
                    rw [ψ.property.2.2 i0 i x_eq hx_eq0 hx_eq1, hceq, map_one, Matrix.one_mulVec]
                  rw [← h1]
                  exact (parallel_const_on_convex_chart ψ.property _ hconv1 hx_eq1 hx).symm
              · simp only [invF, if_neg hx]; exact (ψ.property.1 i x hx).symm
            right_inv := fun v => by
              apply Subtype.ext; simp [toF, invF, if_pos hx_eq0] }⟩

/-! ### Part 4a: OP's 2D Lorentzian example `ℝ^{1,1}_* / ℤ₂` -/

private lemma puncturedR2_connected : ConnectedSpace PuncturedR2 := by
  have hne_s : ({ x : Fin 2 → ℝ | x ≠ 0 } : Set (Fin 2 → ℝ)) = { x | x ≠ 0 } := rfl
  have hpc : IsPathConnected ({ x : Fin 2 → ℝ | x ≠ 0 }) := by
    refine ⟨![1, 0], by intro h; have := congrFun h 0; simp at this, ?_⟩
    intro y hy
    by_cases hy1 : y 1 ≠ 0
    · have h1 : JoinedIn { x : Fin 2 → ℝ | x ≠ 0 } ![1, 0] ![1, y 1] := by
        refine ⟨{ toFun := fun t => ![1, (t : ℝ) * y 1]
                  continuous_toFun := continuous_pi (fun i => by
                    fin_cases i
                    · exact continuous_const.congr fun _ => rfl
                    · exact (continuous_subtype_val.mul continuous_const).congr fun _ => rfl)
                  source' := by ext i; fin_cases i <;> simp
                  target' := by ext i; fin_cases i <;> simp }, ?_⟩
        intro t h; have := congrFun h 0; simp at this
      have h2 : JoinedIn { x : Fin 2 → ℝ | x ≠ 0 } ![1, y 1] y := by
        refine ⟨{ toFun := fun t => ![(1 - (t : ℝ)) + (t : ℝ) * y 0, y 1]
                  continuous_toFun := continuous_pi (fun i => by
                    fin_cases i
                    · exact ((continuous_const.sub continuous_subtype_val).add
                        (continuous_subtype_val.mul continuous_const)).congr fun _ => rfl
                    · exact continuous_const.congr fun _ => rfl)
                  source' := by ext i; fin_cases i <;> simp
                  target' := by ext i; fin_cases i <;> simp }, ?_⟩
        intro t h; have := congrFun h 1; simp at this; exact hy1 this
      exact h1.trans h2
    · push Not at hy1
      have hy0 : y 0 ≠ 0 := fun h0 => hy (by ext i; fin_cases i <;> [exact h0; exact hy1])
      have h1 : JoinedIn { x : Fin 2 → ℝ | x ≠ 0 } ![1, 0] ![1, 1] := by
        refine ⟨{ toFun := fun t => ![1, (t : ℝ)]
                  continuous_toFun := continuous_pi (fun i => by
                    fin_cases i
                    · exact continuous_const.congr fun _ => rfl
                    · exact continuous_subtype_val.congr fun _ => rfl)
                  source' := by ext i; fin_cases i <;> simp
                  target' := by ext i; fin_cases i <;> simp }, ?_⟩
        intro t h; have := congrFun h 0; simp at this
      have h2 : JoinedIn { x : Fin 2 → ℝ | x ≠ 0 } ![1, 1] ![y 0, 1] := by
        refine ⟨{ toFun := fun t => ![(1 - (t : ℝ)) + (t : ℝ) * y 0, 1]
                  continuous_toFun := continuous_pi (fun i => by
                    fin_cases i
                    · exact ((continuous_const.sub continuous_subtype_val).add
                        (continuous_subtype_val.mul continuous_const)).congr fun _ => rfl
                    · exact continuous_const.congr fun _ => rfl)
                  source' := by ext i; fin_cases i <;> simp
                  target' := by ext i; fin_cases i <;> simp }, ?_⟩
        intro t h; have := congrFun h 1; simp at this
      have h3 : JoinedIn { x : Fin 2 → ℝ | x ≠ 0 } ![y 0, 1] y := by
        refine ⟨{ toFun := fun t => ![y 0, 1 - (t : ℝ)]
                  continuous_toFun := continuous_pi (fun i => by
                    fin_cases i
                    · exact continuous_const.congr fun _ => rfl
                    · exact (continuous_const.sub continuous_subtype_val).congr fun _ => rfl)
                  source' := by ext i; fin_cases i <;> simp
                  target' := by ext i; fin_cases i <;> simp [hy1] }, ?_⟩
        intro t h; have := congrFun h 0; simp at this; exact hy0 this
      exact (h1.trans h2).trans h3
  have _ := hne_s
  exact isConnected_iff_connectedSpace.mp hpc.isConnected
private lemma neg_punctured_cont :
    Continuous (fun x : PuncturedR2 => (⟨-x.val, neg_ne_zero.mpr x.property⟩ : PuncturedR2)) :=
  Continuous.subtype_mk continuous_subtype_val.neg _

private lemma antipodal_isOpenMap : IsOpenMap (Quotient.mk antipodalSetoid) := by
  apply isOpen_quotient_mk_of_open_sat
  intro U hU
  have heq : { y : PuncturedR2 | ∃ u ∈ U, antipodalSetoid.r y u } =
      U ∪ (fun y : PuncturedR2 => ⟨-y.val, neg_ne_zero.mpr y.property⟩) ⁻¹' U := by
    ext y
    constructor
    · rintro ⟨u, hu, h | h⟩
      · left; exact Subtype.ext h ▸ hu
      · right; show (⟨-y.val, _⟩ : PuncturedR2) ∈ U
        have : (⟨-y.val, neg_ne_zero.mpr y.property⟩ : PuncturedR2) = u := by
          apply Subtype.ext; change -y.val = u.val; rw [h, neg_neg]
        rwa [this]
    · rintro (hy | hy)
      · exact ⟨y, hy, Or.inl rfl⟩
      · exact ⟨⟨-y.val, neg_ne_zero.mpr y.property⟩, hy, Or.inr (neg_neg y.val).symm⟩
  rw [heq]
  exact hU.union (hU.preimage neg_punctured_cont)

private lemma lorentzQuot2_t2 : T2Space LorentzQuot2 := by
  constructor
  intro x y hxy
  refine Quotient.inductionOn₂ x y (fun a b hne => ?_) hxy
  have h1 : a.val ≠ b.val := fun e => hne (Quotient.sound (Or.inl e))
  have h2 : a.val ≠ -b.val := fun e => hne (Quotient.sound (Or.inr e))
  let r := min (dist a.val b.val) (dist a.val (-b.val)) / 2
  have hr : 0 < r := half_pos (lt_min (dist_pos.mpr h1) (dist_pos.mpr h2))
  let Ua : Set PuncturedR2 := Subtype.val ⁻¹' Metric.ball a.val r
  let Ub : Set PuncturedR2 := Subtype.val ⁻¹' Metric.ball b.val r
  refine ⟨Quotient.mk antipodalSetoid '' Ua, Quotient.mk antipodalSetoid '' Ub,
    antipodal_isOpenMap Ua (Metric.isOpen_ball.preimage continuous_subtype_val),
    antipodal_isOpenMap Ub (Metric.isOpen_ball.preimage continuous_subtype_val),
    ⟨a, Metric.mem_ball_self hr, rfl⟩, ⟨b, Metric.mem_ball_self hr, rfl⟩, ?_⟩
  rw [Set.disjoint_iff]
  rintro _ ⟨⟨p, hp, rfl⟩, ⟨q, hq, hpq⟩⟩
  have hrel := Quotient.exact hpq
  have hp' : dist p.val a.val < r := hp
  have hq' : dist q.val b.val < r := hq
  rcases hrel with he | he
  · have hle : dist a.val b.val ≤ dist a.val p.val + dist p.val b.val := dist_triangle _ _ _
    have hqp : p.val = q.val := he.symm
    have hm : r ≤ dist a.val b.val / 2 :=
      div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    have hpb : dist p.val b.val = dist q.val b.val := by rw [hqp]
    rw [dist_comm a.val p.val, hpb] at hle
    linarith [hp', hq']
  · have hle : dist a.val (-b.val) ≤ dist a.val p.val + dist p.val (-b.val) :=
      dist_triangle _ _ _
    have hpn : dist p.val (-b.val) = dist q.val b.val := by
      rw [show p.val = -q.val by rw [he, neg_neg], dist_neg_neg]
    rw [dist_comm a.val p.val, hpn] at hle
    have hm : r ≤ dist a.val (-b.val) / 2 :=
      div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    linarith [hp', hq']

private lemma lorentzQuot2_secondCountable : SecondCountableTopology LorentzQuot2 :=
  secondCountable_of_isOpenQuotient (Quotient.mk antipodalSetoid) continuous_quotient_mk'
    antipodal_isOpenMap Quotient.mk_surjective

private lemma lorentzQuot2_connected : ConnectedSpace LorentzQuot2 := by
  let _ := puncturedR2_connected
  rw [connectedSpace_iff_univ, ← Set.image_univ_of_surjective Quotient.mk_surjective]
  exact isConnected_univ.image _ continuous_quotient_mk'.continuousOn

private lemma neg_isSO11 : IsSO 1 1 (-1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [etaMatrix, sigSign, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [Matrix.det_fin_two]

private lemma one_isSO (p q : ℕ) : IsSO p q (1 : Matrix (Fin (p + q)) (Fin (p + q)) ℝ) := by
  exact ⟨by simp, by simp⟩

private lemma u11_isSpin : IsSpin 1 1 (clE 1 1 0 * clE 1 1 1) := by
  refine ⟨[(eVec 1 1 0, eVec 1 1 1)], ?_, ?_⟩
  · intro uv huv
    simp only [List.mem_singleton] at huv; subst huv
    constructor
    · left; rw [sigForm_11]; simp [eVec]
    · right; rw [sigForm_11]; simp [eVec]
  · simp [prodPairs, clE]

private lemma u11_sq : (clE 1 1 0 * clE 1 1 1) * (clE 1 1 0 * clE 1 1 1) = 1 := by
  have hsw := clE_swap 1 1 (fin2_0_ne_1)
  calc (clE 1 1 0 * clE 1 1 1) * (clE 1 1 0 * clE 1 1 1)
      = clE 1 1 0 * (clE 1 1 1 * clE 1 1 0) * clE 1 1 1 := by noncomm_ring
    _ = -(clE 1 1 0 * clE 1 1 0) * (clE 1 1 1 * clE 1 1 1) := by rw [hsw]; noncomm_ring
    _ = 1 := by rw [clE11_0_sq, clE11_1_sq]; simp

private lemma u11_covers_neg :
    CoversMatrix 1 1 (clE 1 1 0 * clE 1 1 1) (-1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  intro v
  have hsw := clE_swap 1 1 (fin2_0_ne_1)
  have h0 : (clE 1 1 0 * clE 1 1 1) * clE 1 1 0 = -(clE 1 1 0 * (clE 1 1 0 * clE 1 1 1)) := by
    calc (clE 1 1 0 * clE 1 1 1) * clE 1 1 0
        = clE 1 1 0 * (clE 1 1 1 * clE 1 1 0) := by noncomm_ring
      _ = -(clE 1 1 0 * (clE 1 1 0 * clE 1 1 1)) := by rw [hsw]; noncomm_ring
  have h1 : (clE 1 1 0 * clE 1 1 1) * clE 1 1 1 = -(clE 1 1 1 * (clE 1 1 0 * clE 1 1 1)) := by
    calc (clE 1 1 0 * clE 1 1 1) * clE 1 1 1
        = clE 1 1 0 * (clE 1 1 1 * clE 1 1 1) := by noncomm_ring
      _ = -(clE 1 1 1 * clE 1 1 0) * clE 1 1 1 := by rw [hsw]; noncomm_ring
      _ = -(clE 1 1 1 * (clE 1 1 0 * clE 1 1 1)) := by noncomm_ring
  rw [Matrix.neg_mulVec, Matrix.one_mulVec, map_neg, neg_mul, ι_decomp_11 v]
  simp only [mul_add, add_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, h0, h1,
    smul_neg, neg_add]

private def prodSignInv (x : LorentzQuot2) : ℝ :=
  Quotient.liftOn x (fun p => p.val 0 * p.val 1) (fun a b h => by
    rcases h with e | e
    · rw [e]
    · simp [e])

private lemma prodSignInv_cont : Continuous prodSignInv :=
  continuous_quot_lift _ (((continuous_apply 0).comp continuous_subtype_val).mul
    ((continuous_apply 1).comp continuous_subtype_val))

private noncomputable def lorentzQuot2_chart (i : Fin 2) :
    OpenPartialHomeomorph LorentzQuot2 (Fin 2 → ℝ) :=
  sectionChart (Quotient.mk antipodalSetoid) continuous_quotient_mk' antipodal_isOpenMap
    { v : Fin 2 → ℝ | 0 < v i }
    (isOpen_lt continuous_const (continuous_apply i))
    (fun v => if h : v ≠ 0 then ⟨v, h⟩ else
      ⟨![1, 0], by intro e; have := congrFun e 0; simp at this⟩)
    (by
      intro v hv
      have hvne : v ≠ 0 := fun e => by rw [e] at hv; simp at hv
      have hU : IsOpen { w : Fin 2 → ℝ | w ≠ 0 } := isOpen_ne
      apply ContinuousAt.continuousWithinAt
      have hev : (fun w : Fin 2 → ℝ =>
          if h : w ≠ 0 then (⟨w, h⟩ : PuncturedR2) else ⟨![1, 0], by
            intro e; have := congrFun e 0; simp at this⟩) =ᶠ[nhds v]
          (fun w => if h : w ≠ 0 then ⟨w, h⟩ else ⟨![1, 0], by
            intro e; have := congrFun e 0; simp at this⟩) := Filter.EventuallyEq.rfl
      rw [ContinuousAt, nhds_induced, Filter.tendsto_comap_iff]
      refine (continuous_id.continuousAt (x := v)).congr ?_
      filter_upwards [hU.mem_nhds hvne] with w hw
      simp [hw])
    (by
      intro U hU hUW
      rw [isOpen_induced_iff]
      refine ⟨U, hU, ?_⟩
      ext p
      constructor
      · intro hp
        have hpne : p.val ≠ 0 := p.property
        exact ⟨p.val, hp, by simp [hpne]⟩
      · rintro ⟨w, hwU, hwp⟩
        have hwne : w ≠ 0 := fun e => by
          have := hUW hwU; rw [e] at this; simp at this
        have : w = p.val := by
          have := congrArg Subtype.val hwp; simpa [hwne] using this
        show p.val ∈ U; rwa [← this])
    (by
      intro u hu v hv heq
      have hune : u ≠ 0 := fun e => by rw [e] at hu; simp at hu
      have hvne : v ≠ 0 := fun e => by rw [e] at hv; simp at hv
      simp only [dif_pos hune, dif_pos hvne] at heq
      rcases Quotient.exact heq with e | e
      · exact e
      · exfalso
        have : u i = -v i := congrFun e i
        linarith [show 0 < u i from hu, show 0 < v i from hv])

private lemma lorentzQuot2_chart_pos (i : Fin 2) {x : LorentzQuot2}
    (hx : x ∈ (lorentzQuot2_chart i).source) : 0 < lorentzQuot2_chart i x i :=
  (lorentzQuot2_chart i).map_source hx

private lemma lorentzQuot2_chart_ne (i : Fin 2) {x : LorentzQuot2}
    (hx : x ∈ (lorentzQuot2_chart i).source) : lorentzQuot2_chart i x ≠ 0 := by
  intro e; have := lorentzQuot2_chart_pos i hx; rw [e] at this; simp at this

private lemma lorentzQuot2_chart_mk (i : Fin 2) {x : LorentzQuot2}
    (hx : x ∈ (lorentzQuot2_chart i).source) :
    Quotient.mk antipodalSetoid ⟨lorentzQuot2_chart i x, lorentzQuot2_chart_ne i hx⟩ = x := by
  have hinv : (lorentzQuot2_chart i).symm (lorentzQuot2_chart i x) = x :=
    (lorentzQuot2_chart i).left_inv hx
  have hne := lorentzQuot2_chart_ne i hx
  have hdef : (lorentzQuot2_chart i).symm (lorentzQuot2_chart i x) =
      Quotient.mk antipodalSetoid ⟨lorentzQuot2_chart i x, hne⟩ := by
    change Quotient.mk antipodalSetoid (if h : lorentzQuot2_chart i x ≠ 0 then
      ⟨lorentzQuot2_chart i x, h⟩ else _) = _
    rw [dif_pos hne]
  exact hdef.symm.trans hinv

private lemma lorentzQuot2_prodSign_ne {i j : Fin 2} (hij : i ≠ j) {x : LorentzQuot2}
    (hi : x ∈ (lorentzQuot2_chart i).source) (hj : x ∈ (lorentzQuot2_chart j).source) :
    prodSignInv x ≠ 0 := by
  have hpi := lorentzQuot2_chart_pos i hi
  have hpj := lorentzQuot2_chart_pos j hj
  have hqi := lorentzQuot2_chart_mk i hi
  have hqj := lorentzQuot2_chart_mk j hj
  have hrel := Quotient.exact (hqi.trans hqj.symm)
  have hnzj : lorentzQuot2_chart i x j ≠ 0 := by
    rcases hrel with e | e
    · have := congrFun e j; linarith
    · have := congrFun e j; simp only [Pi.neg_apply] at this; linarith
  rw [← hqi]
  change lorentzQuot2_chart i x 0 * lorentzQuot2_chart i x 1 ≠ 0
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact mul_ne_zero (ne_of_gt hpi) hnzj
  · exact mul_ne_zero hnzj (ne_of_gt hpi)
  · exact absurd rfl hij

private noncomputable def lorentzQuot2_struct : FlatSpinStructure 1 1 LorentzQuot2 :=
  let g10 : LorentzQuot2 → CliffordAlgebra (sigForm 1 1) :=
    fun x => if 0 < prodSignInv x then 1 else clE 1 1 0 * clE 1 1 1
  let A10 : LorentzQuot2 → Matrix (Fin 2) (Fin 2) ℝ :=
    fun x => if 0 < prodSignInv x then 1 else -1
  { Idx := Fin 2
    chart := lorentzQuot2_chart
    cover := by
      intro x
      refine Quotient.inductionOn x (fun p => ?_)
      by_cases h0 : p.val 0 ≠ 0
      · refine ⟨0, ?_⟩
        rcases lt_or_gt_of_ne h0 with hn | hp
        · refine ⟨-p.val, by show 0 < (-p.val) 0; simp; linarith, ?_⟩
          simp only [Function.comp_apply, dif_pos (neg_ne_zero.mpr p.property)]
          exact Quotient.sound (Or.inr rfl)
        · refine ⟨p.val, hp, ?_⟩
          simp only [Function.comp_apply, dif_pos p.property]
      · push Not at h0
        have h1 : p.val 1 ≠ 0 :=
          fun e => p.property (by ext k; fin_cases k <;> [exact h0; exact e])
        refine ⟨1, ?_⟩
        rcases lt_or_gt_of_ne h1 with hn | hp
        · refine ⟨-p.val, by show 0 < (-p.val) 1; simp; linarith, ?_⟩
          simp only [Function.comp_apply, dif_pos (neg_ne_zero.mpr p.property)]
          exact Quotient.sound (Or.inr rfl)
        · refine ⟨p.val, hp, ?_⟩
          simp only [Function.comp_apply, dif_pos p.property]
    transLin := fun j i x => if i = j then 1 else A10 x
    transVec := fun _ _ _ => 0
    transLin_isSO := fun i j x _ _ => by
      by_cases h : i = j
      · simp [h, one_isSO]
      · simp only [if_neg h, A10]; split_ifs <;> [exact one_isSO 1 1; exact neg_isSO11]
    trans_local_affine := by
      intro i j x hi hj
      by_cases hij : i = j
      · subst hij
        exact ⟨(lorentzQuot2_chart i).source, (lorentzQuot2_chart i).open_source, hi,
          Set.subset_inter Set.Subset.rfl Set.Subset.rfl, fun y _ => by simp⟩
      · have hprod_ne := lorentzQuot2_prodSign_ne hij hi hj
        have hstep : ∀ y, y ∈ (lorentzQuot2_chart i).source → y ∈ (lorentzQuot2_chart j).source →
            lorentzQuot2_chart j y = (A10 y).mulVec (lorentzQuot2_chart i y) + 0 := by
          intro y hyi hyj
          have hpi := lorentzQuot2_chart_pos i hyi
          have hpj := lorentzQuot2_chart_pos j hyj
          have hqi := lorentzQuot2_chart_mk i hyi
          have hqj := lorentzQuot2_chart_mk j hyj
          have hrel := Quotient.exact (hqj.trans hqi.symm)
          have hps : prodSignInv y = lorentzQuot2_chart i y 0 * lorentzQuot2_chart i y 1 := by
            conv_lhs => rw [← hqi]
            rfl
          rw [add_zero]
          simp only [A10, hps]
          rcases hrel with e | e
          · have hej : lorentzQuot2_chart i y j = lorentzQuot2_chart j y j :=
              (congrFun e j).symm
            have hposj : 0 < lorentzQuot2_chart i y j := hej ▸ hpj
            have hpos : 0 < lorentzQuot2_chart i y 0 * lorentzQuot2_chart i y 1 := by
              fin_cases i <;> fin_cases j
              · exact absurd rfl hij
              · exact mul_pos hpi hposj
              · exact mul_pos hposj hpi
              · exact absurd rfl hij
            rw [if_pos hpos, Matrix.one_mulVec]; exact e
          · have hej : lorentzQuot2_chart i y j = -lorentzQuot2_chart j y j := by
              have h := congrFun e j; simp only [Pi.neg_apply] at h; linarith
            have hnegj : lorentzQuot2_chart i y j ≤ 0 := by linarith
            have hneg : ¬ (0 < lorentzQuot2_chart i y 0 * lorentzQuot2_chart i y 1) := by
              push Not
              fin_cases i <;> fin_cases j
              · exact absurd rfl hij
              · exact mul_nonpos_of_nonneg_of_nonpos hpi.le hnegj
              · exact mul_nonpos_of_nonpos_of_nonneg hnegj hpi.le
              · exact absurd rfl hij
            rw [if_neg hneg, Matrix.neg_mulVec, Matrix.one_mulVec]; exact e
        rcases lt_or_gt_of_ne hprod_ne with hn | hp
        · refine ⟨(lorentzQuot2_chart i).source ∩ (lorentzQuot2_chart j).source ∩
              prodSignInv ⁻¹' Set.Iio 0,
            ((lorentzQuot2_chart i).open_source.inter (lorentzQuot2_chart j).open_source).inter
              (isOpen_Iio.preimage prodSignInv_cont),
            ⟨⟨hi, hj⟩, hn⟩, Set.inter_subset_left, ?_⟩
          intro y ⟨⟨hyi, hyj⟩, hyn⟩
          have hyn' : prodSignInv y < 0 := hyn
          simp only [if_neg hij]
          have hA : A10 x = A10 y := by simp [A10, not_lt.mpr hyn'.le, not_lt.mpr hn.le]
          rw [hA]; exact hstep y hyi hyj
        · refine ⟨(lorentzQuot2_chart i).source ∩ (lorentzQuot2_chart j).source ∩
              prodSignInv ⁻¹' Set.Ioi 0,
            ((lorentzQuot2_chart i).open_source.inter (lorentzQuot2_chart j).open_source).inter
              (isOpen_Ioi.preimage prodSignInv_cont),
            ⟨⟨hi, hj⟩, hp⟩, Set.inter_subset_left, ?_⟩
          intro y ⟨⟨hyi, hyj⟩, hyp⟩
          have hyp' : 0 < prodSignInv y := hyp
          simp only [if_neg hij]
          have hA : A10 x = A10 y := by simp [A10, hyp', hp]
          rw [hA]; exact hstep y hyi hyj
    spinCocycle := fun j i x => if i = j then 1 else g10 x
    spinCocycle_isSpin := fun i j x _ _ => by
      by_cases h : i = j
      · simp [h]; exact ⟨[], by simp, by simp [prodPairs]⟩
      · simp only [if_neg h, g10]; split_ifs
        · exact ⟨[], by simp, by simp [prodPairs]⟩
        · exact u11_isSpin
    spinCocycle_covers := fun i j x _ _ => by
      by_cases h : i = j
      · simp [h]; intro v; simp
      · simp only [if_neg h, g10, A10]; split_ifs
        · exact fun v => by simp
        · exact u11_covers_neg
    spinCocycle_locally_const := by
      intro i j x hi hj
      by_cases hij : i = j
      · subst hij
        exact ⟨(lorentzQuot2_chart i).source, (lorentzQuot2_chart i).open_source, hi,
          Set.subset_inter Set.Subset.rfl Set.Subset.rfl, fun _ _ => by simp⟩
      · have hprod_ne := lorentzQuot2_prodSign_ne hij hi hj
        rcases lt_or_gt_of_ne hprod_ne with hn | hp
        · refine ⟨(lorentzQuot2_chart i).source ∩ (lorentzQuot2_chart j).source ∩
              prodSignInv ⁻¹' Set.Iio 0,
            ((lorentzQuot2_chart i).open_source.inter (lorentzQuot2_chart j).open_source).inter
              (isOpen_Iio.preimage prodSignInv_cont),
            ⟨⟨hi, hj⟩, hn⟩, Set.inter_subset_left, ?_⟩
          intro y ⟨_, hyn⟩
          have hyn' : prodSignInv y < 0 := hyn
          simp [g10, not_lt.mpr hyn'.le, not_lt.mpr hn.le]
        · refine ⟨(lorentzQuot2_chart i).source ∩ (lorentzQuot2_chart j).source ∩
              prodSignInv ⁻¹' Set.Ioi 0,
            ((lorentzQuot2_chart i).open_source.inter (lorentzQuot2_chart j).open_source).inter
              (isOpen_Ioi.preimage prodSignInv_cont),
            ⟨⟨hi, hj⟩, hp⟩, Set.inter_subset_left, ?_⟩
          intro y ⟨_, hyp⟩
          have hyp' : 0 < prodSignInv y := hyp
          simp [g10, hyp', hp]
    spinCocycle_refl := fun i _ _ => by simp
    spinCocycle_comp := fun i j k x _ _ _ => by
      fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [g10]
      · split_ifs <;> [simp; exact u11_sq]
      · split_ifs <;> [simp; exact u11_sq] }

private lemma lorentzQuot2_finrank {K : Type} [RCLike K]
    (ρ : CliffordAlgebra (sigForm 1 1) →ₐ[ℝ] Matrix (Fin 2) (Fin 2) K) :
    Module.finrank K (parallelSpinors ρ lorentzQuot2_struct) = 1 := by
  have hp_eq : (![1, 1] : Fin 2 → ℝ) ≠ 0 := fun e => by have := congrFun e 0; simp at this
  have hp_tw : (![1, -1] : Fin 2 → ℝ) ≠ 0 := fun e => by have := congrFun e 0; simp at this
  let x_eq : LorentzQuot2 := Quotient.mk antipodalSetoid ⟨![1, 1], hp_eq⟩
  let x_tw : LorentzQuot2 := Quotient.mk antipodalSetoid ⟨![1, -1], hp_tw⟩
  have hconv : ∀ i : Fin 2, Convex ℝ (lorentzQuot2_chart i).target := by
    intro i u hu v hv a b ha hb hab
    have hu' : 0 < u i := hu; have hv' : 0 < v i := hv; show 0 < a * u i + b * v i
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hv' : 0 < v i := hv; rw [zero_add] at hab; rw [hab]; simpa using hv'
    · have : 0 < a * u i := mul_pos ha' hu'
      have : 0 ≤ b * v i := mul_nonneg hb hv'.le
      linarith
  have heq0 : x_eq ∈ (lorentzQuot2_chart 0).source :=
    ⟨![1, 1], by show (0 : ℝ) < 1; norm_num, by simp [x_eq]⟩
  have heq1 : x_eq ∈ (lorentzQuot2_chart 1).source :=
    ⟨![1, 1], by show (0 : ℝ) < 1; norm_num, by simp [x_eq]⟩
  have htw0 : x_tw ∈ (lorentzQuot2_chart 0).source :=
    ⟨![1, -1], by show (0 : ℝ) < 1; norm_num, by simp [x_tw]⟩
  have htw1 : x_tw ∈ (lorentzQuot2_chart 1).source :=
    ⟨![-1, 1], by show (0 : ℝ) < 1; norm_num, by
      have hne : (![-1, 1] : Fin 2 → ℝ) ≠ 0 := fun e => by have := congrFun e 1; simp at this
      simp only [Function.comp_apply, dif_pos hne, x_tw]
      exact Quotient.sound (Or.inr (by ext k; fin_cases k <;> simp))⟩
  obtain ⟨e⟩ := two_chart_finrank_eq ρ lorentzQuot2_struct (0 : Fin 2) (1 : Fin 2)
    (fun i : Fin 2 => by fin_cases i <;> [left; right] <;> rfl)
    (hconv 0) (hconv 1) (clE 1 1 0 * clE 1 1 1) x_eq x_tw heq0 heq1 htw0 htw1
    (by show (if (0 : Fin 2) = 1 then 1 else
      if 0 < (1 : ℝ) * 1 then 1 else clE 1 1 0 * clE 1 1 1) = 1; simp)
    (by show (if (0 : Fin 2) = 1 then 1 else
      if 0 < (1 : ℝ) * (-1) then 1 else clE 1 1 0 * clE 1 1 1) =
      clE 1 1 0 * clE 1 1 1; simp)
    (fun x _ _ => by
      by_cases hp : 0 < prodSignInv x
      · left
        show (if (0 : Fin 2) = 1 then 1 else
          if 0 < prodSignInv x then 1 else clE 1 1 0 * clE 1 1 1) = 1
        simp [hp]
      · right
        show (if (0 : Fin 2) = 1 then 1 else
          if 0 < prodSignInv x then 1 else clE 1 1 0 * clE 1 1 1) =
          clE 1 1 0 * clE 1 1 1
        simp [hp])
  rw [LinearEquiv.finrank_eq e]
  have hA : ρ (clE 1 1 0) * ρ (clE 1 1 0) = 1 := by rw [← map_mul, clE11_0_sq, map_one]
  have hH : ρ (clE 1 1 0 * clE 1 1 1) * ρ (clE 1 1 0 * clE 1 1 1) = 1 := by
    rw [← map_mul, u11_sq, map_one]
  have hAH : ρ (clE 1 1 0) * ρ (clE 1 1 0 * clE 1 1 1) =
      -(ρ (clE 1 1 0 * clE 1 1 1) * ρ (clE 1 1 0)) := by
    rw [← map_mul, ← map_mul, ← map_neg]; congr 1
    rw [← mul_assoc, clE11_0_sq, one_mul, mul_assoc, clE_swap 1 1 fin2_0_ne_1, mul_neg,
      ← mul_assoc, clE11_0_sq, one_mul, neg_neg]
  exact finrank_fixSub_eigen_pm1 hA hH hAH

end PartB

section PartC

open OMA.S_mo_107984

/-! ### Part 5a: OP's 3D Lorentzian product `ℝ^{1,1}_* / ℤ₂ × ℝ` in `(1, 2)` and `(2, 1)` -/

private def diagNeg11Pos : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![-1, -1, 1]

private def diagNegPosNeg : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![-1, 1, -1]

private lemma diagNeg11Pos_isSO : IsSO 1 2 diagNeg11Pos := by
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [diagNeg11Pos, etaMatrix, sigSign, Matrix.mul_apply, Matrix.diagonal_apply]
  · simp [diagNeg11Pos, Matrix.det_diagonal, Fin.prod_univ_three]

private lemma diagNegPosNeg_isSO : IsSO 2 1 diagNegPosNeg := by
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [diagNegPosNeg, etaMatrix, sigSign, Matrix.mul_apply, Matrix.diagonal_apply]
  · simp [diagNegPosNeg, Matrix.det_diagonal, Fin.prod_univ_three]

private lemma u12_isSpin : IsSpin 1 2 (clE 1 2 0 * clE 1 2 1) := by
  refine ⟨[(eVec 1 2 0, eVec 1 2 1)], ?_, by simp [prodPairs, clE]⟩
  intro uv huv; simp only [List.mem_singleton] at huv; subst huv
  exact ⟨Or.inl (by rw [sigForm_12]; simp [eVec]), Or.inr (by rw [sigForm_12]; simp [eVec])⟩

private lemma u12_sq : (clE 1 2 0 * clE 1 2 1) * (clE 1 2 0 * clE 1 2 1) = 1 := by
  have hsw := clE_swap 1 2 fin3_0_ne_1
  calc (clE 1 2 0 * clE 1 2 1) * (clE 1 2 0 * clE 1 2 1)
      = clE 1 2 0 * (clE 1 2 1 * clE 1 2 0) * clE 1 2 1 := by noncomm_ring
    _ = -(clE 1 2 0 * clE 1 2 0) * (clE 1 2 1 * clE 1 2 1) := by rw [hsw]; noncomm_ring
    _ = 1 := by rw [clE12_0_sq, clE12_1_sq]; simp

private lemma u12_covers : CoversMatrix 1 2 (clE 1 2 0 * clE 1 2 1) diagNeg11Pos := by
  intro v
  have h01 := clE_swap 1 2 fin3_0_ne_1
  have h02 := clE_swap 1 2 fin3_0_ne_2
  have h12 := clE_swap 1 2 fin3_1_ne_2
  have h0 : (clE 1 2 0 * clE 1 2 1) * clE 1 2 0 = -(clE 1 2 0 * (clE 1 2 0 * clE 1 2 1)) := by
    calc _ = clE 1 2 0 * (clE 1 2 1 * clE 1 2 0) := by noncomm_ring
      _ = -(clE 1 2 0 * (clE 1 2 0 * clE 1 2 1)) := by rw [h01]; noncomm_ring
  have h1 : (clE 1 2 0 * clE 1 2 1) * clE 1 2 1 = -(clE 1 2 1 * (clE 1 2 0 * clE 1 2 1)) := by
    calc _ = clE 1 2 0 * (clE 1 2 1 * clE 1 2 1) := by noncomm_ring
      _ = -(clE 1 2 1 * clE 1 2 0) * clE 1 2 1 := by rw [h01]; noncomm_ring
      _ = -(clE 1 2 1 * (clE 1 2 0 * clE 1 2 1)) := by noncomm_ring
  have h2 : (clE 1 2 0 * clE 1 2 1) * clE 1 2 2 = clE 1 2 2 * (clE 1 2 0 * clE 1 2 1) := by
    calc _ = clE 1 2 0 * (clE 1 2 1 * clE 1 2 2) := by noncomm_ring
      _ = clE 1 2 0 * (-(clE 1 2 2 * clE 1 2 1)) := by
          rw [show clE 1 2 1 * clE 1 2 2 = -(clE 1 2 2 * clE 1 2 1) by rw [h12]; simp]
      _ = -(clE 1 2 0 * clE 1 2 2) * clE 1 2 1 := by noncomm_ring
      _ = (clE 1 2 2 * clE 1 2 0) * clE 1 2 1 := by
          rw [show clE 1 2 0 * clE 1 2 2 = -(clE 1 2 2 * clE 1 2 0) by rw [h02]; simp]; simp
      _ = clE 1 2 2 * (clE 1 2 0 * clE 1 2 1) := by noncomm_ring
  have hmv : diagNeg11Pos.mulVec v = ![-v 0, -v 1, v 2] := by
    ext k; fin_cases k <;>
      simp [diagNeg11Pos, Matrix.mulVec, dotProduct, Matrix.diagonal_apply]
  rw [hmv, ι_decomp_12 v, ι_decomp_12 ![-v 0, -v 1, v 2]]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, neg_smul, mul_add, add_mul,
    Algebra.mul_smul_comm, Algebra.smul_mul_assoc, h0, h1, h2, smul_neg, neg_mul]

private lemma u21_isSpin : IsSpin 2 1 (clE 2 1 0 * clE 2 1 2) := by
  refine ⟨[(eVec 2 1 0, eVec 2 1 2)], ?_, by simp [prodPairs, clE]⟩
  intro uv huv; simp only [List.mem_singleton] at huv; subst huv
  exact ⟨Or.inl (by rw [sigForm_21]; simp [eVec]), Or.inr (by rw [sigForm_21]; simp [eVec])⟩

private lemma u21_sq : (clE 2 1 0 * clE 2 1 2) * (clE 2 1 0 * clE 2 1 2) = 1 := by
  have hsw := clE_swap 2 1 fin3_0_ne_2
  calc (clE 2 1 0 * clE 2 1 2) * (clE 2 1 0 * clE 2 1 2)
      = clE 2 1 0 * (clE 2 1 2 * clE 2 1 0) * clE 2 1 2 := by noncomm_ring
    _ = -(clE 2 1 0 * clE 2 1 0) * (clE 2 1 2 * clE 2 1 2) := by rw [hsw]; noncomm_ring
    _ = 1 := by rw [clE21_0_sq, clE21_2_sq]; simp

private lemma u21_covers : CoversMatrix 2 1 (clE 2 1 0 * clE 2 1 2) diagNegPosNeg := by
  intro v
  have h01 := clE_swap 2 1 fin3_0_ne_1
  have h02 := clE_swap 2 1 fin3_0_ne_2
  have h12 := clE_swap 2 1 fin3_1_ne_2
  have h0 : (clE 2 1 0 * clE 2 1 2) * clE 2 1 0 = -(clE 2 1 0 * (clE 2 1 0 * clE 2 1 2)) := by
    calc _ = clE 2 1 0 * (clE 2 1 2 * clE 2 1 0) := by noncomm_ring
      _ = -(clE 2 1 0 * (clE 2 1 0 * clE 2 1 2)) := by rw [h02]; noncomm_ring
  have h2 : (clE 2 1 0 * clE 2 1 2) * clE 2 1 2 = -(clE 2 1 2 * (clE 2 1 0 * clE 2 1 2)) := by
    calc _ = clE 2 1 0 * (clE 2 1 2 * clE 2 1 2) := by noncomm_ring
      _ = -(clE 2 1 2 * clE 2 1 0) * clE 2 1 2 := by rw [h02]; noncomm_ring
      _ = -(clE 2 1 2 * (clE 2 1 0 * clE 2 1 2)) := by noncomm_ring
  have h1 : (clE 2 1 0 * clE 2 1 2) * clE 2 1 1 = clE 2 1 1 * (clE 2 1 0 * clE 2 1 2) := by
    calc _ = clE 2 1 0 * (clE 2 1 2 * clE 2 1 1) := by noncomm_ring
      _ = -(clE 2 1 0 * clE 2 1 1) * clE 2 1 2 := by rw [h12]; noncomm_ring
      _ = (clE 2 1 1 * clE 2 1 0) * clE 2 1 2 := by
          rw [show clE 2 1 0 * clE 2 1 1 = -(clE 2 1 1 * clE 2 1 0) by rw [h01]; simp]; simp
      _ = clE 2 1 1 * (clE 2 1 0 * clE 2 1 2) := by noncomm_ring
  have hmv : diagNegPosNeg.mulVec v = ![-v 0, v 1, -v 2] := by
    ext k; fin_cases k <;>
      simp [diagNegPosNeg, Matrix.mulVec, dotProduct, Matrix.diagonal_apply]
  rw [hmv, ι_decomp_21 v, ι_decomp_21 ![-v 0, v 1, -v 2]]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, neg_smul, mul_add, add_mul,
    Algebra.mul_smul_comm, Algebra.smul_mul_assoc, h0, h1, h2, smul_neg, neg_mul]

private def homeoR2xR_12 : ((Fin 2 → ℝ) × ℝ) ≃ₜ (Fin 3 → ℝ) where
  toFun p := ![p.1 0, p.1 1, p.2]
  invFun v := (![v 0, v 1], v 2)
  left_inv p := by ext k <;> [fin_cases k <;> simp; simp]
  right_inv v := by ext k; fin_cases k <;> simp
  continuous_toFun := continuous_pi (fun k => by
    fin_cases k
    · exact ((continuous_apply 0).comp continuous_fst).congr fun _ => rfl
    · exact ((continuous_apply 1).comp continuous_fst).congr fun _ => rfl
    · exact continuous_snd.congr fun _ => rfl)
  continuous_invFun := Continuous.prodMk
    (continuous_pi (fun k => by
      fin_cases k <;> [exact continuous_apply 0; exact continuous_apply 1]))
    (continuous_apply 2)

private def homeoR2xR_21 : ((Fin 2 → ℝ) × ℝ) ≃ₜ (Fin 3 → ℝ) where
  toFun p := ![p.1 0, p.2, p.1 1]
  invFun v := (![v 0, v 2], v 1)
  left_inv p := by ext k <;> [fin_cases k <;> simp; simp]
  right_inv v := by ext k; fin_cases k <;> simp
  continuous_toFun := continuous_pi (fun k => by
    fin_cases k
    · exact ((continuous_apply 0).comp continuous_fst).congr fun _ => rfl
    · exact continuous_snd.congr fun _ => rfl
    · exact ((continuous_apply 1).comp continuous_fst).congr fun _ => rfl)
  continuous_invFun := Continuous.prodMk
    (continuous_pi (fun k => by
      fin_cases k <;> [exact continuous_apply 0; exact continuous_apply 2]))
    (continuous_apply 1)

private noncomputable def lorentzQuot3_struct12 : FlatSpinStructure 1 2 LorentzQuot3 :=
  let ch : Fin 2 → OpenPartialHomeomorph LorentzQuot3 (Fin 3 → ℝ) := fun i =>
    ((lorentzQuot2_chart i).prod (OpenPartialHomeomorph.refl ℝ)).transHomeomorph homeoR2xR_12
  let g10 : LorentzQuot3 → CliffordAlgebra (sigForm 1 2) :=
    fun x => if 0 < prodSignInv x.1 then 1 else clE 1 2 0 * clE 1 2 1
  let A10 : LorentzQuot3 → Matrix (Fin 3) (Fin 3) ℝ :=
    fun x => if 0 < prodSignInv x.1 then 1 else diagNeg11Pos
  { Idx := Fin 2
    chart := ch
    cover := fun x => by
      rcases lorentzQuot2_struct.cover x.1 with ⟨i, hi⟩
      exact ⟨i, hi, Set.mem_univ _⟩
    transLin := fun j i x => if i = j then 1 else A10 x
    transVec := fun _ _ _ => 0
    transLin_isSO := fun i j x _ _ => by
      by_cases h : i = j
      · simp [h, one_isSO]
      · simp only [if_neg h, A10]; split_ifs <;> [exact one_isSO 1 2; exact diagNeg11Pos_isSO]
    trans_local_affine := fun i j x hi hj => by
      rcases lorentzQuot2_struct.trans_local_affine i j x.1 hi.1 hj.1 with
        ⟨U, hUo, hxU, hUs, hUaff⟩
      refine ⟨U ×ˢ Set.univ, hUo.prod isOpen_univ, ⟨hxU, trivial⟩,
        fun y hy => ⟨⟨(hUs hy.1).1, trivial⟩, ⟨(hUs hy.1).2, trivial⟩⟩, ?_⟩
      intro y hy
      have ha := hUaff y.1 hy.1
      change homeoR2xR_12 (lorentzQuot2_chart j y.1, y.2) =
        (if i = j then 1 else A10 x).mulVec (homeoR2xR_12 (lorentzQuot2_chart i y.1, y.2)) + 0
      rw [add_zero]
      by_cases hij : i = j
      · subst hij; simp
      · simp only [if_neg hij, A10]
        dsimp only [lorentzQuot2_struct] at ha
        rw [if_neg hij] at ha
        rw [add_zero] at ha
        split_ifs at ha ⊢ with hp
        · rw [Matrix.one_mulVec] at ha ⊢; rw [ha]
        · rw [Matrix.neg_mulVec, Matrix.one_mulVec] at ha
          ext k; fin_cases k <;>
            simp [homeoR2xR_12, diagNeg11Pos, Matrix.mulVec, dotProduct,
              Matrix.diagonal_apply, ha]
    spinCocycle := fun j i x => if i = j then 1 else g10 x
    spinCocycle_isSpin := fun i j x _ _ => by
      by_cases h : i = j
      · simp [h]; exact ⟨[], by simp, by simp [prodPairs]⟩
      · simp only [if_neg h, g10]; split_ifs
        · exact ⟨[], by simp, by simp [prodPairs]⟩
        · exact u12_isSpin
    spinCocycle_covers := fun i j x _ _ => by
      by_cases h : i = j
      · simp [h]; intro v; simp
      · simp only [if_neg h, g10, A10]; split_ifs; · exact fun v => by simp
        · exact u12_covers
    spinCocycle_locally_const := fun i j x hi hj => by
      rcases lorentzQuot2_struct.spinCocycle_locally_const i j x.1 hi.1 hj.1 with
        ⟨U, hUo, hxU, hUs, hUc⟩
      refine ⟨U ×ˢ Set.univ, hUo.prod isOpen_univ, ⟨hxU, trivial⟩,
        fun y hy => ⟨⟨(hUs hy.1).1, trivial⟩, ⟨(hUs hy.1).2, trivial⟩⟩, ?_⟩
      intro y hy
      by_cases hij : i = j
      · simp [hij]
      · have hbase := hUc y.1 hy.1
        change (if i = j then _ else if 0 < prodSignInv y.1 then 1 else clE 1 1 0 * clE 1 1 1) =
          (if i = j then _ else if 0 < prodSignInv x.1 then 1 else clE 1 1 0 * clE 1 1 1) at hbase
        simp only [if_neg hij] at hbase ⊢
        simp only [g10]
        by_cases hpy : 0 < prodSignInv y.1 <;> by_cases hpx : 0 < prodSignInv x.1 <;>
          simp [hpy, hpx] at hbase ⊢
        · exfalso
          have h11 := congrArg (fun z => (rep11R z) 0 0) hbase
          simp [rep11R, clE, eVec, Matrix.mul_apply] at h11
          norm_num at h11
        · exfalso
          have h11 := congrArg (fun z => (rep11R z) 0 0) hbase
          simp [rep11R, clE, eVec, Matrix.mul_apply] at h11
          norm_num at h11
    spinCocycle_refl := fun i _ _ => by simp
    spinCocycle_comp := fun i j k x _ _ _ => by
      fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [g10]
      · split_ifs <;> [simp; exact u12_sq]
      · split_ifs <;> [simp; exact u12_sq] }

private noncomputable def lorentzQuot3_struct21 : FlatSpinStructure 2 1 LorentzQuot3 :=
  let ch : Fin 2 → OpenPartialHomeomorph LorentzQuot3 (Fin 3 → ℝ) := fun i =>
    ((lorentzQuot2_chart i).prod (OpenPartialHomeomorph.refl ℝ)).transHomeomorph homeoR2xR_21
  let g10 : LorentzQuot3 → CliffordAlgebra (sigForm 2 1) :=
    fun x => if 0 < prodSignInv x.1 then 1 else clE 2 1 0 * clE 2 1 2
  let A10 : LorentzQuot3 → Matrix (Fin 3) (Fin 3) ℝ :=
    fun x => if 0 < prodSignInv x.1 then 1 else diagNegPosNeg
  { Idx := Fin 2
    chart := ch
    cover := fun x => by
      rcases lorentzQuot2_struct.cover x.1 with ⟨i, hi⟩
      exact ⟨i, hi, Set.mem_univ _⟩
    transLin := fun j i x => if i = j then 1 else A10 x
    transVec := fun _ _ _ => 0
    transLin_isSO := fun i j x _ _ => by
      by_cases h : i = j
      · simp [h, one_isSO]
      · simp only [if_neg h, A10]; split_ifs <;> [exact one_isSO 2 1; exact diagNegPosNeg_isSO]
    trans_local_affine := fun i j x hi hj => by
      rcases lorentzQuot2_struct.trans_local_affine i j x.1 hi.1 hj.1 with
        ⟨U, hUo, hxU, hUs, hUaff⟩
      refine ⟨U ×ˢ Set.univ, hUo.prod isOpen_univ, ⟨hxU, trivial⟩,
        fun y hy => ⟨⟨(hUs hy.1).1, trivial⟩, ⟨(hUs hy.1).2, trivial⟩⟩, ?_⟩
      intro y hy
      have ha := hUaff y.1 hy.1
      change homeoR2xR_21 (lorentzQuot2_chart j y.1, y.2) =
        (if i = j then 1 else A10 x).mulVec (homeoR2xR_21 (lorentzQuot2_chart i y.1, y.2)) + 0
      rw [add_zero]
      by_cases hij : i = j
      · subst hij; simp
      · simp only [if_neg hij, A10]
        dsimp only [lorentzQuot2_struct] at ha
        rw [if_neg hij] at ha
        rw [add_zero] at ha
        split_ifs at ha ⊢ with hp
        · rw [Matrix.one_mulVec] at ha ⊢; rw [ha]
        · rw [Matrix.neg_mulVec, Matrix.one_mulVec] at ha
          ext k; fin_cases k <;>
            simp [homeoR2xR_21, diagNegPosNeg, Matrix.mulVec, dotProduct,
              Matrix.diagonal_apply, ha]
    spinCocycle := fun j i x => if i = j then 1 else g10 x
    spinCocycle_isSpin := fun i j x _ _ => by
      by_cases h : i = j
      · simp [h]; exact ⟨[], by simp, by simp [prodPairs]⟩
      · simp only [if_neg h, g10]; split_ifs
        · exact ⟨[], by simp, by simp [prodPairs]⟩
        · exact u21_isSpin
    spinCocycle_covers := fun i j x _ _ => by
      by_cases h : i = j
      · simp [h]; intro v; simp
      · simp only [if_neg h, g10, A10]; split_ifs; · exact fun v => by simp
        · exact u21_covers
    spinCocycle_locally_const := fun i j x hi hj => by
      rcases lorentzQuot2_struct.spinCocycle_locally_const i j x.1 hi.1 hj.1 with
        ⟨U, hUo, hxU, hUs, hUc⟩
      refine ⟨U ×ˢ Set.univ, hUo.prod isOpen_univ, ⟨hxU, trivial⟩,
        fun y hy => ⟨⟨(hUs hy.1).1, trivial⟩, ⟨(hUs hy.1).2, trivial⟩⟩, ?_⟩
      intro y hy
      by_cases hij : i = j
      · simp [hij]
      · have hbase := hUc y.1 hy.1
        change (if i = j then _ else if 0 < prodSignInv y.1 then 1 else clE 1 1 0 * clE 1 1 1) =
          (if i = j then _ else if 0 < prodSignInv x.1 then 1 else clE 1 1 0 * clE 1 1 1) at hbase
        simp only [if_neg hij] at hbase ⊢
        simp only [g10]
        by_cases hpy : 0 < prodSignInv y.1 <;> by_cases hpx : 0 < prodSignInv x.1 <;>
          simp [hpy, hpx] at hbase ⊢
        · exfalso
          have h11 := congrArg (fun z => (rep11R z) 0 0) hbase
          simp [rep11R, clE, eVec, Matrix.mul_apply] at h11
          norm_num at h11
        · exfalso
          have h11 := congrArg (fun z => (rep11R z) 0 0) hbase
          simp [rep11R, clE, eVec, Matrix.mul_apply] at h11
          norm_num at h11
    spinCocycle_refl := fun i _ _ => by simp
    spinCocycle_comp := fun i j k x _ _ _ => by
      fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [g10]
      · split_ifs <;> [simp; exact u21_sq]
      · split_ifs <;> [simp; exact u21_sq] }

/-! ### Part 5b: Complete, oriented, time-oriented `ℝ^{1,2} / ℤ` and `ℝ^{2,1} / ℤ` -/

private def paraLin12 (k : ℤ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let r : ℝ := k
  !![1 + 2 * r ^ 2, -(2 * r ^ 2), -(2 * r);
     2 * r ^ 2, 1 - 2 * r ^ 2, -(2 * r);
     -(2 * r), 2 * r, 1]

private noncomputable def paraVec12 (k : ℤ) : Fin 3 → ℝ :=
  let r : ℝ := k
  ![r * (r - 1) * (2 * r - 1) / 3 + r,
    r * (r - 1) * (2 * r - 1) / 3,
    -(r * (r - 1))]

private lemma paraLin12_isSOPlus (k : ℤ) : IsSOPlusFirst 2 (paraLin12 k) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [paraLin12, etaMatrix, sigSign, Matrix.mul_apply, Matrix.diagonal_apply,
        Fin.sum_univ_three] <;> ring
  · simp [paraLin12, Matrix.det_fin_three]; ring
  · simp [paraLin12]; positivity

private noncomputable def paraAction12 : FreeAffineAction 1 2 (Multiplicative ℤ) where
  lin g := paraLin12 (Multiplicative.toAdd g)
  vec g := paraVec12 (Multiplicative.toAdd g)
  isSO g := (paraLin12_isSOPlus _).1
  act_one x := by
    ext i; fin_cases i <;>
      simp [paraLin12, paraVec12, dotProduct, Fin.sum_univ_three]
  act_mul g h x := by
    have hadd : Multiplicative.toAdd (g * h) =
        Multiplicative.toAdd g + Multiplicative.toAdd h := rfl
    rw [hadd]
    ext i; fin_cases i <;>
      simp [paraLin12, paraVec12, dotProduct, Fin.sum_univ_three] <;> ring
  free g x hx := by
    have h0 := congrFun hx 0
    have h1 := congrFun hx 1
    simp [paraLin12, paraVec12, dotProduct, Fin.sum_univ_three] at h0 h1
    have hk : ((Multiplicative.toAdd g : ℤ) : ℝ) = 0 := by linarith [h0, h1]
    have hk' : Multiplicative.toAdd g = 0 := Int.cast_eq_zero.mp hk
    exact Multiplicative.toAdd.injective hk'

private noncomputable def paraSpin12 (k : ℤ) : CliffordAlgebra (sigForm 1 2) :=
  1 + (k : ℝ) • ((clE 1 2 0 + clE 1 2 1) * clE 1 2 2)

private lemma n12_sq :
    ((clE 1 2 0 + clE 1 2 1) * clE 1 2 2) * ((clE 1 2 0 + clE 1 2 1) * clE 1 2 2) = 0 := by
  have h01 := clE_swap 1 2 fin3_0_ne_1
  have h02 := clE_swap 1 2 fin3_0_ne_2
  have h12 := clE_swap 1 2 fin3_1_ne_2
  have hn2 : (clE 1 2 0 + clE 1 2 1) * (clE 1 2 0 + clE 1 2 1) = 0 := by
    calc _ = clE 1 2 0 * clE 1 2 0 + clE 1 2 0 * clE 1 2 1 + clE 1 2 1 * clE 1 2 0 +
            clE 1 2 1 * clE 1 2 1 := by noncomm_ring
      _ = 1 + clE 1 2 0 * clE 1 2 1 + -(clE 1 2 0 * clE 1 2 1) + -1 := by
          rw [clE12_0_sq, clE12_1_sq, h01]
      _ = 0 := by abel
  have hcomm : clE 1 2 2 * (clE 1 2 0 + clE 1 2 1) =
      -((clE 1 2 0 + clE 1 2 1) * clE 1 2 2) := by
    calc clE 1 2 2 * (clE 1 2 0 + clE 1 2 1)
        = clE 1 2 2 * clE 1 2 0 + clE 1 2 2 * clE 1 2 1 := by noncomm_ring
      _ = -(clE 1 2 0 * clE 1 2 2) + -(clE 1 2 1 * clE 1 2 2) := by rw [h02, h12]
      _ = -((clE 1 2 0 + clE 1 2 1) * clE 1 2 2) := by noncomm_ring
  calc _ = (clE 1 2 0 + clE 1 2 1) * (clE 1 2 2 * (clE 1 2 0 + clE 1 2 1)) * clE 1 2 2 := by
            noncomm_ring
    _ = -((clE 1 2 0 + clE 1 2 1) * (clE 1 2 0 + clE 1 2 1)) * (clE 1 2 2 * clE 1 2 2) := by
            rw [hcomm]; noncomm_ring
    _ = 0 := by rw [hn2]; simp

private lemma paraSpin12_isSpinPlus (k : ℤ) : IsSpinPlus 1 2 (paraSpin12 k) := by
  have h02 := clE_swap 1 2 fin3_0_ne_2
  have h12 := clE_swap 1 2 fin3_1_ne_2
  let r : ℝ := k
  let v : Fin 3 → ℝ := ![-r, -r, -1]
  have hv_unit : isUnitVec 1 2 v := Or.inr (by rw [sigForm_12]; simp [v])
  have he2_unit : isUnitVec 1 2 (eVec 1 2 2) := Or.inr (by rw [sigForm_12]; simp [eVec])
  have hfac : clE 1 2 2 * CliffordAlgebra.ι (sigForm 1 2) v = paraSpin12 k := by
    rw [ι_decomp_12 v]
    have hv0 : v 0 = -r := rfl
    have hv1 : v 1 = -r := rfl
    have hv2 : v 2 = -1 := rfl
    rw [hv0, hv1, hv2]
    simp only [neg_smul, one_smul, mul_add, mul_neg, Algebra.mul_smul_comm,
      h02, h12, clE12_2_sq, neg_neg, paraSpin12, r, add_mul, smul_add, smul_neg]
    module
  refine ⟨⟨[(eVec 1 2 2, v)], fun uv huv => ?_, ?_⟩, ?_⟩
  · simp only [List.mem_singleton] at huv; subst huv; exact ⟨he2_unit, hv_unit⟩
  · simp only [prodPairs, mul_one]; exact hfac.symm
  · have hrev : CliffordAlgebra.reverse (paraSpin12 k) =
        1 - (k : ℝ) • ((clE 1 2 0 + clE 1 2 1) * clE 1 2 2) := by
      dsimp only [paraSpin12]
      rw [map_add, CliffordAlgebra.reverse.map_one, map_smul, CliffordAlgebra.reverse.map_mul,
        map_add, clE, clE, clE, CliffordAlgebra.reverse_ι, CliffordAlgebra.reverse_ι,
        CliffordAlgebra.reverse_ι]
      change 1 + (k : ℝ) • (clE 1 2 2 * (clE 1 2 0 + clE 1 2 1)) =
        1 - (k : ℝ) • ((clE 1 2 0 + clE 1 2 1) * clE 1 2 2)
      rw [mul_add, h02, h12, show -(clE 1 2 0 * clE 1 2 2) + -(clE 1 2 1 * clE 1 2 2) =
        -((clE 1 2 0 + clE 1 2 1) * clE 1 2 2) by rw [add_mul]; abel, smul_neg, sub_eq_add_neg]
    rw [hrev, paraSpin12]
    have hN0 : ((clE 1 2 0 + clE 1 2 1) * clE 1 2 2) *
        ((clE 1 2 0 + clE 1 2 1) * clE 1 2 2) = 0 := n12_sq
    generalize (clE 1 2 0 + clE 1 2 1) * clE 1 2 2 = N at hN0 ⊢
    simp only [mul_sub, add_mul, one_mul, mul_one, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm, hN0, smul_zero, add_zero, add_sub_cancel_right]

private lemma paraSpin12_covers (k : ℤ) : CoversMatrix 1 2 (paraSpin12 k) (paraLin12 k) := by
  intro v
  have h01 := clE_swap 1 2 fin3_0_ne_1
  have h02 := clE_swap 1 2 fin3_0_ne_2
  have h12 := clE_swap 1 2 fin3_1_ne_2
  set n := clE 1 2 0 + clE 1 2 1
  let r : ℝ := (k : ℝ)
  have hn2 : n * n = 0 := by
    dsimp only [n]
    rw [add_mul, mul_add, mul_add, clE12_0_sq, clE12_1_sq, h01]; abel
  have he2n : clE 1 2 2 * n = -(n * clE 1 2 2) := by
    simp only [n, mul_add, add_mul, h02, h12]; abel
  have hne2_e2 : (n * clE 1 2 2) * clE 1 2 2 = -n := by
    rw [mul_assoc, clE12_2_sq, mul_neg, mul_one]
  have he2_ne2 : clE 1 2 2 * (n * clE 1 2 2) = n := by
    rw [← mul_assoc, he2n, neg_mul, mul_assoc, clE12_2_sq, mul_neg, mul_one, neg_neg]
  have hn_ne2 : n * (n * clE 1 2 2) = 0 := by rw [← mul_assoc, hn2, zero_mul]
  have hne2_n : (n * clE 1 2 2) * n = 0 := by
    rw [mul_assoc, he2n, mul_neg, ← mul_assoc, hn2, zero_mul, neg_zero]
  have h0_ne2 : clE 1 2 0 * (n * clE 1 2 2) = (1 + clE 1 2 0 * clE 1 2 1) * clE 1 2 2 := by
    simp only [n, mul_add, add_mul, clE12_0_sq, ← mul_assoc, one_mul]
  have hne2_0 : (n * clE 1 2 2) * clE 1 2 0 = -(1 - clE 1 2 0 * clE 1 2 1) * clE 1 2 2 := by
    calc (n * clE 1 2 2) * clE 1 2 0 = n * (clE 1 2 2 * clE 1 2 0) := by noncomm_ring
      _ = -(n * clE 1 2 0) * clE 1 2 2 := by rw [h02]; noncomm_ring
      _ = -(1 - clE 1 2 0 * clE 1 2 1) * clE 1 2 2 := by
          congr 1; simp only [n, add_mul, clE12_0_sq, h01, sub_eq_add_neg]
  have h1_ne2 : clE 1 2 1 * (n * clE 1 2 2) = -(1 + clE 1 2 0 * clE 1 2 1) * clE 1 2 2 := by
    calc clE 1 2 1 * (n * clE 1 2 2) = (clE 1 2 1 * n) * clE 1 2 2 := by noncomm_ring
      _ = -(1 + clE 1 2 0 * clE 1 2 1) * clE 1 2 2 := by
          congr 1; simp only [n, mul_add, clE12_1_sq, h01]; abel
  have hne2_1 : (n * clE 1 2 2) * clE 1 2 1 = (1 - clE 1 2 0 * clE 1 2 1) * clE 1 2 2 := by
    calc (n * clE 1 2 2) * clE 1 2 1 = n * (clE 1 2 2 * clE 1 2 1) := by noncomm_ring
      _ = -(n * clE 1 2 1) * clE 1 2 2 := by rw [h12]; noncomm_ring
      _ = (1 - clE 1 2 0 * clE 1 2 1) * clE 1 2 2 := by
          congr 1; simp only [n, add_mul, clE12_1_sq]; abel
  have hne2_0' : (n * clE 1 2 2) * clE 1 2 0 =
      -clE 1 2 2 + (clE 1 2 0 * clE 1 2 1) * clE 1 2 2 := by
    rw [hne2_0, neg_sub, sub_mul, one_mul]; abel
  have h0_ne2' : clE 1 2 0 * (n * clE 1 2 2) =
      clE 1 2 2 + (clE 1 2 0 * clE 1 2 1) * clE 1 2 2 := by
    rw [h0_ne2, add_mul, one_mul]
  have hne2_1' : (n * clE 1 2 2) * clE 1 2 1 =
      clE 1 2 2 - (clE 1 2 0 * clE 1 2 1) * clE 1 2 2 := by
    rw [hne2_1, sub_mul, one_mul]
  have h1_ne2' : clE 1 2 1 * (n * clE 1 2 2) =
      -clE 1 2 2 - (clE 1 2 0 * clE 1 2 1) * clE 1 2 2 := by
    rw [h1_ne2, neg_mul, add_mul, one_mul]; abel
  have hb0 : paraSpin12 k * clE 1 2 0 =
      (clE 1 2 0 + (2 * r ^ 2) • n - (2 * r) • clE 1 2 2) * paraSpin12 k := by
    change (1 + r • (n * clE 1 2 2)) * clE 1 2 0 = _ * (1 + r • (n * clE 1 2 2))
    simp only [sub_eq_add_neg, add_mul, mul_add, one_mul, mul_one,
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm, neg_mul,
      hne2_0', h0_ne2', hn_ne2, he2_ne2, smul_zero, add_zero, smul_add, smul_neg]
    module
  have hb1 : paraSpin12 k * clE 1 2 1 =
      (clE 1 2 1 - (2 * r ^ 2) • n + (2 * r) • clE 1 2 2) * paraSpin12 k := by
    change (1 + r • (n * clE 1 2 2)) * clE 1 2 1 = _ * (1 + r • (n * clE 1 2 2))
    simp only [sub_eq_add_neg, add_mul, mul_add, one_mul, mul_one,
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm, neg_mul,
      hne2_1', h1_ne2', hn_ne2, he2_ne2, smul_zero, smul_add, smul_neg]
    module
  have hb2 : paraSpin12 k * clE 1 2 2 = (clE 1 2 2 - (2 * r) • n) * paraSpin12 k := by
    change (1 + r • (n * clE 1 2 2)) * clE 1 2 2 = _ * (1 + r • (n * clE 1 2 2))
    simp only [sub_eq_add_neg, add_mul, mul_add, one_mul, mul_one,
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm, neg_mul,
      hne2_e2, he2_ne2, hn_ne2, smul_zero, smul_neg]
    module
  rw [ι_decomp_12 v, ι_decomp_12 ((paraLin12 k).mulVec v)]
  simp only [mul_add, Algebra.mul_smul_comm, hb0, hb1, hb2]
  rw [← Algebra.smul_mul_assoc, ← Algebra.smul_mul_assoc, ← Algebra.smul_mul_assoc,
    ← add_mul, ← add_mul]
  congr 1
  have hm0 : (paraLin12 k).mulVec v 0 =
      (1 + 2 * r ^ 2) * v 0 - 2 * r ^ 2 * v 1 - 2 * r * v 2 := by
    change ∑ j : Fin 3, paraLin12 k 0 j * v j = _; rw [Fin.sum_univ_three]
    simp [paraLin12, r]; ring
  have hm1 : (paraLin12 k).mulVec v 1 =
      2 * r ^ 2 * v 0 + (1 - 2 * r ^ 2) * v 1 - 2 * r * v 2 := by
    change ∑ j : Fin 3, paraLin12 k 1 j * v j = _; rw [Fin.sum_univ_three]
    simp [paraLin12, r]; ring
  have hm2 : (paraLin12 k).mulVec v 2 = -(2 * r) * v 0 + 2 * r * v 1 + v 2 := by
    change ∑ j : Fin 3, paraLin12 k 2 j * v j = _; rw [Fin.sum_univ_three]
    simp [paraLin12, r]
  rw [hm0, hm1, hm2]
  dsimp only [n, r]
  simp only [sub_eq_add_neg, smul_add, smul_neg]
  module

private noncomputable def paraLift12 : SpinLift paraAction12 where
  lift g := paraSpin12 (Multiplicative.toAdd g)
  isSpin g := (paraSpin12_isSpinPlus _).1
  covers g := paraSpin12_covers _
  map_one := by simp [paraSpin12]
  map_mul g h := by
    have hadd : Multiplicative.toAdd (g * h) =
        Multiplicative.toAdd g + Multiplicative.toAdd h := rfl
    rw [hadd]
    let N := (clE 1 2 0 + clE 1 2 1) * clE 1 2 2
    change 1 + ((Multiplicative.toAdd g + Multiplicative.toAdd h : ℤ) : ℝ) • N =
      (1 + ((Multiplicative.toAdd g : ℤ) : ℝ) • N) * (1 + ((Multiplicative.toAdd h : ℤ) : ℝ) • N)
    have hN0 : N * N = 0 := n12_sq
    simp only [add_mul, mul_add, one_mul, mul_one, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm, hN0, smul_zero, add_zero, Int.cast_add, add_smul, add_assoc]

private lemma nilp12_nonzero (ρ : CliffordAlgebra (sigForm 1 2) →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℂ) :
    ρ ((clE 1 2 0 + clE 1 2 1) * clE 1 2 2) ≠ 0 := by
  intro hz
  have hsum : ρ (clE 1 2 0 + clE 1 2 1) = 0 := by
    have := congrArg (fun M => M * ρ (clE 1 2 2)) hz
    rw [zero_mul, ← map_mul, mul_assoc, clE12_2_sq, mul_neg, mul_one, map_neg, neg_eq_zero] at this
    exact this
  rw [map_add] at hsum
  have h1 : ρ (clE 1 2 1) = -ρ (clE 1 2 0) := eq_neg_of_add_eq_zero_right hsum
  have hsq1 : ρ (clE 1 2 1) * ρ (clE 1 2 1) = -1 := by
    rw [← map_mul, clE12_1_sq, map_neg, map_one]
  have hsq0 : ρ (clE 1 2 0) * ρ (clE 1 2 0) = 1 := by
    rw [← map_mul, clE12_0_sq, map_one]
  rw [h1, neg_mul, mul_neg, neg_neg, hsq0] at hsq1
  have h00 := congrFun (congrFun hsq1 0) 0
  simp at h00
  have hre := congrArg Complex.re h00
  norm_num at hre

/-! ### Generic slab-quotient topology & 2-chart FlatSpinStructure for shift actions -/

private lemma mat_mulVec_cont {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    Continuous M.mulVec :=
  continuous_pi fun _ => continuous_finsetSum Finset.univ fun j _ =>
    continuous_const.mul (continuous_apply j)

private lemma shift_orbit_isOpenMap {p q : ℕ} (A : FreeAffineAction p q (Multiplicative ℤ)) :
    IsOpenMap (Quotient.mk (orbitSetoid A)) := by
  apply isOpen_quotient_mk_of_open_sat
  intro U hU
  have heq : { y : Fin (p + q) → ℝ | ∃ u ∈ U, (orbitSetoid A).r y u } =
      ⋃ g : Multiplicative ℤ, (fun y => (A.lin g).mulVec y + A.vec g) ⁻¹' U := by
    ext y; constructor
    · rintro ⟨u, hu, g, hg⟩
      exact Set.mem_iUnion.mpr ⟨g, show (A.lin g).mulVec y + A.vec g ∈ U from hg.symm ▸ hu⟩
    · intro hy; rcases Set.mem_iUnion.mp hy with ⟨g, hg⟩; exact ⟨_, hg, g, rfl⟩
  rw [heq]
  apply isOpen_iUnion; intro g
  apply hU.preimage
  exact (mat_mulVec_cont (A.lin g)).add continuous_const

private lemma shift_orbit_t2 {p q : ℕ} (A : FreeAffineAction p q (Multiplicative ℤ))
    (coord : (Fin (p + q) → ℝ) → ℝ) (hcoord_cont : Continuous coord)
    (hcoord_shift : ∀ (g : Multiplicative ℤ) x,
      coord ((A.lin g).mulVec x + A.vec g) = coord x + ((Multiplicative.toAdd g : ℤ) : ℝ)) :
    T2Space (OrbitSpace A) := by
  constructor
  intro a b hab
  refine Quotient.inductionOn₂ a b (fun x y hne => ?_) hab
  have hact_cont : ∀ g : Multiplicative ℤ,
      Continuous (fun z => (A.lin g).mulVec z + A.vec g) := fun g =>
    (mat_mulVec_cont (A.lin g)).add continuous_const
  by_cases hint : ∃ k : ℤ, coord y - coord x = (k : ℝ)
  · rcases hint with ⟨k, hk⟩
    let g0 : Multiplicative ℤ := Multiplicative.ofAdd k
    let x' := (A.lin g0).mulVec x + A.vec g0
    have hcx' : coord x' = coord y := by
      have := hcoord_shift g0 x
      simp only [g0, toAdd_ofAdd] at this
      linarith
    have hx'ne : x' ≠ y := fun e => hne (Quotient.sound ⟨g0, e⟩)
    let r := dist x' y / 2
    have hr : 0 < r := half_pos (dist_pos.mpr hx'ne)
    let U : Set (Fin (p + q) → ℝ) :=
      Metric.ball x' r ∩ coord ⁻¹' Metric.ball (coord y) (1 / 4)
    let V : Set (Fin (p + q) → ℝ) :=
      Metric.ball y r ∩ coord ⁻¹' Metric.ball (coord y) (1 / 4)
    have hUo : IsOpen U :=
      Metric.isOpen_ball.inter (Metric.isOpen_ball.preimage hcoord_cont)
    have hVo : IsOpen V :=
      Metric.isOpen_ball.inter (Metric.isOpen_ball.preimage hcoord_cont)
    refine ⟨Quotient.mk (orbitSetoid A) '' U, Quotient.mk (orbitSetoid A) '' V,
      shift_orbit_isOpenMap A U hUo, shift_orbit_isOpenMap A V hVo,
      ⟨x', ⟨Metric.mem_ball_self hr, by
        show coord x' ∈ Metric.ball (coord y) (1 / 4)
        rw [hcx']; exact Metric.mem_ball_self (by norm_num)⟩,
        Quotient.sound ⟨g0⁻¹, by
          have := (A.act_mul g0⁻¹ g0 x).symm
          rw [inv_mul_cancel, A.act_one] at this; exact this⟩⟩,
      ⟨y, ⟨Metric.mem_ball_self hr, Metric.mem_ball_self (by norm_num)⟩, rfl⟩, ?_⟩
    rw [Set.disjoint_iff]
    rintro _ ⟨⟨u, hu, rfl⟩, ⟨v, hv, huv⟩⟩
    rcases Quotient.exact huv with ⟨g, hg⟩
    have hcs : coord v + ((Multiplicative.toAdd g : ℤ) : ℝ) = coord u := by
      rw [← hg, hcoord_shift]
    have hdu : |coord u - coord y| < 1 / 4 := by
      simpa [Real.dist_eq] using hu.2
    have hdv : |coord v - coord y| < 1 / 4 := by
      simpa [Real.dist_eq] using hv.2
    have habs : |((Multiplicative.toAdd g : ℤ) : ℝ)| < 1 := by
      have : ((Multiplicative.toAdd g : ℤ) : ℝ) = (coord u - coord y) - (coord v - coord y) := by
        linarith
      rw [this]
      calc |(coord u - coord y) - (coord v - coord y)|
          ≤ |coord u - coord y| + |coord v - coord y| := abs_sub _ _
        _ < 1 / 4 + 1 / 4 := add_lt_add hdu hdv
        _ < 1 := by norm_num
    have hg0 : Multiplicative.toAdd g = 0 := by
      have h1 := abs_lt.mp habs
      have h2 : (-1 : ℤ) < Multiplicative.toAdd g := by exact_mod_cast h1.1
      have h3 : Multiplicative.toAdd g < (1 : ℤ) := by exact_mod_cast h1.2
      omega
    have hg1 : g = 1 := Multiplicative.toAdd.injective hg0
    rw [hg1, A.act_one] at hg
    have hd : dist x' y ≤ dist x' u + dist v y := by
      have htri := dist_triangle x' v y
      rwa [show dist x' v = dist x' u from congrArg (dist x') hg] at htri
    rw [dist_comm x' u] at hd
    have hu1 : dist u x' < r := hu.1
    have hv1 : dist v y < r := hv.1
    have hr_eq : 2 * r = dist x' y := by dsimp only [r]; ring
    linarith
  · push Not at hint
    let d := coord y - coord x
    let k := ⌊d⌋
    have hlt1 : (k : ℝ) < d := lt_of_le_of_ne (Int.floor_le d) (fun e => hint k e.symm)
    have hlt2 : d < (k : ℝ) + 1 := Int.lt_floor_add_one d
    let ε := min (d - k) (k + 1 - d) / 2
    have hε : 0 < ε := half_pos (lt_min (by linarith) (by linarith))
    let U := coord ⁻¹' Metric.ball (coord x) ε
    let V := coord ⁻¹' Metric.ball (coord y) ε
    refine ⟨Quotient.mk (orbitSetoid A) '' U, Quotient.mk (orbitSetoid A) '' V,
      shift_orbit_isOpenMap A U (Metric.isOpen_ball.preimage hcoord_cont),
      shift_orbit_isOpenMap A V (Metric.isOpen_ball.preimage hcoord_cont),
      ⟨x, Metric.mem_ball_self hε, rfl⟩, ⟨y, Metric.mem_ball_self hε, rfl⟩, ?_⟩
    rw [Set.disjoint_iff]
    rintro _ ⟨⟨u, hu, rfl⟩, ⟨v, hv, huv⟩⟩
    rcases Quotient.exact huv with ⟨g, hg⟩
    have hcs : coord v + ((Multiplicative.toAdd g : ℤ) : ℝ) = coord u := by
      rw [← hg, hcoord_shift]
    have hdu : |coord u - coord x| < ε := Real.dist_eq (coord u) (coord x) ▸ hu
    have hdv : |coord v - coord y| < ε := Real.dist_eq (coord v) (coord y) ▸ hv
    have hdiff : |d + ((Multiplicative.toAdd g : ℤ) : ℝ)| < 2 * ε := by
      have : d + ((Multiplicative.toAdd g : ℤ) : ℝ) =
          (coord u - coord x) - (coord v - coord y) := by
        linarith
      rw [this]
      calc |(coord u - coord x) - (coord v - coord y)|
          ≤ |coord u - coord x| + |coord v - coord y| := abs_sub _ _
        _ < ε + ε := add_lt_add hdu hdv
        _ = 2 * ε := by ring
    have h2ε1 : 2 * ε ≤ d - k := by
      have := min_le_left (d - k) (k + 1 - d); dsimp only [ε]; linarith
    have h2ε2 : 2 * ε ≤ k + 1 - d := by
      have := min_le_right (d - k) (k + 1 - d); dsimp only [ε]; linarith
    have hb := abs_lt.mp hdiff
    have hlo : ((-k - 1 : ℤ) : ℝ) < ((Multiplicative.toAdd g : ℤ) : ℝ) := by
      push_cast; linarith
    have hhi : ((Multiplicative.toAdd g : ℤ) : ℝ) < ((-k : ℤ) : ℝ) := by
      push_cast; linarith
    have hlo' : -k - 1 < Multiplicative.toAdd g := Int.cast_lt.mp hlo
    have hhi' : Multiplicative.toAdd g < -k := Int.cast_lt.mp hhi
    omega

private noncomputable def shift_slab_struct {p q : ℕ}
    (A : FreeAffineAction p q (Multiplicative ℤ))
    (L : SpinLift A)
    (coord : (Fin (p + q) → ℝ) →ₗ[ℝ] ℝ)
    (hcoord_shift : ∀ (g : Multiplicative ℤ) x,
      coord ((A.lin g).mulVec x + A.vec g) = coord x + ((Multiplicative.toAdd g : ℤ) : ℝ)) :
    FlatSpinStructure p q (OrbitSpace A) :=
  let hcc : Continuous coord := by
    have heq : (coord : (Fin (p + q) → ℝ) → ℝ) =
        fun v => ∑ i : Fin (p + q), v i * coord (Pi.single i 1) := by
      funext v; conv_lhs => rw [pi_eq_sum_univ v]
      simp only [map_sum, map_smul, smul_eq_mul]
      congr 1; ext i; congr 2; ext j; simp [Pi.single_apply, eq_comm]
    rw [heq]
    exact continuous_finsetSum Finset.univ fun i _ =>
      (continuous_apply i).mul continuous_const
  let hopen := shift_orbit_isOpenMap A
  let W : Fin 2 → Set (Fin (p + q) → ℝ) := fun i =>
    if i = 0 then { v | -(1 / 4 : ℝ) < coord v ∧ coord v < 3 / 4 }
    else { v | (1 / 4 : ℝ) < coord v ∧ coord v < 5 / 4 }
  have hW_open : ∀ i, IsOpen (W i) := fun i => by
    fin_cases i
    · exact (isOpen_lt continuous_const hcc).inter (isOpen_lt hcc continuous_const)
    · exact (isOpen_lt continuous_const hcc).inter (isOpen_lt hcc continuous_const)
  have hW_inj : ∀ i, ∀ u ∈ W i, ∀ v ∈ W i,
      Quotient.mk (orbitSetoid A) u = Quotient.mk (orbitSetoid A) v → u = v := by
    intro i u hu v hv heq
    rcases Quotient.exact heq with ⟨g, hg⟩
    have hcs : coord u + ((Multiplicative.toAdd g : ℤ) : ℝ) = coord v := by
      rw [← hg, hcoord_shift]
    have hlt : |((Multiplicative.toAdd g : ℤ) : ℝ)| < 1 := by
      rw [show ((Multiplicative.toAdd g : ℤ) : ℝ) = coord v - coord u by linarith, abs_lt]
      fin_cases i
      · have hu' : -(1 / 4 : ℝ) < coord u ∧ coord u < 3 / 4 := hu
        have hv' : -(1 / 4 : ℝ) < coord v ∧ coord v < 3 / 4 := hv
        constructor <;> linarith
      · have hu' : (1 / 4 : ℝ) < coord u ∧ coord u < 5 / 4 := hu
        have hv' : (1 / 4 : ℝ) < coord v ∧ coord v < 5 / 4 := hv
        constructor <;> linarith
    have hg0 : Multiplicative.toAdd g = 0 := by
      have hb := abs_lt.mp hlt
      have h1 : (-1 : ℤ) < Multiplicative.toAdd g := by exact_mod_cast hb.1
      have h2 : Multiplicative.toAdd g < 1 := by exact_mod_cast hb.2
      omega
    rw [show g = 1 from Multiplicative.toAdd.injective hg0, A.act_one] at hg
    exact hg
  let ch : Fin 2 → OpenPartialHomeomorph (OrbitSpace A) (Fin (p + q) → ℝ) := fun i =>
    sectionChart (Quotient.mk (orbitSetoid A)) continuous_quotient_mk' hopen
      (W i) (hW_open i) id continuousOn_id (fun U hU _ => by simpa using hU) (hW_inj i)
  let g1 : Multiplicative ℤ := Multiplicative.ofAdd 1
  let kOf : Fin 2 → Fin 2 → OrbitSpace A → Multiplicative ℤ := fun j i x =>
    if i = j then 1
    else if i = 0 then
      if (1 / 4 : ℝ) < coord (ch 0 x) then 1 else g1
    else
      if (3 / 4 : ℝ) < coord (ch 1 x) then g1⁻¹ else 1
  have hch_mk : ∀ i x, x ∈ (ch i).source → Quotient.mk (orbitSetoid A) (ch i x) = x :=
    fun i x hx => (ch i).left_inv hx
  have hstep : ∀ i j x (hi : x ∈ (ch i).source) (hj : x ∈ (ch j).source),
      ch j x = (A.lin (kOf j i x)).mulVec (ch i x) + A.vec (kOf j i x) := by
    intro i j x hi hj
    have hmi : ch i x ∈ W i := (ch i).map_source hi
    have hmj : ch j x ∈ W j := (ch j).map_source hj
    rcases Quotient.exact ((hch_mk i x hi).trans (hch_mk j x hj).symm) with ⟨g, hg⟩
    have hcs : coord (ch i x) + ((Multiplicative.toAdd g : ℤ) : ℝ) = coord (ch j x) := by
      rw [← hg, hcoord_shift]
    have hkeq : kOf j i x = g := by
      fin_cases i <;> fin_cases j
      · simp only [kOf, ite_true]
        have := hW_inj 0 _ hmi _ hmj ((hch_mk 0 x hi).trans (hch_mk 0 x hj).symm)
        rw [this] at hg; exact (A.free g _ hg).symm
      · change (if (1 / 4 : ℝ) < coord (ch 0 x) then 1 else g1) = g
        have hmi' : -(1 / 4 : ℝ) < coord (ch 0 x) ∧ coord (ch 0 x) < 3 / 4 := hmi
        have hmj' : (1 / 4 : ℝ) < coord (ch 1 x) ∧ coord (ch 1 x) < 5 / 4 := hmj
        have hcs' : coord (ch 0 x) + ((Multiplicative.toAdd g : ℤ) : ℝ) = coord (ch 1 x) := hcs
        split_ifs with hq
        · have h1 : (-1 : ℤ) < Multiplicative.toAdd g := Int.cast_lt.mp
            (by push_cast; linarith : ((-1 : ℤ) : ℝ) < ((Multiplicative.toAdd g : ℤ) : ℝ))
          have h2 : Multiplicative.toAdd g < 1 := Int.cast_lt.mp
            (by push_cast; linarith : ((Multiplicative.toAdd g : ℤ) : ℝ) < ((1 : ℤ) : ℝ))
          exact Multiplicative.toAdd.injective (show (0 : ℤ) = Multiplicative.toAdd g by omega)
        · push Not at hq
          have h1 : (0 : ℤ) < Multiplicative.toAdd g := Int.cast_lt.mp
            (by push_cast; linarith : ((0 : ℤ) : ℝ) < ((Multiplicative.toAdd g : ℤ) : ℝ))
          have h2 : Multiplicative.toAdd g < 2 := Int.cast_lt.mp
            (by push_cast; linarith : ((Multiplicative.toAdd g : ℤ) : ℝ) < ((2 : ℤ) : ℝ))
          exact Multiplicative.toAdd.injective (show (1 : ℤ) = Multiplicative.toAdd g by omega)
      · change (if (3 / 4 : ℝ) < coord (ch 1 x) then g1⁻¹ else 1) = g
        have hmi' : (1 / 4 : ℝ) < coord (ch 1 x) ∧ coord (ch 1 x) < 5 / 4 := hmi
        have hmj' : -(1 / 4 : ℝ) < coord (ch 0 x) ∧ coord (ch 0 x) < 3 / 4 := hmj
        have hcs' : coord (ch 1 x) + ((Multiplicative.toAdd g : ℤ) : ℝ) = coord (ch 0 x) := hcs
        split_ifs with hq
        · have h1 : (-2 : ℤ) < Multiplicative.toAdd g := Int.cast_lt.mp
            (by push_cast; linarith : ((-2 : ℤ) : ℝ) < ((Multiplicative.toAdd g : ℤ) : ℝ))
          have h2 : Multiplicative.toAdd g < 0 := Int.cast_lt.mp
            (by push_cast; linarith : ((Multiplicative.toAdd g : ℤ) : ℝ) < ((0 : ℤ) : ℝ))
          exact Multiplicative.toAdd.injective (show (-1 : ℤ) = Multiplicative.toAdd g by omega)
        · push Not at hq
          have h1 : (-1 : ℤ) < Multiplicative.toAdd g := Int.cast_lt.mp
            (by push_cast; linarith : ((-1 : ℤ) : ℝ) < ((Multiplicative.toAdd g : ℤ) : ℝ))
          have h2 : Multiplicative.toAdd g < 1 := Int.cast_lt.mp
            (by push_cast; linarith : ((Multiplicative.toAdd g : ℤ) : ℝ) < ((1 : ℤ) : ℝ))
          exact Multiplicative.toAdd.injective (show (0 : ℤ) = Multiplicative.toAdd g by omega)
      · simp only [kOf, ite_true]
        have := hW_inj 1 _ hmi _ hmj ((hch_mk 1 x hi).trans (hch_mk 1 x hj).symm)
        rw [this] at hg; exact (A.free g _ hg).symm
    rw [hkeq, hg]
  have hk_loc : ∀ i j x (hi : x ∈ (ch i).source) (hj : x ∈ (ch j).source),
      ∃ U : Set (OrbitSpace A), IsOpen U ∧ x ∈ U ∧ U ⊆ (ch i).source ∩ (ch j).source ∧
        ∀ y ∈ U, kOf j i y = kOf j i x := by
    intro i j x hi hj
    have hmi : ch i x ∈ W i := (ch i).map_source hi
    have hmj : ch j x ∈ W j := (ch j).map_source hj
    have hst := hstep i j x hi hj
    fin_cases i <;> fin_cases j
    · exact ⟨(ch 0).source, (ch 0).open_source, hi,
        Set.subset_inter Set.Subset.rfl Set.Subset.rfl, fun _ _ => rfl⟩
    · have hne_q : coord (ch 0 x) ≠ 1 / 4 := by
        intro heq
        have hst' : ch 1 x = (A.lin (kOf 1 0 x)).mulVec (ch 0 x) + A.vec (kOf 1 0 x) := hst
        have hcs := hcoord_shift (kOf 1 0 x) (ch 0 x)
        rw [← hst'] at hcs
        have hmj' : (1 / 4 : ℝ) < coord (ch 1 x) ∧ coord (ch 1 x) < 5 / 4 := hmj
        have hkval : kOf 1 0 x = g1 := by
          change (if (1 / 4 : ℝ) < coord (ch 0 x) then 1 else g1) = g1
          rw [heq, if_neg (lt_irrefl _)]
        rw [hkval, heq] at hcs
        have : ((Multiplicative.toAdd g1 : ℤ) : ℝ) = 1 := by simp [g1]
        linarith
      rcases lt_or_gt_of_ne hne_q with hlt | hgt
      · refine ⟨(ch 0).source ∩ (ch 1).source ∩
            ((ch 0).source ∩ ch 0 ⁻¹' (coord ⁻¹' Set.Iio (1 / 4))),
          ((ch 0).open_source.inter (ch 1).open_source).inter
            ((ch 0).continuousOn.isOpen_inter_preimage (ch 0).open_source
              (isOpen_Iio.preimage hcc)),
          ⟨⟨hi, hj⟩, ⟨hi, hlt⟩⟩, Set.inter_subset_left, ?_⟩
        intro y ⟨_, _, hylt⟩
        change (if (1 / 4 : ℝ) < coord (ch 0 y) then 1 else g1) =
          if (1 / 4 : ℝ) < coord (ch 0 x) then 1 else g1
        rw [if_neg (not_lt.mpr hylt.le), if_neg (not_lt.mpr hlt.le)]
      · refine ⟨(ch 0).source ∩ (ch 1).source ∩
            ((ch 0).source ∩ ch 0 ⁻¹' (coord ⁻¹' Set.Ioi (1 / 4))),
          ((ch 0).open_source.inter (ch 1).open_source).inter
            ((ch 0).continuousOn.isOpen_inter_preimage (ch 0).open_source
              (isOpen_Ioi.preimage hcc)),
          ⟨⟨hi, hj⟩, ⟨hi, hgt⟩⟩, Set.inter_subset_left, ?_⟩
        intro y ⟨_, _, hygt⟩
        change (if (1 / 4 : ℝ) < coord (ch 0 y) then 1 else g1) =
          if (1 / 4 : ℝ) < coord (ch 0 x) then 1 else g1
        rw [if_pos (show _ < _ from hygt), if_pos hgt]
    · have hne_q : coord (ch 1 x) ≠ 3 / 4 := by
        intro heq
        have hst' : ch 0 x = (A.lin (kOf 0 1 x)).mulVec (ch 1 x) + A.vec (kOf 0 1 x) := hst
        have hcs := hcoord_shift (kOf 0 1 x) (ch 1 x)
        rw [← hst'] at hcs
        have hmj' : -(1 / 4 : ℝ) < coord (ch 0 x) ∧ coord (ch 0 x) < 3 / 4 := hmj
        have hkval : kOf 0 1 x = 1 := by
          change (if (3 / 4 : ℝ) < coord (ch 1 x) then g1⁻¹ else 1) = 1
          rw [heq, if_neg (lt_irrefl _)]
        rw [hkval, heq] at hcs
        have : ((Multiplicative.toAdd (1 : Multiplicative ℤ) : ℤ) : ℝ) = 0 := by simp
        linarith
      rcases lt_or_gt_of_ne hne_q with hlt | hgt
      · refine ⟨(ch 1).source ∩ (ch 0).source ∩
            ((ch 1).source ∩ ch 1 ⁻¹' (coord ⁻¹' Set.Iio (3 / 4))),
          ((ch 1).open_source.inter (ch 0).open_source).inter
            ((ch 1).continuousOn.isOpen_inter_preimage (ch 1).open_source
              (isOpen_Iio.preimage hcc)),
          ⟨⟨hi, hj⟩, ⟨hi, hlt⟩⟩, Set.inter_subset_left, ?_⟩
        intro y ⟨_, _, hylt⟩
        change (if (3 / 4 : ℝ) < coord (ch 1 y) then g1⁻¹ else 1) =
          if (3 / 4 : ℝ) < coord (ch 1 x) then g1⁻¹ else 1
        rw [if_neg (not_lt.mpr hylt.le), if_neg (not_lt.mpr hlt.le)]
      · refine ⟨(ch 1).source ∩ (ch 0).source ∩
            ((ch 1).source ∩ ch 1 ⁻¹' (coord ⁻¹' Set.Ioi (3 / 4))),
          ((ch 1).open_source.inter (ch 0).open_source).inter
            ((ch 1).continuousOn.isOpen_inter_preimage (ch 1).open_source
              (isOpen_Ioi.preimage hcc)),
          ⟨⟨hi, hj⟩, ⟨hi, hgt⟩⟩, Set.inter_subset_left, ?_⟩
        intro y ⟨_, _, hygt⟩
        change (if (3 / 4 : ℝ) < coord (ch 1 y) then g1⁻¹ else 1) =
          if (3 / 4 : ℝ) < coord (ch 1 x) then g1⁻¹ else 1
        rw [if_pos (show _ < _ from hygt), if_pos hgt]
    · exact ⟨(ch 1).source, (ch 1).open_source, hi,
        Set.subset_inter Set.Subset.rfl Set.Subset.rfl, fun _ _ => rfl⟩
  { Idx := Fin 2
    chart := ch
    cover := fun x => by
      refine Quotient.inductionOn x (fun v => ?_)
      let m := ⌊coord v⌋
      let f := coord v - (m : ℝ)
      have hf0 : 0 ≤ f := sub_nonneg.mpr (Int.floor_le _)
      have hf1 : f < 1 := by linarith [Int.lt_floor_add_one (coord v)]
      let gm : Multiplicative ℤ := Multiplicative.ofAdd (-m)
      let v' := (A.lin gm).mulVec v + A.vec gm
      have hcv' : coord v' = f := by
        have := hcoord_shift gm v
        simp only [gm, toAdd_ofAdd, Int.cast_neg] at this
        linarith
      have hq : Quotient.mk (orbitSetoid A) v' = Quotient.mk (orbitSetoid A) v :=
        Quotient.sound ⟨gm⁻¹, by
          have := (A.act_mul gm⁻¹ gm v).symm
          rw [inv_mul_cancel, A.act_one] at this; exact this⟩
      by_cases hlt : f < 3 / 4
      · exact ⟨0, v', by
          show -(1 / 4 : ℝ) < coord v' ∧ coord v' < 3 / 4
          rw [hcv']; constructor <;> linarith, hq⟩
      · exact ⟨1, v', by
          show (1 / 4 : ℝ) < coord v' ∧ coord v' < 5 / 4
          rw [hcv']; constructor <;> linarith, hq⟩
    transLin := fun j i x => A.lin (kOf j i x)
    transVec := fun j i x => A.vec (kOf j i x)
    transLin_isSO := fun i j x _ _ => A.isSO _
    trans_local_affine := fun i j x hi hj => by
      rcases hk_loc i j x hi hj with ⟨U, hUo, hxU, hUs, hUk⟩
      refine ⟨U, hUo, hxU, hUs, fun y hy => ?_⟩
      rw [hstep i j y (hUs hy).1 (hUs hy).2, hUk y hy]
    spinCocycle := fun j i x => L.lift (kOf j i x)
    spinCocycle_isSpin := fun i j x _ _ => L.isSpin _
    spinCocycle_covers := fun i j x _ _ => L.covers _
    spinCocycle_locally_const := fun i j x hi hj => by
      rcases hk_loc i j x hi hj with ⟨U, hUo, hxU, hUs, hUk⟩
      exact ⟨U, hUo, hxU, hUs, fun y hy => congrArg L.lift (hUk y hy)⟩
    spinCocycle_refl := fun i x _ => by simp [kOf, L.map_one]
    spinCocycle_comp := fun i j k x hi hj hk => by
      rw [← L.map_mul]
      congr 1
      have h1 := hstep i j x hi hj
      have h2 := hstep j k x hj hk
      have h3 := hstep i k x hi hk
      have hcomb : (A.lin (kOf k j x * kOf j i x)).mulVec (ch i x) +
          A.vec (kOf k j x * kOf j i x) =
          (A.lin (kOf k i x)).mulVec (ch i x) + A.vec (kOf k i x) := by
        rw [A.act_mul, ← h1, ← h2, h3]
      have hinv := congrArg (fun z => (A.lin (kOf k i x)⁻¹).mulVec z + A.vec (kOf k i x)⁻¹) hcomb
      rw [← A.act_mul, ← A.act_mul, inv_mul_cancel, A.act_one] at hinv
      exact (eq_of_inv_mul_eq_one (A.free _ _ hinv)).symm }

end PartC

section PartD

open OMA.S_mo_107984

private lemma lorentzQuot3_12_finrank
    (ρ : CliffordAlgebra (sigForm 1 2) →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℂ) :
    Module.finrank ℂ (parallelSpinors ρ lorentzQuot3_struct12) = 1 := by
  have hp_eq : (![1, 1] : Fin 2 → ℝ) ≠ 0 := fun e => by have := congrFun e 0; simp at this
  have hp_tw : (![1, -1] : Fin 2 → ℝ) ≠ 0 := fun e => by have := congrFun e 0; simp at this
  let x_eq : LorentzQuot3 := (Quotient.mk antipodalSetoid ⟨![1, 1], hp_eq⟩, 0)
  let x_tw : LorentzQuot3 := (Quotient.mk antipodalSetoid ⟨![1, -1], hp_tw⟩, 0)
  have hconv : ∀ i : Fin 2, Convex ℝ (lorentzQuot3_struct12.chart i).target := by
    intro i u hu v hv a b ha hb hab
    have hu' : 0 < (homeoR2xR_12.symm u).1 i := by
      simpa [lorentzQuot3_struct12, lorentzQuot2_chart, sectionChart] using hu
    have hv' : 0 < (homeoR2xR_12.symm v).1 i := by
      simpa [lorentzQuot3_struct12, lorentzQuot2_chart, sectionChart] using hv
    have hpos : ∀ (r s : ℝ), 0 < r → 0 < s → 0 < a * r + b * s := by
      intro r s hr hs
      rcases eq_or_lt_of_le ha with rfl | ha'
      · rw [zero_add] at hab; rw [hab]; linarith
      · linarith [mul_pos ha' hr, mul_nonneg hb hs.le]
    have hgoal : 0 < (homeoR2xR_12.symm (a • u + b • v)).1 i := by
      fin_cases i
      · exact hpos (u 0) (v 0) hu' hv'
      · exact hpos (u 1) (v 1) hu' hv'
    simpa [lorentzQuot3_struct12, lorentzQuot2_chart, sectionChart] using hgoal
  have heq0 : x_eq ∈ (lorentzQuot3_struct12.chart (0 : Fin 2)).source :=
    ⟨⟨![1, 1], by show (0 : ℝ) < 1; norm_num, by simp [x_eq]⟩, trivial⟩
  have heq1 : x_eq ∈ (lorentzQuot3_struct12.chart (1 : Fin 2)).source :=
    ⟨⟨![1, 1], by show (0 : ℝ) < 1; norm_num, by simp [x_eq]⟩, trivial⟩
  have htw0 : x_tw ∈ (lorentzQuot3_struct12.chart (0 : Fin 2)).source :=
    ⟨⟨![1, -1], by show (0 : ℝ) < 1; norm_num, by simp [x_tw]⟩, trivial⟩
  have htw1 : x_tw ∈ (lorentzQuot3_struct12.chart (1 : Fin 2)).source :=
    ⟨⟨![-1, 1], by show (0 : ℝ) < 1; norm_num, by
      have hne : (![-1, 1] : Fin 2 → ℝ) ≠ 0 := fun e => by have := congrFun e 1; simp at this
      simp only [Function.comp_apply, dif_pos hne, x_tw]
      exact Quotient.sound (Or.inr (by ext k; fin_cases k <;> simp))⟩, trivial⟩
  obtain ⟨e⟩ := two_chart_finrank_eq ρ lorentzQuot3_struct12 (0 : Fin 2) (1 : Fin 2)
    (fun i : Fin 2 => by fin_cases i <;> [left; right] <;> rfl)
    (hconv 0) (hconv 1) (clE 1 2 0 * clE 1 2 1) x_eq x_tw heq0 heq1 htw0 htw1
    (by
      show (if (0 : Fin 2) = 1 then 1 else if 0 < (1 : ℝ) * 1 then 1 else _) = 1; simp)
    (by
      show (if (0 : Fin 2) = 1 then 1 else if 0 < (1 : ℝ) * (-1) then 1 else _) = _; simp)
    (fun x _ _ => by
      by_cases hp : 0 < prodSignInv x.1
      · left
        show (if (0 : Fin 2) = 1 then 1 else if 0 < prodSignInv x.1 then 1 else _) = 1
        simp [hp]
      · right
        show (if (0 : Fin 2) = 1 then 1 else if 0 < prodSignInv x.1 then 1 else _) = _
        simp [hp])
  rw [LinearEquiv.finrank_eq e]
  have hA : ρ (clE 1 2 0) * ρ (clE 1 2 0) = 1 := by rw [← map_mul, clE12_0_sq, map_one]
  have hH : ρ (clE 1 2 0 * clE 1 2 1) * ρ (clE 1 2 0 * clE 1 2 1) = 1 := by
    rw [← map_mul, u12_sq, map_one]
  have hAH : ρ (clE 1 2 0) * ρ (clE 1 2 0 * clE 1 2 1) =
      -(ρ (clE 1 2 0 * clE 1 2 1) * ρ (clE 1 2 0)) := by
    rw [← map_mul, ← map_mul, ← map_neg]; congr 1
    rw [← mul_assoc, clE12_0_sq, one_mul, mul_assoc, clE_swap 1 2 fin3_0_ne_1, mul_neg,
      ← mul_assoc, clE12_0_sq, one_mul, neg_neg]
  exact finrank_fixSub_eigen_pm1 hA hH hAH

private lemma lorentzQuot3_21_finrank {K : Type} [RCLike K]
    (ρ : CliffordAlgebra (sigForm 2 1) →ₐ[ℝ] Matrix (Fin 2) (Fin 2) K) :
    Module.finrank K (parallelSpinors ρ lorentzQuot3_struct21) = 1 := by
  have hp_eq : (![1, 1] : Fin 2 → ℝ) ≠ 0 := fun e => by have := congrFun e 0; simp at this
  have hp_tw : (![1, -1] : Fin 2 → ℝ) ≠ 0 := fun e => by have := congrFun e 0; simp at this
  let x_eq : LorentzQuot3 := (Quotient.mk antipodalSetoid ⟨![1, 1], hp_eq⟩, 0)
  let x_tw : LorentzQuot3 := (Quotient.mk antipodalSetoid ⟨![1, -1], hp_tw⟩, 0)
  have hconv : ∀ i : Fin 2, Convex ℝ (lorentzQuot3_struct21.chart i).target := by
    intro i u hu v hv a b ha hb hab
    have hu' : 0 < (homeoR2xR_21.symm u).1 i := by
      simpa [lorentzQuot3_struct21, lorentzQuot2_chart, sectionChart] using hu
    have hv' : 0 < (homeoR2xR_21.symm v).1 i := by
      simpa [lorentzQuot3_struct21, lorentzQuot2_chart, sectionChart] using hv
    have hpos : ∀ (r s : ℝ), 0 < r → 0 < s → 0 < a * r + b * s := by
      intro r s hr hs
      rcases eq_or_lt_of_le ha with rfl | ha'
      · rw [zero_add] at hab; rw [hab]; linarith
      · linarith [mul_pos ha' hr, mul_nonneg hb hs.le]
    have hgoal : 0 < (homeoR2xR_21.symm (a • u + b • v)).1 i := by
      fin_cases i
      · exact hpos (u 0) (v 0) hu' hv'
      · exact hpos (u 2) (v 2) hu' hv'
    simpa [lorentzQuot3_struct21, lorentzQuot2_chart, sectionChart] using hgoal
  have heq0 : x_eq ∈ (lorentzQuot3_struct21.chart (0 : Fin 2)).source :=
    ⟨⟨![1, 1], by show (0 : ℝ) < 1; norm_num, by simp [x_eq]⟩, trivial⟩
  have heq1 : x_eq ∈ (lorentzQuot3_struct21.chart (1 : Fin 2)).source :=
    ⟨⟨![1, 1], by show (0 : ℝ) < 1; norm_num, by simp [x_eq]⟩, trivial⟩
  have htw0 : x_tw ∈ (lorentzQuot3_struct21.chart (0 : Fin 2)).source :=
    ⟨⟨![1, -1], by show (0 : ℝ) < 1; norm_num, by simp [x_tw]⟩, trivial⟩
  have htw1 : x_tw ∈ (lorentzQuot3_struct21.chart (1 : Fin 2)).source :=
    ⟨⟨![-1, 1], by show (0 : ℝ) < 1; norm_num, by
      have hne : (![-1, 1] : Fin 2 → ℝ) ≠ 0 := fun e => by have := congrFun e 1; simp at this
      simp only [Function.comp_apply, dif_pos hne, x_tw]
      exact Quotient.sound (Or.inr (by ext k; fin_cases k <;> simp))⟩, trivial⟩
  obtain ⟨e⟩ := two_chart_finrank_eq ρ lorentzQuot3_struct21 (0 : Fin 2) (1 : Fin 2)
    (fun i : Fin 2 => by fin_cases i <;> [left; right] <;> rfl)
    (hconv 0) (hconv 1) (clE 2 1 0 * clE 2 1 2) x_eq x_tw heq0 heq1 htw0 htw1
    (by
      show (if (0 : Fin 2) = 1 then 1 else if 0 < (1 : ℝ) * 1 then 1 else _) = 1; simp)
    (by
      show (if (0 : Fin 2) = 1 then 1 else if 0 < (1 : ℝ) * (-1) then 1 else _) = _; simp)
    (fun x _ _ => by
      by_cases hp : 0 < prodSignInv x.1
      · left
        show (if (0 : Fin 2) = 1 then 1 else if 0 < prodSignInv x.1 then 1 else _) = 1
        simp [hp]
      · right
        show (if (0 : Fin 2) = 1 then 1 else if 0 < prodSignInv x.1 then 1 else _) = _
        simp [hp])
  rw [LinearEquiv.finrank_eq e]
  have hA : ρ (clE 2 1 0) * ρ (clE 2 1 0) = 1 := by rw [← map_mul, clE21_0_sq, map_one]
  have hH : ρ (clE 2 1 0 * clE 2 1 2) * ρ (clE 2 1 0 * clE 2 1 2) = 1 := by
    rw [← map_mul, u21_sq, map_one]
  have hAH : ρ (clE 2 1 0) * ρ (clE 2 1 0 * clE 2 1 2) =
      -(ρ (clE 2 1 0 * clE 2 1 2) * ρ (clE 2 1 0)) := by
    rw [← map_mul, ← map_mul, ← map_neg]; congr 1
    rw [← mul_assoc, clE21_0_sq, one_mul, mul_assoc, clE_swap 2 1 fin3_0_ne_2, mul_neg,
      ← mul_assoc, clE21_0_sq, one_mul, neg_neg]
  exact finrank_fixSub_eigen_pm1 hA hH hAH

/-! ### Complete, time-oriented parabolic `ℝ^{2,1} / ℤ` -/

private def paraLin21 (k : ℤ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let r : ℝ := k
  !![1 - 2 * r ^ 2, 2 * r, 2 * r ^ 2;
     -(2 * r), 1, 2 * r;
     -(2 * r ^ 2), 2 * r, 1 + 2 * r ^ 2]

private noncomputable def paraVec21 (k : ℤ) : Fin 3 → ℝ :=
  let r : ℝ := k
  ![-(r * (r - 1) * (2 * r - 1) / 3) + r,
    -(r * (r - 1)),
    -(r * (r - 1) * (2 * r - 1) / 3)]

private lemma paraLin21_isSOPlus (k : ℤ) : IsSOPlusLast 2 (paraLin21 k) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [paraLin21, etaMatrix, sigSign, Matrix.mul_apply, Matrix.diagonal_apply,
        Fin.sum_univ_three] <;> ring
  · simp [paraLin21, Matrix.det_fin_three]; ring
  · show 0 < paraLin21 k 2 2; simp [paraLin21]; positivity

private noncomputable def paraAction21 : FreeAffineAction 2 1 (Multiplicative ℤ) where
  lin g := paraLin21 (Multiplicative.toAdd g)
  vec g := paraVec21 (Multiplicative.toAdd g)
  isSO g := (paraLin21_isSOPlus _).1
  act_one x := by
    ext i; fin_cases i <;>
      simp [paraLin21, paraVec21, dotProduct, Fin.sum_univ_three]
  act_mul g h x := by
    have hadd : Multiplicative.toAdd (g * h) =
        Multiplicative.toAdd g + Multiplicative.toAdd h := rfl
    rw [hadd]
    ext i; fin_cases i <;>
      simp [paraLin21, paraVec21, dotProduct, Fin.sum_univ_three] <;> ring
  free g x hx := by
    have h0 := congrFun hx 0
    have h2 := congrFun hx 2
    simp [paraLin21, paraVec21, dotProduct, Fin.sum_univ_three] at h0 h2
    have hk : ((Multiplicative.toAdd g : ℤ) : ℝ) = 0 := by linarith
    exact Multiplicative.toAdd.injective (Int.cast_eq_zero.mp hk)

private noncomputable def paraSpin21 (k : ℤ) : CliffordAlgebra (sigForm 2 1) :=
  1 + (k : ℝ) • ((clE 2 1 0 + clE 2 1 2) * clE 2 1 1)

private lemma n21_sq :
    ((clE 2 1 0 + clE 2 1 2) * clE 2 1 1) * ((clE 2 1 0 + clE 2 1 2) * clE 2 1 1) = 0 := by
  have h01 := clE_swap 2 1 fin3_0_ne_1
  have h02 := clE_swap 2 1 fin3_0_ne_2
  have h12 := clE_swap 2 1 fin3_1_ne_2
  have hn2 : (clE 2 1 0 + clE 2 1 2) * (clE 2 1 0 + clE 2 1 2) = 0 := by
    calc _ = clE 2 1 0 * clE 2 1 0 + clE 2 1 0 * clE 2 1 2 + clE 2 1 2 * clE 2 1 0 +
            clE 2 1 2 * clE 2 1 2 := by noncomm_ring
      _ = 0 := by rw [clE21_0_sq, clE21_2_sq, h02]; abel
  have hcomm : clE 2 1 1 * (clE 2 1 0 + clE 2 1 2) =
      -((clE 2 1 0 + clE 2 1 2) * clE 2 1 1) := by
    rw [mul_add, add_mul, h01, show clE 2 1 1 * clE 2 1 2 = -(clE 2 1 2 * clE 2 1 1) by
      rw [h12, neg_neg]]; abel
  calc ((clE 2 1 0 + clE 2 1 2) * clE 2 1 1) * ((clE 2 1 0 + clE 2 1 2) * clE 2 1 1)
      = (clE 2 1 0 + clE 2 1 2) * (clE 2 1 1 * (clE 2 1 0 + clE 2 1 2)) * clE 2 1 1 := by
          simp only [mul_assoc]
    _ = -(((clE 2 1 0 + clE 2 1 2) * (clE 2 1 0 + clE 2 1 2)) * (clE 2 1 1 * clE 2 1 1)) := by
        rw [hcomm]; simp only [mul_neg, neg_mul, mul_assoc]
    _ = 0 := by rw [hn2, zero_mul, neg_zero]

private lemma paraSpin21_isSpinPlus (k : ℤ) : IsSpinPlus 2 1 (paraSpin21 k) := by
  have h01 := clE_swap 2 1 fin3_0_ne_1
  have h12 := clE_swap 2 1 fin3_1_ne_2
  let r : ℝ := k
  let v : Fin 3 → ℝ := ![-r, 1, -r]
  have hv_unit : isUnitVec 2 1 v := Or.inl (by rw [sigForm_21]; simp [v])
  have he1_unit : isUnitVec 2 1 (eVec 2 1 1) := Or.inl (by rw [sigForm_21]; simp [eVec])
  have h12' : clE 2 1 1 * clE 2 1 2 = -(clE 2 1 2 * clE 2 1 1) := by rw [h12, neg_neg]
  have hfac : clE 2 1 1 * CliffordAlgebra.ι (sigForm 2 1) v = paraSpin21 k := by
    rw [ι_decomp_21 v]
    have hv0 : v 0 = -r := rfl
    have hv1 : v 1 = 1 := rfl
    have hv2 : v 2 = -r := rfl
    rw [hv0, hv1, hv2]
    simp only [neg_smul, one_smul, mul_add, mul_neg, Algebra.mul_smul_comm,
      h01, h12', clE21_1_sq, neg_neg, paraSpin21, r, add_mul, smul_add, smul_neg]
    module
  refine ⟨⟨[(eVec 2 1 1, v)], fun uv huv => ?_, ?_⟩, ?_⟩
  · simp only [List.mem_singleton] at huv; subst huv; exact ⟨he1_unit, hv_unit⟩
  · simp only [prodPairs, mul_one]; exact hfac.symm
  · have hrev : CliffordAlgebra.reverse (paraSpin21 k) =
        1 - (k : ℝ) • ((clE 2 1 0 + clE 2 1 2) * clE 2 1 1) := by
      dsimp only [paraSpin21]
      rw [map_add, CliffordAlgebra.reverse.map_one, map_smul, CliffordAlgebra.reverse.map_mul,
        map_add, clE, clE, clE, CliffordAlgebra.reverse_ι, CliffordAlgebra.reverse_ι,
        CliffordAlgebra.reverse_ι]
      change 1 + (k : ℝ) • (clE 2 1 1 * (clE 2 1 0 + clE 2 1 2)) =
        1 - (k : ℝ) • ((clE 2 1 0 + clE 2 1 2) * clE 2 1 1)
      rw [mul_add, h01, h12', show -(clE 2 1 0 * clE 2 1 1) + -(clE 2 1 2 * clE 2 1 1) =
        -((clE 2 1 0 + clE 2 1 2) * clE 2 1 1) by rw [add_mul]; abel, smul_neg, sub_eq_add_neg]
    rw [hrev, paraSpin21]
    have hN0 : ((clE 2 1 0 + clE 2 1 2) * clE 2 1 1) *
        ((clE 2 1 0 + clE 2 1 2) * clE 2 1 1) = 0 := n21_sq
    generalize (clE 2 1 0 + clE 2 1 2) * clE 2 1 1 = N at hN0 ⊢
    simp only [mul_sub, add_mul, one_mul, mul_one, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm, hN0, smul_zero, add_zero, add_sub_cancel_right]

private lemma paraSpin21_covers (k : ℤ) : CoversMatrix 2 1 (paraSpin21 k) (paraLin21 k) := by
  intro v
  have h01 := clE_swap 2 1 fin3_0_ne_1
  have h02 := clE_swap 2 1 fin3_0_ne_2
  have h12 := clE_swap 2 1 fin3_1_ne_2
  have h12' : clE 2 1 1 * clE 2 1 2 = -(clE 2 1 2 * clE 2 1 1) := by rw [h12, neg_neg]
  let n := clE 2 1 0 + clE 2 1 2
  let r : ℝ := k
  have hn2 : n * n = 0 := by
    dsimp only [n]
    calc _ = clE 2 1 0 * clE 2 1 0 + clE 2 1 0 * clE 2 1 2 + clE 2 1 2 * clE 2 1 0 +
            clE 2 1 2 * clE 2 1 2 := by noncomm_ring
      _ = 0 := by rw [clE21_0_sq, clE21_2_sq, h02]; abel
  have he1n : clE 2 1 1 * n = -(n * clE 2 1 1) := by
    dsimp only [n]; rw [mul_add, add_mul, h01, h12']; abel
  have hne1_e1 : (n * clE 2 1 1) * clE 2 1 1 = n := by
    rw [mul_assoc, clE21_1_sq, mul_one]
  have he1_ne1 : clE 2 1 1 * (n * clE 2 1 1) = -n := by
    rw [← mul_assoc, he1n, neg_mul, mul_assoc, clE21_1_sq, mul_one]
  have hn_ne1 : n * (n * clE 2 1 1) = 0 := by rw [← mul_assoc, hn2, zero_mul]
  have h0_ne1 : clE 2 1 0 * (n * clE 2 1 1) = (1 + clE 2 1 0 * clE 2 1 2) * clE 2 1 1 := by
    dsimp only [n]; rw [← mul_assoc, mul_add, clE21_0_sq]
  have hne1_0 : (n * clE 2 1 1) * clE 2 1 0 = -(1 - clE 2 1 0 * clE 2 1 2) * clE 2 1 1 := by
    rw [mul_assoc, h01, mul_neg, ← mul_assoc, ← neg_mul]
    congr 1; dsimp only [n]; rw [add_mul, clE21_0_sq, h02, sub_eq_add_neg]
  have h2_ne1 : clE 2 1 2 * (n * clE 2 1 1) = -(1 + clE 2 1 0 * clE 2 1 2) * clE 2 1 1 := by
    rw [← mul_assoc]; congr 1; dsimp only [n]; rw [mul_add, clE21_2_sq, h02]; abel
  have hne1_2 : (n * clE 2 1 1) * clE 2 1 2 = (1 - clE 2 1 0 * clE 2 1 2) * clE 2 1 1 := by
    rw [mul_assoc, h12', mul_neg, ← mul_assoc, ← neg_mul]
    congr 1; dsimp only [n]; rw [add_mul, clE21_2_sq]; abel
  have hne1_0' : (n * clE 2 1 1) * clE 2 1 0 =
      -clE 2 1 1 + (clE 2 1 0 * clE 2 1 2) * clE 2 1 1 := by
    rw [hne1_0, neg_sub, sub_mul, one_mul]; abel
  have h0_ne1' : clE 2 1 0 * (n * clE 2 1 1) =
      clE 2 1 1 + (clE 2 1 0 * clE 2 1 2) * clE 2 1 1 := by
    rw [h0_ne1, add_mul, one_mul]
  have hne1_2' : (n * clE 2 1 1) * clE 2 1 2 =
      clE 2 1 1 - (clE 2 1 0 * clE 2 1 2) * clE 2 1 1 := by
    rw [hne1_2, sub_mul, one_mul]
  have h2_ne1' : clE 2 1 2 * (n * clE 2 1 1) =
      -clE 2 1 1 - (clE 2 1 0 * clE 2 1 2) * clE 2 1 1 := by
    rw [h2_ne1, neg_mul, add_mul, one_mul]; abel
  have hb0 : paraSpin21 k * clE 2 1 0 =
      (clE 2 1 0 - (2 * r ^ 2) • n - (2 * r) • clE 2 1 1) * paraSpin21 k := by
    change (1 + r • (n * clE 2 1 1)) * clE 2 1 0 = _ * (1 + r • (n * clE 2 1 1))
    simp only [sub_eq_add_neg, add_mul, mul_add, one_mul, mul_one,
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm, neg_mul,
      hne1_0', h0_ne1', hn_ne1, he1_ne1, smul_zero, neg_zero, add_zero, smul_add, smul_neg,
      neg_neg]
    module
  have hb1 : paraSpin21 k * clE 2 1 1 = (clE 2 1 1 + (2 * r) • n) * paraSpin21 k := by
    change (1 + r • (n * clE 2 1 1)) * clE 2 1 1 = _ * (1 + r • (n * clE 2 1 1))
    simp only [add_mul, mul_add, one_mul, mul_one, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      hne1_e1, he1_ne1, hn_ne1, smul_zero, add_zero, smul_neg]
    module
  have hb2 : paraSpin21 k * clE 2 1 2 =
      (clE 2 1 2 + (2 * r ^ 2) • n + (2 * r) • clE 2 1 1) * paraSpin21 k := by
    change (1 + r • (n * clE 2 1 1)) * clE 2 1 2 = _ * (1 + r • (n * clE 2 1 1))
    simp only [sub_eq_add_neg, add_mul, mul_add, one_mul, mul_one,
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      hne1_2', h2_ne1', hn_ne1, he1_ne1, smul_zero, add_zero, smul_add, smul_neg]
    module
  rw [ι_decomp_21 v, ι_decomp_21 ((paraLin21 k).mulVec v)]
  simp only [mul_add, Algebra.mul_smul_comm, hb0, hb1, hb2]
  rw [← Algebra.smul_mul_assoc, ← Algebra.smul_mul_assoc, ← Algebra.smul_mul_assoc,
    ← add_mul, ← add_mul]
  congr 1
  have hm0 : (paraLin21 k).mulVec v 0 =
      (1 - 2 * r ^ 2) * v 0 + 2 * r * v 1 + 2 * r ^ 2 * v 2 := by
    change ∑ j : Fin 3, paraLin21 k 0 j * v j = _; rw [Fin.sum_univ_three]
    simp [paraLin21, r]
  have hm1 : (paraLin21 k).mulVec v 1 = -(2 * r) * v 0 + v 1 + 2 * r * v 2 := by
    change ∑ j : Fin 3, paraLin21 k 1 j * v j = _; rw [Fin.sum_univ_three]
    simp [paraLin21, r]
  have hm2 : (paraLin21 k).mulVec v 2 =
      -(2 * r ^ 2) * v 0 + 2 * r * v 1 + (1 + 2 * r ^ 2) * v 2 := by
    change ∑ j : Fin 3, paraLin21 k 2 j * v j = _; rw [Fin.sum_univ_three]
    simp [paraLin21, r]
  rw [hm0, hm1, hm2]
  dsimp only [n, r]
  simp only [sub_eq_add_neg, smul_add, smul_neg]
  module

private noncomputable def paraLift21 : SpinLift paraAction21 where
  lift g := paraSpin21 (Multiplicative.toAdd g)
  isSpin g := (paraSpin21_isSpinPlus _).1
  covers g := paraSpin21_covers _
  map_one := by simp [paraSpin21]
  map_mul g h := by
    have hadd : Multiplicative.toAdd (g * h) =
        Multiplicative.toAdd g + Multiplicative.toAdd h := rfl
    rw [hadd]
    let N := (clE 2 1 0 + clE 2 1 2) * clE 2 1 1
    change 1 + ((Multiplicative.toAdd g + Multiplicative.toAdd h : ℤ) : ℝ) • N =
      (1 + ((Multiplicative.toAdd g : ℤ) : ℝ) • N) * (1 + ((Multiplicative.toAdd h : ℤ) : ℝ) • N)
    have hN0 : N * N = 0 := n21_sq
    simp only [add_mul, mul_add, one_mul, mul_one, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm, hN0, smul_zero, add_zero, Int.cast_add, add_smul, add_assoc]

private lemma nilp21_nonzero {K : Type} [RCLike K]
    (ρ : CliffordAlgebra (sigForm 2 1) →ₐ[ℝ] Matrix (Fin 2) (Fin 2) K) :
    ρ ((clE 2 1 0 + clE 2 1 2) * clE 2 1 1) ≠ 0 := by
  intro hz
  have hsum : ρ (clE 2 1 0 + clE 2 1 2) = 0 := by
    have := congrArg (fun M => M * ρ (clE 2 1 1)) hz
    rw [zero_mul, ← map_mul, mul_assoc, clE21_1_sq, mul_one] at this
    exact this
  rw [map_add] at hsum
  have h2 : ρ (clE 2 1 2) = -ρ (clE 2 1 0) := eq_neg_of_add_eq_zero_right hsum
  have hsq2 : ρ (clE 2 1 2) * ρ (clE 2 1 2) = -1 := by
    rw [← map_mul, clE21_2_sq, map_neg, map_one]
  have hsq0 : ρ (clE 2 1 0) * ρ (clE 2 1 0) = 1 := by
    rw [← map_mul, clE21_0_sq, map_one]
  rw [h2, neg_mul, mul_neg, neg_neg, hsq0] at hsq2
  have h00 := congrFun (congrFun hsq2 0) 0
  simp at h00
  have h20 : (2 : K) = 0 := by
    calc (2 : K) = 1 + 1 := by norm_num
      _ = 1 + -1 := by rw [← h00]
      _ = 0 := by ring
  exact (by norm_num : (2 : K) ≠ 0) h20

private def coord12 : (Fin 3 → ℝ) →ₗ[ℝ] ℝ where
  toFun v := v 0 - v 1
  map_add' _ _ := by simp; ring
  map_smul' _ _ := by simp; ring

private def coord21 : (Fin 3 → ℝ) →ₗ[ℝ] ℝ where
  toFun v := v 0 - v 2
  map_add' _ _ := by simp; ring
  map_smul' _ _ := by simp; ring

private lemma coord12_shift (g : Multiplicative ℤ) (x : Fin 3 → ℝ) :
    coord12 ((paraAction12.lin g).mulVec x + paraAction12.vec g) =
      coord12 x + ((Multiplicative.toAdd g : ℤ) : ℝ) := by
  simp [coord12, paraAction12, paraLin12, paraVec12, dotProduct, Fin.sum_univ_three]
  ring

private lemma coord21_shift (g : Multiplicative ℤ) (x : Fin 3 → ℝ) :
    coord21 ((paraAction21.lin g).mulVec x + paraAction21.vec g) =
      coord21 x + ((Multiplicative.toAdd g : ℤ) : ℝ) := by
  simp [coord21, paraAction21, paraLin21, paraVec21, dotProduct, Fin.sum_univ_three]
  ring

private lemma slab_convex {n : ℕ} (c : (Fin n → ℝ) →ₗ[ℝ] ℝ) (lo hi : ℝ) :
    Convex ℝ { v : Fin n → ℝ | lo < c v ∧ c v < hi } := by
  intro u hu v hv a b ha hb hab
  simp only [Set.mem_ofPred_eq, map_add, map_smul, smul_eq_mul] at hu hv ⊢
  constructor
  · rcases eq_or_lt_of_le ha with rfl | ha'
    · rw [zero_add] at hab; rw [hab, zero_mul, zero_add, one_mul]; exact hv.1
    · calc lo = (a + b) * lo := by rw [hab, one_mul]
        _ = a * lo + b * lo := add_mul _ _ _
        _ < a * c u + b * c v :=
            add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hu.1 ha')
              (mul_le_mul_of_nonneg_left hv.1.le hb)
  · rcases eq_or_lt_of_le ha with rfl | ha'
    · rw [zero_add] at hab; rw [hab, zero_mul, zero_add, one_mul]; exact hv.2
    · calc a * c u + b * c v < a * hi + b * hi :=
            add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hu.2 ha')
              (mul_le_mul_of_nonneg_left hv.2.le hb)
        _ = (a + b) * hi := (add_mul _ _ _).symm
        _ = hi := by rw [hab, one_mul]

private lemma para12_complete :
    ∃ (A : FreeAffineAction 1 2 (Multiplicative ℤ)) (L : SpinLift A)
      (S : FlatSpinStructure 1 2 (OrbitSpace A)),
      T2Space (OrbitSpace A) ∧ SecondCountableTopology (OrbitSpace A) ∧
      ConnectedSpace (OrbitSpace A) ∧
      (∀ k : Multiplicative ℤ, IsSOPlusFirst 2 (A.lin k) ∧ IsSpinPlus 1 2 (L.lift k)) ∧
      IsTimeOrientedFirst 2 S ∧
      (∀ i x, x ∈ (S.chart i).source → Quotient.mk (orbitSetoid A) (S.chart i x) = x) ∧
      ∀ ρ : CliffordAlgebra (sigForm 1 2) →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℂ,
        Module.finrank ℂ (parallelSpinors ρ S) = 1 ∧
        Module.finrank ℂ (fixedSpinors ρ L) = 1 := by
  let S := shift_slab_struct paraAction12 paraLift12 coord12 coord12_shift
  refine ⟨paraAction12, paraLift12, S,
    shift_orbit_t2 paraAction12 coord12
      ((continuous_apply 0).sub (continuous_apply 1)) coord12_shift,
    secondCountable_of_isOpenQuotient _ continuous_quotient_mk'
      (shift_orbit_isOpenMap paraAction12) Quotient.mk_surjective,
    connectedSpace_iff_univ.mpr (by
      rw [← Set.image_univ_of_surjective Quotient.mk_surjective]
      exact isConnected_univ.image _ continuous_quotient_mk'.continuousOn),
    fun k => ⟨paraLin12_isSOPlus _, paraSpin12_isSpinPlus _⟩,
    fun _ _ _ _ _ => ⟨paraLin12_isSOPlus _, paraSpin12_isSpinPlus _⟩,
    fun i x hx => (S.chart i).left_inv hx, ?_⟩
  intro ρ
  let Ncl := (clE 1 2 0 + clE 1 2 1) * clE 1 2 2
  have hN2 : ρ Ncl * ρ Ncl = 0 := by rw [← map_mul, n12_sq, map_zero]
  have hN0 : ρ Ncl ≠ 0 := nilp12_nonzero ρ
  have hfix_ker : fixSub (ρ (paraSpin12 1)) = kerSub (ρ Ncl) := by
    ext v
    change (ρ (paraSpin12 1)).mulVec v = v ↔ (ρ Ncl).mulVec v = 0
    simp only [paraSpin12, Int.cast_one]
    simp only [one_smul, map_add, map_one, Matrix.add_mulVec, Matrix.one_mulVec, add_eq_left]
    rfl
  have hfr_fix : Module.finrank ℂ (fixSub (ρ (paraSpin12 1))) = 1 := by
    rw [hfix_ker]; exact finrank_kerSub_nilp hN2 hN0
  let v_eq : Fin 3 → ℝ := ![1 / 2, 0, 0]
  let v_tw : Fin 3 → ℝ := ![0, 0, 0]
  let x_eq : OrbitSpace paraAction12 := Quotient.mk (orbitSetoid paraAction12) v_eq
  let x_tw : OrbitSpace paraAction12 := Quotient.mk (orbitSetoid paraAction12) v_tw
  have heq0 : x_eq ∈ (S.chart (0 : Fin 2)).source :=
    ⟨v_eq, by show _ < coord12 v_eq ∧ coord12 v_eq < _; simp [coord12, v_eq]; norm_num, rfl⟩
  have heq1 : x_eq ∈ (S.chart (1 : Fin 2)).source :=
    ⟨v_eq, by show _ < coord12 v_eq ∧ coord12 v_eq < _; simp [coord12, v_eq]; norm_num, rfl⟩
  have htw0 : x_tw ∈ (S.chart (0 : Fin 2)).source :=
    ⟨v_tw, by show _ < coord12 v_tw ∧ coord12 v_tw < _; simp [coord12, v_tw], rfl⟩
  have htw1 : x_tw ∈ (S.chart (1 : Fin 2)).source :=
    ⟨![1, 0, 0], by show _ < coord12 ![1, 0, 0] ∧ coord12 ![1, 0, 0] < _; simp [coord12]; norm_num,
      Quotient.sound ⟨Multiplicative.ofAdd (-1), by
        ext i; fin_cases i <;>
          simp [paraAction12, paraLin12, paraVec12, v_tw] <;> norm_num⟩⟩
  have hch_eq : S.chart (0 : Fin 2) x_eq = v_eq :=
    (S.chart (0 : Fin 2)).right_inv (by
      show -(1 / 4 : ℝ) < coord12 v_eq ∧ coord12 v_eq < 3 / 4
      simp [coord12, v_eq]; norm_num)
  have hch_tw : S.chart (0 : Fin 2) x_tw = v_tw :=
    (S.chart (0 : Fin 2)).right_inv (by
      show -(1 / 4 : ℝ) < coord12 v_tw ∧ coord12 v_tw < 3 / 4
      simp [coord12, v_tw])
  obtain ⟨e⟩ := two_chart_finrank_eq ρ S (0 : Fin 2) (1 : Fin 2)
    (fun i : Fin 2 => by fin_cases i <;> [left; right] <;> rfl)
    (slab_convex coord12 _ _) (slab_convex coord12 _ _) (paraSpin12 1) x_eq x_tw
    heq0 heq1 htw0 htw1
    (by
      change paraLift12.lift (if (0 : Fin 2) = 1 then 1 else
        if (1 / 4 : ℝ) < coord12 (S.chart (0 : Fin 2) x_eq) then 1 else Multiplicative.ofAdd 1) = 1
      rw [hch_eq]; have hlt : (1 / 4 : ℝ) < coord12 v_eq := by simp [coord12, v_eq]; norm_num
      rw [if_neg fin2_0_ne_1, if_pos hlt]; exact paraLift12.map_one)
    (by
      change paraLift12.lift (if (0 : Fin 2) = 1 then 1 else
        if (1 / 4 : ℝ) < coord12 (S.chart (0 : Fin 2) x_tw) then 1 else Multiplicative.ofAdd 1) = _
      rw [hch_tw]
      have hnt : ¬ ((1 / 4 : ℝ) < coord12 v_tw) := by simp [coord12, v_tw]
      rw [if_neg fin2_0_ne_1, if_neg hnt]; rfl)
    (fun x _ _ => by
      by_cases hp : (1 / 4 : ℝ) < coord12 (S.chart (0 : Fin 2) x)
      · left
        change paraLift12.lift (if (0 : Fin 2) = 1 then 1 else
          if (1 / 4 : ℝ) < coord12 (S.chart (0 : Fin 2) x) then 1 else Multiplicative.ofAdd 1) = 1
        rw [if_neg fin2_0_ne_1, if_pos hp]; exact paraLift12.map_one
      · right
        change paraLift12.lift (if (0 : Fin 2) = 1 then 1 else
          if (1 / 4 : ℝ) < coord12 (S.chart (0 : Fin 2) x) then 1 else Multiplicative.ofAdd 1) =
          paraSpin12 1
        rw [if_neg fin2_0_ne_1, if_neg hp]; rfl)
  constructor
  · rw [LinearEquiv.finrank_eq e, hfr_fix]
  · have hfs : fixedSpinors ρ paraLift12 = kerSub (ρ Ncl) := by
      ext v
      constructor
      · intro hv
        have := hv (Multiplicative.ofAdd 1)
        change (ρ (paraSpin12 1)).mulVec v = v at this
        have hmem : v ∈ fixSub (ρ (paraSpin12 1)) := this
        rwa [hfix_ker] at hmem
      · intro hv g
        have hNv : (ρ Ncl).mulVec v = 0 := hv
        change (ρ (1 + ((Multiplicative.toAdd g : ℤ) : ℝ) • Ncl)).mulVec v = v
        simp only [map_add, map_one, map_smul, Matrix.add_mulVec, Matrix.one_mulVec,
          rsmul_mulVec_C, hNv, smul_zero, add_zero]
    rw [hfs]; exact finrank_kerSub_nilp hN2 hN0

private lemma para21_complete :
    ∃ (A : FreeAffineAction 2 1 (Multiplicative ℤ)) (L : SpinLift A)
      (S : FlatSpinStructure 2 1 (OrbitSpace A)),
      T2Space (OrbitSpace A) ∧ SecondCountableTopology (OrbitSpace A) ∧
      ConnectedSpace (OrbitSpace A) ∧
      (∀ k : Multiplicative ℤ, IsSOPlusLast 2 (A.lin k) ∧ IsSpinPlus 2 1 (L.lift k)) ∧
      IsTimeOrientedLast 2 S ∧
      (∀ i x, x ∈ (S.chart i).source → Quotient.mk (orbitSetoid A) (S.chart i x) = x) ∧
      (∀ ρ : CliffordAlgebra (sigForm 2 1) →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ,
        Module.finrank ℝ (parallelSpinors ρ S) = 1 ∧
        Module.finrank ℝ (fixedSpinors ρ L) = 1) ∧
      (∀ ρ : CliffordAlgebra (sigForm 2 1) →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℂ,
        Module.finrank ℂ (parallelSpinors ρ S) = 1 ∧
        Module.finrank ℂ (fixedSpinors ρ L) = 1) := by
  let S := shift_slab_struct paraAction21 paraLift21 coord21 coord21_shift
  have hfr : ∀ {K : Type} [RCLike K]
      (ρ : CliffordAlgebra (sigForm 2 1) →ₐ[ℝ] Matrix (Fin 2) (Fin 2) K),
      Module.finrank K (parallelSpinors ρ S) = 1 ∧
        Module.finrank K (fixedSpinors ρ paraLift21) = 1 := by
    intro K _ ρ
    let Ncl := (clE 2 1 0 + clE 2 1 2) * clE 2 1 1
    have hN2 : ρ Ncl * ρ Ncl = 0 := by rw [← map_mul, n21_sq, map_zero]
    have hN0 : ρ Ncl ≠ 0 := nilp21_nonzero ρ
    have hfix_ker : fixSub (ρ (paraSpin21 1)) = kerSub (ρ Ncl) := by
      ext v
      change (ρ (paraSpin21 1)).mulVec v = v ↔ (ρ Ncl).mulVec v = 0
      simp only [paraSpin21, Int.cast_one]
      simp only [one_smul, map_add, map_one, Matrix.add_mulVec, Matrix.one_mulVec, add_eq_left]
      rfl
    have hfr_fix : Module.finrank K (fixSub (ρ (paraSpin21 1))) = 1 := by
      rw [hfix_ker]; exact finrank_kerSub_nilp hN2 hN0
    let v_eq : Fin 3 → ℝ := ![1 / 2, 0, 0]
    let v_tw : Fin 3 → ℝ := ![0, 0, 0]
    let x_eq : OrbitSpace paraAction21 := Quotient.mk (orbitSetoid paraAction21) v_eq
    let x_tw : OrbitSpace paraAction21 := Quotient.mk (orbitSetoid paraAction21) v_tw
    have heq0 : x_eq ∈ (S.chart (0 : Fin 2)).source :=
      ⟨v_eq, by show _ < coord21 v_eq ∧ coord21 v_eq < _; simp [coord21, v_eq]; norm_num, rfl⟩
    have heq1 : x_eq ∈ (S.chart (1 : Fin 2)).source :=
      ⟨v_eq, by show _ < coord21 v_eq ∧ coord21 v_eq < _; simp [coord21, v_eq]; norm_num, rfl⟩
    have htw0 : x_tw ∈ (S.chart (0 : Fin 2)).source :=
      ⟨v_tw, by show _ < coord21 v_tw ∧ coord21 v_tw < _; simp [coord21, v_tw], rfl⟩
    have htw1 : x_tw ∈ (S.chart (1 : Fin 2)).source :=
      ⟨![1, 0, 0], by
        show _ < coord21 ![1, 0, 0] ∧ coord21 ![1, 0, 0] < _
        simp [coord21]; norm_num,
        Quotient.sound ⟨Multiplicative.ofAdd (-1), by
          ext i; fin_cases i <;>
            simp [paraAction21, paraLin21, paraVec21, v_tw] <;> norm_num⟩⟩
    have hch_eq : S.chart (0 : Fin 2) x_eq = v_eq :=
      (S.chart (0 : Fin 2)).right_inv (by
        show -(1 / 4 : ℝ) < coord21 v_eq ∧ coord21 v_eq < 3 / 4
        simp [coord21, v_eq]; norm_num)
    have hch_tw : S.chart (0 : Fin 2) x_tw = v_tw :=
      (S.chart (0 : Fin 2)).right_inv (by
        show -(1 / 4 : ℝ) < coord21 v_tw ∧ coord21 v_tw < 3 / 4
        simp [coord21, v_tw])
    obtain ⟨e⟩ := two_chart_finrank_eq ρ S (0 : Fin 2) (1 : Fin 2)
      (fun i : Fin 2 => by fin_cases i <;> [left; right] <;> rfl)
      (slab_convex coord21 _ _) (slab_convex coord21 _ _) (paraSpin21 1) x_eq x_tw
      heq0 heq1 htw0 htw1
      (by
        change paraLift21.lift (if (0 : Fin 2) = 1 then 1 else
          if (1 / 4 : ℝ) < coord21 (S.chart (0 : Fin 2) x_eq) then 1
          else Multiplicative.ofAdd 1) = 1
        rw [hch_eq]; have hlt : (1 / 4 : ℝ) < coord21 v_eq := by simp [coord21, v_eq]; norm_num
        rw [if_neg fin2_0_ne_1, if_pos hlt]; exact paraLift21.map_one)
      (by
        change paraLift21.lift (if (0 : Fin 2) = 1 then 1 else
          if (1 / 4 : ℝ) < coord21 (S.chart (0 : Fin 2) x_tw) then 1
          else Multiplicative.ofAdd 1) = _
        rw [hch_tw]
        have hnt : ¬ ((1 / 4 : ℝ) < coord21 v_tw) := by simp [coord21, v_tw]
        rw [if_neg fin2_0_ne_1, if_neg hnt]; rfl)
      (fun x _ _ => by
        by_cases hp : (1 / 4 : ℝ) < coord21 (S.chart (0 : Fin 2) x)
        · left
          change paraLift21.lift (if (0 : Fin 2) = 1 then 1 else
            if (1 / 4 : ℝ) < coord21 (S.chart (0 : Fin 2) x) then 1 else Multiplicative.ofAdd 1) = 1
          rw [if_neg fin2_0_ne_1, if_pos hp]; exact paraLift21.map_one
        · right
          change paraLift21.lift (if (0 : Fin 2) = 1 then 1 else
            if (1 / 4 : ℝ) < coord21 (S.chart (0 : Fin 2) x) then 1 else Multiplicative.ofAdd 1) =
            paraSpin21 1
          rw [if_neg fin2_0_ne_1, if_neg hp]; rfl)
    constructor
    · rw [LinearEquiv.finrank_eq e, hfr_fix]
    · have hfs : fixedSpinors ρ paraLift21 = kerSub (ρ Ncl) := by
        ext v
        constructor
        · intro hv
          have hmem : v ∈ fixSub (ρ (paraSpin21 1)) := hv (Multiplicative.ofAdd 1)
          rwa [hfix_ker] at hmem
        · intro hv g
          have hNv : (ρ Ncl).mulVec v = 0 := hv
          change (ρ (1 + ((Multiplicative.toAdd g : ℤ) : ℝ) • Ncl)).mulVec v = v
          simp only [map_add, map_one, map_smul, Matrix.add_mulVec, Matrix.one_mulVec,
            rsmul_mulVec_K, hNv, smul_zero, add_zero]
      rw [hfs]; exact finrank_kerSub_nilp hN2 hN0
  exact ⟨paraAction21, paraLift21, S,
    shift_orbit_t2 paraAction21 coord21
      ((continuous_apply 0).sub (continuous_apply 2)) coord21_shift,
    secondCountable_of_isOpenQuotient _ continuous_quotient_mk'
      (shift_orbit_isOpenMap paraAction21) Quotient.mk_surjective,
    connectedSpace_iff_univ.mpr (by
      rw [← Set.image_univ_of_surjective Quotient.mk_surjective]
      exact isConnected_univ.image _ continuous_quotient_mk'.continuousOn),
    fun k => ⟨paraLin21_isSOPlus _, paraSpin21_isSpinPlus _⟩,
    fun _ _ _ _ _ => ⟨paraLin21_isSOPlus _, paraSpin21_isSpinPlus _⟩,
    fun i x hx => (S.chart i).left_inv hx,
    hfr, hfr⟩

end PartD

section Tail

open OMA.S_mo_107984

private lemma lorentzQuot2_section_cond (i : Fin 2) (x : LorentzQuot2)
    (hx : x ∈ (lorentzQuot2_struct.chart i).source) :
    ∃ hne : lorentzQuot2_struct.chart i x ≠ 0,
      Quotient.mk antipodalSetoid ⟨lorentzQuot2_struct.chart i x, hne⟩ = x :=
  ⟨lorentzQuot2_chart_ne i hx, lorentzQuot2_chart_mk i hx⟩

private lemma lorentzQuot3_12_section_cond (i : Fin 2) (x : LorentzQuot3)
    (hx : x ∈ (lorentzQuot3_struct12.chart i).source) :
    ∃ hne : (fun k : Fin 2 => lorentzQuot3_struct12.chart i x k.castSucc) ≠ 0,
      (Quotient.mk antipodalSetoid
          ⟨fun k : Fin 2 => lorentzQuot3_struct12.chart i x k.castSucc, hne⟩,
        lorentzQuot3_struct12.chart i x 2) = x := by
  rcases lorentzQuot2_section_cond i x.1 hx.1 with ⟨hne, hmk⟩
  have heq : (fun k : Fin 2 => lorentzQuot3_struct12.chart i x k.castSucc) =
      lorentzQuot2_chart i x.1 := by
    ext k; fin_cases k <;> rfl
  refine ⟨heq ▸ hne, Prod.ext ?_ rfl⟩
  have hsub : (⟨fun k : Fin 2 => lorentzQuot3_struct12.chart i x k.castSucc, heq ▸ hne⟩ :
      PuncturedR2) = ⟨lorentzQuot2_chart i x.1, hne⟩ := Subtype.ext heq
  rw [hsub]
  exact hmk

private lemma lorentzQuot3_21_section_cond (i : Fin 2) (x : LorentzQuot3)
    (hx : x ∈ (lorentzQuot3_struct21.chart i).source) :
    ∃ hne : ![lorentzQuot3_struct21.chart i x 0, lorentzQuot3_struct21.chart i x 2] ≠ 0,
      (Quotient.mk antipodalSetoid
          ⟨![lorentzQuot3_struct21.chart i x 0, lorentzQuot3_struct21.chart i x 2], hne⟩,
        lorentzQuot3_struct21.chart i x 1) = x := by
  rcases lorentzQuot2_section_cond i x.1 hx.1 with ⟨hne, hmk⟩
  have heq : ![lorentzQuot3_struct21.chart i x 0, lorentzQuot3_struct21.chart i x 2] =
      lorentzQuot2_chart i x.1 := by
    ext k; fin_cases k <;> rfl
  refine ⟨heq ▸ hne, Prod.ext ?_ rfl⟩
  have hsub : (⟨![lorentzQuot3_struct21.chart i x 0, lorentzQuot3_struct21.chart i x 2],
      heq ▸ hne⟩ : PuncturedR2) = ⟨lorentzQuot2_chart i x.1, hne⟩ := Subtype.ext heq
  rw [hsub]
  exact hmk

end Tail

theorem OMA.solution :
    type_of% @OMA.S_mo_107984.main := by
  refine ⟨⟨⟨rep20R⟩, ⟨rep20C⟩, ⟨rep02C⟩, ⟨rep30C⟩, ⟨rep03C⟩,
    ⟨rep11R⟩, ⟨rep11C⟩, ⟨rep12C⟩, ⟨rep21R⟩, ⟨rep21C⟩⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro X _ _ _ _ S
    exact ⟨euclid20_R S, euclid20_C S⟩
  · intro X _ _ _ _ S ρ
    exact euclid02_C S ρ
  · intro X _ _ _ _ S ρ
    exact euclid30_C S ρ
  · intro X _ _ _ _ S ρ
    exact euclid03_C S ρ
  · exact ⟨lorentzQuot2_t2, lorentzQuot2_secondCountable, lorentzQuot2_connected,
      lorentzQuot2_struct, lorentzQuot2_section_cond, lorentzQuot2_finrank, lorentzQuot2_finrank⟩
  · intro X _ _ _ _ S hto
    exact ⟨lorentz11_timeOriented_obstruction S hto, lorentz11_timeOriented_obstruction S hto⟩
  · intro G _ A L
    exact complete_11_obstruction A L
  · let _ := lorentzQuot2_t2
    let _ := lorentzQuot2_secondCountable
    let _ := lorentzQuot2_connected
    exact ⟨inferInstance, inferInstance, inferInstance,
      ⟨lorentzQuot3_struct12, lorentzQuot3_12_section_cond, lorentzQuot3_12_finrank⟩,
      ⟨lorentzQuot3_struct21, lorentzQuot3_21_section_cond,
        lorentzQuot3_21_finrank, lorentzQuot3_21_finrank⟩⟩
  · exact ⟨para12_complete, para21_complete⟩
