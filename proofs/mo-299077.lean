import OMAStatements.S_mo_299077
import Mathlib

open MeasureTheory

namespace OMA.MO299077
open OMA.S_mo_299077 MeasureTheory CliffordAlgebra

lemma sp_algebraMap {n : ℕ} (r : ℝ) : scalarPart (algebraMap ℝ (Cl n) r) = r := by
  simp [scalarPart, ExteriorAlgebra.algebraMap_leftInverse _ r]

lemma sp_ι {n : ℕ} (v : Fin n → ℝ) : scalarPart (ι (Q n) v) = 0 := by
  simp [scalarPart, ExteriorAlgebra.algebraMapInv]

lemma sp_add {n : ℕ} (a b : Cl n) : scalarPart (a + b) = scalarPart a + scalarPart b := by
  simp [scalarPart]

lemma sp_sub {n : ℕ} (a b : Cl n) : scalarPart (a - b) = scalarPart a - scalarPart b := by
  simp [scalarPart]

lemma sp_smul {n : ℕ} (c : ℝ) (a : Cl n) : scalarPart (c • a) = c * scalarPart a := by
  simp [scalarPart]

lemma sp_e01 : scalarPart (e (n := 2) 0 * e 1) = 0 := by
  simp only [scalarPart, e, equivExterior, changeFormEquiv_apply, changeForm_ι_mul_ι, map_sub,
    map_mul, AlgHom.commutes]
  simp [ExteriorAlgebra.algebraMapInv, QuadraticMap.associated_apply, Q,
    QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_two]


lemma e_sq {n : ℕ} (i : Fin n) : e i * e i = algebraMap ℝ (Cl n) (-1) := by
  rw [e, ι_sq_scalar]
  congr 1
  simp [Q, QuadraticMap.weightedSumSquares_apply, Pi.single_apply]

lemma z_sq {n : ℕ} (i : Fin n) (x : Fin (n + 1) → ℝ) :
    z i x * z i x = algebraMap ℝ (Cl n) (x i.succ ^ 2 - x 0 ^ 2) - (2 * x 0 * x i.succ) • e i := by
  have h := e_sq i
  simp only [z, Algebra.algebraMap_eq_smul_one] at h ⊢
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, h, smul_smul]
  module

lemma conj_form {n : ℕ} (a b : ℝ) (i : Fin n) :
    conj (algebraMap ℝ (Cl n) a - b • e i) = algebraMap ℝ (Cl n) a + b • e i := by
  simp [conj, e, reverse.commutes]

lemma conj_smul {n : ℕ} (c : ℝ) (a : Cl n) : conj (c • a) = c • conj a := by
  simp [conj]

lemma V20 (x : Fin 3 → ℝ) : V (![2, 0] : Fin 2 → ℕ) x = (1 / 2 : ℝ) • (z 0 x * z 0 x) := by
  have h1 : letters (![2, 0] : Fin 2 → ℕ) = [0, 0] := by decide
  have h2 : ([0, 0] : List (Fin 2)).permutations.dedup = [[0, 0]] := by
    rw [show ([0, 0] : List (Fin 2)).permutations = [[0, 0], [0, 0]] by simp [List.permutations]]
    decide
  simp only [V, h1, h2, List.map, List.prod_cons, List.prod_nil, mul_one, List.sum_cons,
    List.sum_nil, add_zero, List.length]
  norm_num

lemma V02 (x : Fin 3 → ℝ) : V (![0, 2] : Fin 2 → ℕ) x = (1 / 2 : ℝ) • (z 1 x * z 1 x) := by
  have h1 : letters (![0, 2] : Fin 2 → ℕ) = [1, 1] := by decide
  have h2 : ([1, 1] : List (Fin 2)).permutations.dedup = [[1, 1]] := by
    rw [show ([1, 1] : List (Fin 2)).permutations = [[1, 1], [1, 1]] by simp [List.permutations]]
    decide
  simp only [V, h1, h2, List.map, List.prod_cons, List.prod_nil, mul_one, List.sum_cons,
    List.sum_nil, add_zero, List.length]
  norm_num

lemma prod_form (A B c d : ℝ) :
    (algebraMap ℝ (Cl 2) A + c • e 0) * (algebraMap ℝ (Cl 2) B - d • e 1) =
      algebraMap ℝ (Cl 2) (A * B) + (c * B) • e 0 - (A * d) • e 1 - (c * d) • (e 0 * e 1) := by
  simp only [Algebra.algebraMap_eq_smul_one]
  simp only [add_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  module

lemma pointwise (x : Fin 3 → ℝ) :
    scalarPart (conj (V (![2, 0] : Fin 2 → ℕ) x) * V (![0, 2] : Fin 2 → ℕ) x) =
      (1 / 4 : ℝ) * ((x 1 ^ 2 - x 0 ^ 2) * (x 2 ^ 2 - x 0 ^ 2)) := by
  rw [V20, V02, conj_smul, z_sq, z_sq, conj_form, smul_mul_smul_comm, prod_form]
  simp only [sp_smul, sp_sub, sp_add, sp_algebraMap, e, sp_ι, mul_zero, sub_zero, add_zero]
  rw [show ι (Q 2) (Pi.single 0 1) * ι (Q 2) (Pi.single 1 1) = e 0 * e 1 from rfl, sp_e01]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  ring


open Real in
lemma moment (k : ℕ) (hk : Even k) :
    ∫ t : ℝ, t ^ k * exp (-2 * t ^ 2) =
      2 * ((2 : ℝ) ^ (-((k : ℝ) + 1) / 2) * (1 / 2) * Gamma (((k : ℝ) + 1) / 2)) := by
  have h1 : (fun t : ℝ => t ^ k * exp (-2 * t ^ 2)) =
      fun t => (fun y : ℝ => y ^ k * exp (-2 * y ^ 2)) |t| := by
    ext t; simp only [hk.pow_abs, sq_abs]
  rw [h1, integral_comp_abs (f := fun y : ℝ => y ^ k * exp (-2 * y ^ 2))]
  congr 1
  rw [← integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := k) (b := 2) two_pos
    (by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith) two_pos]
  refine setIntegral_congr_fun measurableSet_Ioi (fun y _ => ?_)
  simp only [Real.rpow_natCast, Real.rpow_two]

open Real in
lemma moment_int (k : ℕ) : Integrable (fun t : ℝ => t ^ k * exp (-2 * t ^ 2)) := by
  have := integrable_rpow_mul_exp_neg_mul_sq (b := 2) two_pos (s := k)
    (by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith)
  simpa only [Real.rpow_natCast] using this

open Real in
lemma key_ineq :
    (∫ t : ℝ, t ^ 4 * exp (-2 * t ^ 2)) * (∫ t : ℝ, t ^ 0 * exp (-2 * t ^ 2)) -
      (∫ t : ℝ, t ^ 2 * exp (-2 * t ^ 2)) ^ 2 > 0 ∧ (∫ t : ℝ, t ^ 0 * exp (-2 * t ^ 2)) > 0 := by
  rw [moment 4 (by decide), moment 0 (by decide), moment 2 (by decide)]
  push_cast
  have g1 : Gamma (((4 : ℝ) + 1) / 2) = 3 / 4 * Gamma (((0 : ℝ) + 1) / 2) := by
    rw [show ((4 : ℝ) + 1) / 2 = (1 / 2 + 1) + 1 by norm_num, Gamma_add_one (by norm_num),
      Gamma_add_one (by norm_num)]
    norm_num; ring
  have g2 : Gamma (((2 : ℝ) + 1) / 2) = 1 / 2 * Gamma (((0 : ℝ) + 1) / 2) := by
    rw [show ((2 : ℝ) + 1) / 2 = 1 / 2 + 1 by norm_num, Gamma_add_one (by norm_num)]
    norm_num
  rw [g1, g2]
  have hG : 0 < Gamma (((0 : ℝ) + 1) / 2) := Gamma_pos_of_pos (by norm_num)
  have p1 : (2 : ℝ) ^ (-((4 : ℝ) + 1) / 2) * (2 : ℝ) ^ (-((0 : ℝ) + 1) / 2) = 2 ^ (-3 : ℝ) := by
    rw [← Real.rpow_add two_pos]; norm_num
  have p2 : ((2 : ℝ) ^ (-((2 : ℝ) + 1) / 2)) ^ 2 = 2 ^ (-3 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have hc : ((2 : ℝ) ^ (-((2 : ℝ) + 1) / 2)) ^ 2 =
      (2 : ℝ) ^ (-((4 : ℝ) + 1) / 2) * (2 : ℝ) ^ (-((0 : ℝ) + 1) / 2) := p2.trans p1.symm
  constructor
  · have : 2 * ((2 : ℝ) ^ (-((4 : ℝ) + 1) / 2) * (1 / 2) * (3 / 4 * Gamma ((0 + 1) / 2))) *
        (2 * ((2 : ℝ) ^ (-((0 : ℝ) + 1) / 2) * (1 / 2) * Gamma ((0 + 1) / 2))) -
        (2 * ((2 : ℝ) ^ (-((2 : ℝ) + 1) / 2) * (1 / 2) * (1 / 2 * Gamma ((0 + 1) / 2)))) ^ 2 =
        (1 / 2) * ((2 : ℝ) ^ (-((4 : ℝ) + 1) / 2) * (2 : ℝ) ^ (-((0 : ℝ) + 1) / 2)) *
          Gamma ((0 + 1) / 2) ^ 2 := by
      linear_combination (-(1 / 4) * Gamma ((0 + 1) / 2) ^ 2) * hc
    rw [this]; positivity
  · positivity


open Real in
lemma integral_ne :
    ∫ x : Fin (2 + 1) → ℝ, scalarPart (conj (V (![2, 0] : Fin 2 → ℕ) x) * V (![0, 2] : Fin 2 → ℕ) x) *
      Real.exp (-((2 : ℕ) : ℝ) * ∑ i, x i ^ 2) ≠ 0 := by
  obtain ⟨k1, k2⟩ := key_ineq
  have iw := moment_int 0
  have iq2 := moment_int 2
  have iq4 := moment_int 4
  let w : ℝ → ℝ := fun t => t ^ 0 * exp (-2 * t ^ 2)
  let q2 : ℝ → ℝ := fun t => t ^ 2 * exp (-2 * t ^ 2)
  let q4 : ℝ → ℝ := fun t => t ^ 4 * exp (-2 * t ^ 2)
  let f1 : Fin 3 → ℝ → ℝ := ![w, q2, q2]
  let f2 : Fin 3 → ℝ → ℝ := ![q2, q2, w]
  let f3 : Fin 3 → ℝ → ℝ := ![q2, w, q2]
  let f4 : Fin 3 → ℝ → ℝ := ![q4, w, w]
  have hpt : ∀ x : Fin 3 → ℝ,
      scalarPart (conj (V (![2, 0] : Fin 2 → ℕ) x) * V (![0, 2] : Fin 2 → ℕ) x) *
        Real.exp (-((2 : ℕ) : ℝ) * ∑ i, x i ^ 2) =
      (1 / 4 : ℝ) * ((∏ i, f1 i (x i)) - (∏ i, f2 i (x i)) - (∏ i, f3 i (x i)) +
        (∏ i, f4 i (x i))) := by
    intro x
    rw [pointwise]
    have hexp : exp (-((2 : ℕ) : ℝ) * ∑ i, x i ^ 2) =
        exp (-2 * x 0 ^ 2) * exp (-2 * x 1 ^ 2) * exp (-2 * x 2 ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add, Fin.sum_univ_three]; congr 1; push_cast; ring
    rw [hexp]
    simp only [Fin.prod_univ_three, f1, f2, f3, f4, w, q2, q4, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  have hint : ∀ f : Fin 3 → ℝ → ℝ, (∀ i, Integrable (f i)) →
      Integrable (fun x : Fin 3 → ℝ => ∏ i, f i (x i)) := fun f hf => Integrable.fintype_prod hf
  have hI : ∀ f : Fin 3 → ℝ → ℝ, ∫ x : Fin 3 → ℝ, ∏ i, f i (x i) = ∏ i, ∫ t, f i t :=
    fun f => integral_fintype_prod_volume_eq_prod f
  have h1 : Integrable (fun x : Fin 3 → ℝ => ∏ i, f1 i (x i)) := hint _ (by
    intro i; fin_cases i <;> [exact iw; exact iq2; exact iq2])
  have h2 : Integrable (fun x : Fin 3 → ℝ => ∏ i, f2 i (x i)) := hint _ (by
    intro i; fin_cases i <;> [exact iq2; exact iq2; exact iw])
  have h3 : Integrable (fun x : Fin 3 → ℝ => ∏ i, f3 i (x i)) := hint _ (by
    intro i; fin_cases i <;> [exact iq2; exact iw; exact iq2])
  have h4 : Integrable (fun x : Fin 3 → ℝ => ∏ i, f4 i (x i)) := hint _ (by
    intro i; fin_cases i <;> [exact iq4; exact iw; exact iw])
  have h12 : Integrable (fun x : Fin 3 → ℝ => ∏ i, f1 i (x i) - ∏ i, f2 i (x i)) := h1.sub h2
  have h123 : Integrable (fun x : Fin 3 → ℝ =>
      ∏ i, f1 i (x i) - ∏ i, f2 i (x i) - ∏ i, f3 i (x i)) := h12.sub h3
  change ∫ x : Fin 3 → ℝ, _ ≠ 0
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_const_mul,
    integral_add h123 h4, integral_sub h12 h3, integral_sub h1 h2,
    hI, hI, hI, hI]
  simp only [Fin.prod_univ_three, f1, f2, f3, f4, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  have : (1 / 4 : ℝ) * ((∫ t, w t) * (∫ t, q2 t) * (∫ t, q2 t) -
      (∫ t, q2 t) * (∫ t, q2 t) * (∫ t, w t) - (∫ t, q2 t) * (∫ t, w t) * (∫ t, q2 t) +
      (∫ t, q4 t) * (∫ t, w t) * (∫ t, w t)) =
      (1 / 4 : ℝ) * (∫ t, w t) * ((∫ t, q4 t) * (∫ t, w t) - (∫ t, q2 t) ^ 2) := by ring
  rw [this]
  exact ne_of_gt (mul_pos (mul_pos (by norm_num) k2) k1)

end OMA.MO299077

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_299077.main) := by
  intro h
  have hne : (![2, 0] : Fin 2 → ℕ) ≠ ![0, 2] := by
    intro heq
    have := congrFun heq 0
    simp at this
  exact OMA.MO299077.integral_ne (h 2 ![2, 0] ![0, 2] hne)
