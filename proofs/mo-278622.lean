import OMAStatements.S_mo_278622
import Mathlib

/-!
# Proof for mo-278622: Logistic-binomial transition distribution and binary-power Cayley–Hamilton identity

1. Nonnegativity `0 ≤ mass M b₀ b₁ t v` follows by induction on `t` from `0 ≤ success ≤ 1`.
2. Total probability `∑ v ∈ Finset.range (M + 1), mass M b₀ b₁ t v = 1` follows from the binomial
   theorem `add_pow` on each row of `transition` and induction on `t`.
3. Defining the `(m + 1) × (m + 1)` upper-triangular transition matrix `A u v = transition M b₀ b₁ u v`,
   its characteristic polynomial equals `characteristic M m b₀ b₁` (`∏ u, (X - C (A u u))`),
   and `(A ^ t) ⟨0, _⟩ v = mass M b₀ b₁ t v` for all `v : Fin (m + 1)`.
   By Cayley–Hamilton (`Matrix.aeval_self_charpoly A`) and modular binary powering `binaryRun P t`,
   `aeval A (binaryPower P t) = A ^ t`, `(binaryPower P t).natDegree ≤ m`, and
   `(binaryRun P t).2 = if t = 0 then 0 else t.log2 + 1`.
-/

namespace OMA.P_mo_278622

open Polynomial
open scoped BigOperators
open OMA.S_mo_278622

private lemma success_nonneg (b₀ b₁ : ℝ) (u : ℕ) : 0 ≤ success b₀ b₁ u := by
  unfold success
  positivity

private lemma success_le_one (b₀ b₁ : ℝ) (u : ℕ) : success b₀ b₁ u ≤ 1 := by
  unfold success
  have hexp : 0 < Real.exp (-(b₀ + b₁ * u)) := Real.exp_pos _
  rw [div_le_one (by linarith)]
  linarith

private lemma transition_nonneg (M : ℕ) (b₀ b₁ : ℝ) (u v : ℕ) :
    0 ≤ transition M b₀ b₁ u v := by
  unfold transition
  split_ifs
  · have h1 := success_nonneg b₀ b₁ u
    have h2 : 0 ≤ 1 - success b₀ b₁ u := sub_nonneg.mpr (success_le_one b₀ b₁ u)
    positivity
  · exact le_rfl

private lemma transition_eq_zero_of_lt {M : ℕ} {b₀ b₁ : ℝ} {u v : ℕ} (h : v < u) :
    transition M b₀ b₁ u v = 0 := by
  unfold transition
  rw [if_neg (by omega)]

private lemma mass_nonneg (M : ℕ) (b₀ b₁ : ℝ) : ∀ t v : ℕ, 0 ≤ mass M b₀ b₁ t v
  | 0, v => by unfold mass; split_ifs <;> norm_num
  | t + 1, v => by
    unfold mass
    exact Finset.sum_nonneg (fun u _ => mul_nonneg (mass_nonneg M b₀ b₁ t u) (transition_nonneg M b₀ b₁ u v))

private lemma sum_transition_eq_one (M : ℕ) (b₀ b₁ : ℝ) {u : ℕ} (hu : u ≤ M) :
    ∑ v ∈ Finset.range (M + 1), transition M b₀ b₁ u v = 1 := by
  have hsplit : M + 1 = u + (M - u + 1) := by omega
  rw [hsplit, Finset.sum_range_add]
  have hzero : ∑ v ∈ Finset.range u, transition M b₀ b₁ u v = 0 :=
    Finset.sum_eq_zero (fun v hv => transition_eq_zero_of_lt (Finset.mem_range.mp hv))
  rw [hzero, zero_add]
  have hterm : (∑ k ∈ Finset.range (M - u + 1), transition M b₀ b₁ u (u + k)) =
      ∑ k ∈ Finset.range (M - u + 1),
        ((M - u).choose k : ℝ) * success b₀ b₁ u ^ k * (1 - success b₀ b₁ u) ^ (M - u - k) := by
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hk' : k < M - u + 1 := Finset.mem_range.mp hk
    unfold transition
    rw [if_pos (by omega)]
    have h1 : u + k - u = k := by omega
    have h2 : M - (u + k) = M - u - k := by omega
    rw [h1, h2]
  rw [hterm]
  have hbin := add_pow (success b₀ b₁ u) (1 - success b₀ b₁ u) (M - u)
  simp only [add_sub_cancel, one_pow] at hbin
  refine Eq.trans (Finset.sum_congr rfl (fun k _ => ?_)) hbin.symm
  ring

private lemma mass_sum_eq_one (M : ℕ) (b₀ b₁ : ℝ) :
    ∀ t : ℕ, ∑ v ∈ Finset.range (M + 1), mass M b₀ b₁ t v = 1
  | 0 => by
    unfold mass
    rw [Finset.sum_ite_eq']
    simp
  | t + 1 => by
    have ih := mass_sum_eq_one M b₀ b₁ t
    have hstep : ∀ v ∈ Finset.range (M + 1),
        mass M b₀ b₁ (t + 1) v =
          ∑ u ∈ Finset.range (M + 1), mass M b₀ b₁ t u * transition M b₀ b₁ u v := by
      intro v hv
      have hvM : v < M + 1 := Finset.mem_range.mp hv
      have hsub : M + 1 = (v + 1) + (M - v) := by omega
      have hsum : ∑ u ∈ Finset.range (M + 1), mass M b₀ b₁ t u * transition M b₀ b₁ u v =
          ∑ u ∈ Finset.range (v + 1), mass M b₀ b₁ t u * transition M b₀ b₁ u v := by
        rw [hsub, Finset.sum_range_add]
        have htail : (∑ x ∈ Finset.range (M - v),
            mass M b₀ b₁ t (v + 1 + x) * transition M b₀ b₁ (v + 1 + x) v) = 0 := by
          refine Finset.sum_eq_zero (fun x _ => ?_)
          rw [transition_eq_zero_of_lt (by omega), mul_zero]
        rw [htail, add_zero]
      rw [hsum]
      rfl
    rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
    have hrow : ∀ u ∈ Finset.range (M + 1),
        (∑ v ∈ Finset.range (M + 1), mass M b₀ b₁ t u * transition M b₀ b₁ u v) =
          mass M b₀ b₁ t u := by
      intro u hu
      rw [← Finset.mul_sum, sum_transition_eq_one M b₀ b₁ (by have := Finset.mem_range.mp hu; omega),
        mul_one]
    rw [Finset.sum_congr rfl hrow]
    exact ih

private noncomputable def transMat (M m : ℕ) (b₀ b₁ : ℝ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  fun u v => transition M b₀ b₁ u.val v.val

private lemma transMat_charpoly {M m : ℕ} (hm : m ≤ M) (b₀ b₁ : ℝ) :
    (transMat M m b₀ b₁).charpoly = characteristic M m b₀ b₁ := by
  rw [Matrix.charpoly]
  have htri : ((transMat M m b₀ b₁).charmatrix).BlockTriangular id := by
    intro i j hij
    have hne : i ≠ j := ne_of_gt hij
    have h0 : transMat M m b₀ b₁ i j = 0 := transition_eq_zero_of_lt hij
    simp [hne, h0]
  rw [Matrix.det_of_isUpperTriangular htri]
  refine Finset.prod_congr rfl (fun u _ => ?_)
  rw [Matrix.charmatrix_apply_eq]
  have hdiag : transMat M m b₀ b₁ u u = (1 - success b₀ b₁ u.val) ^ (M - u.val) := by
    unfold transMat transition
    have huM : u.val ≤ M := by omega
    rw [if_pos ⟨le_rfl, huM⟩]
    simp [Nat.choose_zero_right]
  rw [hdiag]

private lemma transMat_pow_apply {M m : ℕ} (b₀ b₁ : ℝ) :
    ∀ (t : ℕ) (v : Fin (m + 1)),
      (transMat M m b₀ b₁ ^ t) ⟨0, Nat.zero_lt_succ m⟩ v = mass M b₀ b₁ t v.val
  | 0, v => by
    rw [pow_zero, Matrix.one_apply]
    unfold mass
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (congrArg Fin.val h1).symm h2
    · exact absurd (Fin.ext h2.symm) h1
    · rfl
  | t + 1, v => by
    rw [pow_succ, Matrix.mul_apply]
    have ih := transMat_pow_apply (M := M) (m := m) b₀ b₁ t
    have hcongr : (∑ u : Fin (m + 1),
          (transMat M m b₀ b₁ ^ t) ⟨0, Nat.zero_lt_succ m⟩ u * transMat M m b₀ b₁ u v) =
        ∑ u : Fin (m + 1), mass M b₀ b₁ t u.val * transition M b₀ b₁ u.val v.val := by
      refine Finset.sum_congr rfl (fun u _ => ?_)
      rw [ih u, transMat]
    rw [hcongr, Fin.sum_univ_eq_sum_range (fun u => mass M b₀ b₁ t u * transition M b₀ b₁ u v.val)]
    have hsub : m + 1 = (v.val + 1) + (m - v.val) := by omega
    have hrg : Finset.range (m + 1) = Finset.range (v.val + 1 + (m - v.val)) :=
      congrArg Finset.range hsub
    rw [hrg, Finset.sum_range_add]
    have htail : (∑ x ∈ Finset.range (m - v.val),
        mass M b₀ b₁ t (v.val + 1 + x) * transition M b₀ b₁ (v.val + 1 + x) v.val) = 0 := by
      refine Finset.sum_eq_zero (fun x _ => ?_)
      rw [transition_eq_zero_of_lt (by omega), mul_zero]
    rw [htail, add_zero]
    rfl

private lemma characteristic_monic_deg (M m : ℕ) (b₀ b₁ : ℝ) :
    (characteristic M m b₀ b₁).Monic ∧ (characteristic M m b₀ b₁).natDegree = m + 1 := by
  let f : Fin (m + 1) → ℝ[X] := fun u => X - C ((1 - success b₀ b₁ u.val) ^ (M - u.val))
  have hgen : ∀ k (g : Fin k → ℝ[X]), (∀ i, (g i).Monic) → (∀ i, (g i).natDegree = 1) →
      (∏ i, g i).Monic ∧ (∏ i, g i).natDegree = k := by
    intro k g hg_m hg_d
    induction k with
    | zero => simp [monic_one]
    | succ k ih =>
      rw [Fin.prod_univ_succ]
      obtain ⟨hm, hd⟩ := ih (fun i => g i.succ) (fun i => hg_m i.succ) (fun i => hg_d i.succ)
      refine ⟨(hg_m 0).mul hm, ?_⟩
      rw [(hg_m 0).natDegree_mul' hm.ne_zero, hg_d 0, hd, add_comm]
  exact hgen (m + 1) f (fun _ => monic_X_sub_C _) (fun _ => natDegree_X_sub_C _)

private lemma binaryRun_spec {M m : ℕ} (hm : m ≤ M) (b₀ b₁ : ℝ) (t : ℕ) :
    let P := characteristic M m b₀ b₁
    let A := transMat M m b₀ b₁
    (binaryRun P t).1.natDegree ≤ m ∧
      aeval A (binaryRun P t).1 = A ^ t ∧
      (binaryRun P t).2 = if t = 0 then 0 else t.log2 + 1 := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    dsimp only
    obtain ⟨hP_monic, hP_deg⟩ := characteristic_monic_deg M m b₀ b₁
    have hP_eval : aeval (transMat M m b₀ b₁) (characteristic M m b₀ b₁) = 0 := by
      rw [← transMat_charpoly hm b₀ b₁]
      exact Matrix.aeval_self_charpoly (transMat M m b₀ b₁)
    cases t with
    | zero =>
      simp [binaryRun]
    | succ n =>
      have hk_lt : (n + 1) / 2 < n + 1 := Nat.div_lt_self (Nat.succ_pos n) (by omega)
      obtain ⟨hk_deg, hk_eval, hk_cnt⟩ := ih ((n + 1) / 2) hk_lt
      rw [binaryRun]
      refine ⟨?_, ?_, ?_⟩
      · have hne1 : characteristic M m b₀ b₁ ≠ 1 := by
          intro h1
          have := congrArg natDegree h1
          rw [hP_deg, natDegree_one] at this
          omega
        have hlt := natDegree_modByMonic_lt
          ((binaryRun (characteristic M m b₀ b₁) ((n + 1) / 2)).1 ^ 2 * X ^ ((n + 1) % 2))
          hP_monic hne1
        rw [hP_deg] at hlt
        dsimp only
        omega
      · have hmod := modByMonic_add_div
          ((binaryRun (characteristic M m b₀ b₁) ((n + 1) / 2)).1 ^ 2 * X ^ ((n + 1) % 2))
          (characteristic M m b₀ b₁)
        have heq : aeval (transMat M m b₀ b₁)
            (((binaryRun (characteristic M m b₀ b₁) ((n + 1) / 2)).1 ^ 2 * X ^ ((n + 1) % 2)) %ₘ
              characteristic M m b₀ b₁) =
            aeval (transMat M m b₀ b₁)
              ((binaryRun (characteristic M m b₀ b₁) ((n + 1) / 2)).1 ^ 2 * X ^ ((n + 1) % 2)) := by
          have ha := congrArg (aeval (transMat M m b₀ b₁)) hmod
          rw [map_add, map_mul, hP_eval, zero_mul, add_zero] at ha
          exact ha
        dsimp only
        rw [heq, map_mul, map_pow, map_pow, aeval_X, hk_eval]
        rw [← pow_mul, ← pow_add, mul_comm ((n + 1) / 2) 2, Nat.div_add_mod]
      · dsimp only
        rw [if_neg (Nat.succ_ne_zero n), hk_cnt]
        split_ifs with hk0
        · have hn0 : n = 0 := by omega
          subst hn0
          rfl
        · conv_rhs => rw [Nat.log2_def, if_pos (by omega : 2 ≤ n + 1)]

end OMA.P_mo_278622

/-- Complete proof of `OMA.S_mo_278622.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_278622.main := by
  intro M m hm b₀ b₁ t
  open Polynomial OMA.P_mo_278622 OMA.S_mo_278622 in
  refine ⟨mass_nonneg M b₀ b₁ t, mass_sum_eq_one M b₀ b₁ t, ?_⟩
  dsimp only
  obtain ⟨hdeg, heval, hcnt⟩ := binaryRun_spec hm b₀ b₁ t
  refine ⟨hdeg, ?_, hcnt⟩
  set P := characteristic M m b₀ b₁
  set R := binaryPower P t
  set A := transMat M m b₀ b₁
  have hR_sum : R = ∑ j ∈ Finset.range (m + 1), C (R.coeff j) * X ^ j := by
    have hdeg' : R.natDegree ≤ m := hdeg
    conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow R]
    refine Finset.sum_subset (fun x hx => Finset.mem_range.mpr (by rw [Finset.mem_range] at hx; omega))
      (fun j _ hj => ?_)
    rw [Finset.mem_range, not_lt] at hj
    rw [coeff_eq_zero_of_natDegree_lt (by omega), C_0, zero_mul]
  have hpow_eq : A ^ t = ∑ j ∈ Finset.range (m + 1), R.coeff j • (A ^ j) := by
    rw [← heval]
    change aeval A R = _
    conv_lhs => rw [hR_sum]
    simp only [map_sum, map_mul, aeval_C, map_pow, aeval_X, Algebra.smul_def]
  have hm_lt : m < m + 1 := Nat.lt_succ_self m
  rw [← transMat_pow_apply (M := M) (m := m) b₀ b₁ t ⟨m, hm_lt⟩, hpow_eq]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [transMat_pow_apply (M := M) (m := m) b₀ b₁ j ⟨m, hm_lt⟩]
