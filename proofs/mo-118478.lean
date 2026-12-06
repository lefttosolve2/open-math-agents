import OMAStatements.S_mo_118478
import Mathlib

/-!
# Spectrum family for diagonal unitary multiples of the cyclic permutation matrix

We prove `OMA.S_mo_118478.main` by showing that for any unitary diagonal vector
`d : Fin (n + 1) → ℂ`, the eigenvalues of `Matrix.diagonal d * cyc n` are
precisely the `(n + 1)`-th roots of `∏ i, d i`, matching every `(n + 1)`-th root
coset `{w ^ k * a | 1 ≤ k ≤ n + 1}` with `‖a‖ = 1` and primitive `w`.
-/

namespace OMA.P_mo_118478

open Complex

private def finOf (n t : ℕ) : Fin (n + 1) :=
  Fin.ofNat (n + 1) t

private lemma finOf_zero (n : ℕ) : finOf n 0 = 0 := by
  ext
  simp [finOf]

private lemma finOf_self (n : ℕ) : finOf n (n + 1) = 0 := by
  ext
  simp [finOf]

private lemma finOf_succ (n t : ℕ) : finOf n (t + 1) = finOf n t + 1 := by
  ext
  simp [finOf, Fin.val_add, Nat.add_mod]

private lemma finOf_val {n t : ℕ} (ht : t < n + 1) : (finOf n t).val = t := by
  simp [finOf, Nat.mod_eq_of_lt ht]

private lemma finOf_val_self {n : ℕ} (j : Fin (n + 1)) : finOf n j.val = j := by
  ext
  exact finOf_val j.isLt

private lemma mulVec_diagonal_cyc (n : ℕ) (d v : Fin (n + 1) → ℂ) (i : Fin (n + 1)) :
    ((Matrix.diagonal d * OMA.S_mo_118478.cyc n).mulVec v) i = d i * v (i - 1) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.diagonal_mul, OMA.S_mo_118478.cyc, Matrix.of_apply]
  have hsum : (∑ j : Fin (n + 1), d i * (if i = j + 1 then (1 : ℂ) else 0) * v j) =
      ∑ j : Fin (n + 1), if j = i - 1 then d i * v j else 0 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have hiff : i = j + 1 ↔ j = i - 1 := by
      rw [eq_sub_iff_add_eq, eq_comm]
    by_cases h : i = j + 1
    · have hj : j = i - 1 := hiff.mp h
      rw [if_pos h, if_pos hj, mul_one]
    · have hj : j ≠ i - 1 := fun h' => h (hiff.mpr h')
      rw [if_neg h, if_neg hj, mul_zero, zero_mul]
  rw [hsum, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]

private lemma prod_sub_mul_eq_pow_mul {n : ℕ} (d v : Fin (n + 1) → ℂ) (μ : ℂ)
    (h : ∀ i, d i * v (i - 1) = μ * v i) (i : Fin (n + 1)) :
    ∀ k : ℕ,
      (∏ t ∈ Finset.range k, d (i - finOf n t)) * v (i - finOf n k) = μ ^ k * v i
  | 0 => by simp [finOf_zero]
  | k + 1 => by
      have ih := prod_sub_mul_eq_pow_mul d v μ h i k
      have hk := h (i - finOf n k)
      have hcast : i - finOf n (k + 1) = i - finOf n k - 1 := by
        rw [finOf_succ, sub_add_eq_sub_sub]
      rw [Finset.prod_range_succ, mul_assoc, hcast, hk, pow_succ', mul_left_comm, ih, mul_assoc]

private lemma prod_sub_univ {n : ℕ} (d : Fin (n + 1) → ℂ) (i : Fin (n + 1)) :
    (∏ t ∈ Finset.range (n + 1), d (i - finOf n t)) = ∏ j : Fin (n + 1), d j := by
  have h1 : (∏ j : Fin (n + 1), d (i - finOf n j.val)) =
      ∏ t ∈ Finset.range (n + 1), d (i - finOf n t) :=
    Fin.prod_univ_eq_prod_range (fun t : ℕ => d (i - finOf n t)) (n + 1)
  have h1' : (∏ j : Fin (n + 1), d (i - finOf n j.val)) = ∏ j : Fin (n + 1), d (i - j) := by
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [finOf_val_self]
  have h2 : (∏ j : Fin (n + 1), d (i - j)) = ∏ j : Fin (n + 1), d j := by
    simpa [Equiv.subLeft_apply] using Equiv.prod_comp (Equiv.subLeft i) d
  exact h1.symm.trans (h1'.trans h2)

private lemma prod_range_succ_cast {n : ℕ} (d : Fin (n + 1) → ℂ) :
    d 0 * (∏ t ∈ Finset.range n, d (finOf n (t + 1))) = ∏ j : Fin (n + 1), d j := by
  have h1 : d 0 * (∏ t ∈ Finset.range n, d (finOf n (t + 1))) =
      ∏ t ∈ Finset.range (n + 1), d (finOf n t) := by
    rw [Finset.prod_range_succ', finOf_zero, mul_comm]
  have h2 : (∏ j : Fin (n + 1), d (finOf n j.val)) =
      ∏ t ∈ Finset.range (n + 1), d (finOf n t) :=
    Fin.prod_univ_eq_prod_range (fun t : ℕ => d (finOf n t)) (n + 1)
  have h2' : (∏ j : Fin (n + 1), d (finOf n j.val)) = ∏ j : Fin (n + 1), d j := by
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [finOf_val_self]
  exact h1.trans (h2.symm.trans h2')

private lemma fin_zero_sub_one_val (n : ℕ) : ((0 - 1 : Fin (n + 1)) : ℕ) = n := by
  have h : (0 - 1 : Fin (n + 1)) = Fin.last n := by
    apply eq_of_sub_eq_zero
    rw [sub_eq_zero]
    ext
    simp [Fin.val_last]
  rw [h, Fin.val_last]

private lemma spec_diagonal_cyc (n : ℕ) (d : Fin (n + 1) → ℂ) (hd : ∀ i, ‖d i‖ = 1) :
    OMA.S_mo_118478.spec (Matrix.diagonal d * OMA.S_mo_118478.cyc n) =
      {μ : ℂ | μ ^ (n + 1) = ∏ i : Fin (n + 1), d i} := by
  ext μ
  simp only [OMA.S_mo_118478.spec, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨v, hv, hmul⟩
    have hstep : ∀ i : Fin (n + 1), d i * v (i - 1) = μ * v i := fun i => by
      simpa [mulVec_diagonal_cyc] using congrFun hmul i
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    have hloop := prod_sub_mul_eq_pow_mul d v μ hstep i (n + 1)
    rw [finOf_self, sub_zero, prod_sub_univ] at hloop
    exact (mul_right_cancel₀ hi hloop).symm
  · intro hμ
    have hnormP : ‖∏ i : Fin (n + 1), d i‖ = 1 := by
      rw [norm_prod]
      exact Finset.prod_eq_one fun i _ => hd i
    have hμne : μ ≠ 0 := by
      intro h0
      rw [h0, zero_pow (Nat.succ_ne_zero n)] at hμ
      rw [← hμ, norm_zero] at hnormP
      exact zero_ne_one hnormP
    let v : Fin (n + 1) → ℂ :=
      fun i => (∏ t ∈ Finset.range i.val, d (finOf n (t + 1))) * μ⁻¹ ^ i.val
    refine ⟨v, ?_, ?_⟩
    · intro hv
      have hv0 : v 0 = 1 := by simp [v]
      rw [hv] at hv0
      exact zero_ne_one hv0
    · ext i
      rw [mulVec_diagonal_cyc]
      simp only [Pi.smul_apply, smul_eq_mul]
      by_cases hi0 : i = 0
      · subst hi0
        have h0val : (0 : Fin (n + 1)).val = 0 := rfl
        have hlast : (0 - 1 : Fin (n + 1)).val = n := fin_zero_sub_one_val n
        simp only [v, h0val, hlast, Finset.range_zero, Finset.prod_empty, pow_zero, mul_one]
        rw [← mul_assoc, prod_range_succ_cast, ← hμ, pow_succ']
        rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hμne, one_pow, mul_one]
      · have hpos : 0 < i.val := Nat.pos_of_ne_zero fun h => hi0 (Fin.ext h)
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
        have hm_lt : m < n + 1 := by omega
        have hn_pos : 0 < n := by
          by_contra hn0
          have hn0' : n = 0 := by omega
          exact hi0 (Fin.ext (by omega))
        have hm1_fin : i - 1 = ⟨m, hm_lt⟩ := by
          rw [sub_eq_iff_eq_add]
          ext
          change i.val = (m + (1 : Fin (n + 1)).val) % (n + 1)
          have h1val : (1 : Fin (n + 1)).val = 1 := by
            change 1 % (n + 1) = 1
            exact Nat.mod_eq_of_lt (by omega)
          rw [h1val, hm, Nat.mod_eq_of_lt (by omega : m.succ < n + 1)]
        have hm1 : (i - 1).val = m := by rw [hm1_fin]
        have him : finOf n (m + 1) = i := by
          ext
          rw [finOf_val (by omega : m + 1 < n + 1), hm]
        simp only [v, hm, hm1]
        rw [Finset.prod_range_succ, him, pow_succ']
        calc
          d i * ((∏ t ∈ Finset.range m, d (finOf n (t + 1))) * μ⁻¹ ^ m)
              = (∏ t ∈ Finset.range m, d (finOf n (t + 1))) * d i *
                  ((μ * μ⁻¹) * μ⁻¹ ^ m) := by
                rw [mul_inv_cancel₀ hμne, one_mul]
                ring
          _ = μ * ((∏ t ∈ Finset.range m, d (finOf n (t + 1))) * d i *
                  (μ⁻¹ * μ⁻¹ ^ m)) := by ring

private lemma roots_eq_pow_eq (n : ℕ) {a w : ℂ} (ha : a ≠ 0) (hw : IsPrimitiveRoot w (n + 1)) :
    {z : ℂ | ∃ k ∈ Finset.Icc 1 (n + 1), z = w ^ k * a} =
      {μ : ℂ | μ ^ (n + 1) = a ^ (n + 1)} := by
  ext μ
  simp only [Set.mem_ofPred_eq, Finset.mem_Icc]
  constructor
  · rintro ⟨k, _, rfl⟩
    rw [mul_pow, ← pow_mul, mul_comm k (n + 1), pow_mul, hw.pow_eq_one, one_pow, one_mul]
  · intro hμ
    have hpow : (μ / a) ^ (n + 1) = 1 := by
      rw [div_pow, hμ, div_self (pow_ne_zero (n + 1) ha)]
    obtain ⟨k, hk_lt, hwk⟩ := hw.eq_pow_of_pow_eq_one hpow
    by_cases hk0 : k = 0
    · refine ⟨n + 1, ⟨Nat.succ_pos n, le_rfl⟩, ?_⟩
      rw [hw.pow_eq_one]
      have h1 : μ / a = 1 := by simpa [hk0] using hwk.symm
      rw [one_mul]
      calc
        μ = (μ / a) * a := (div_mul_cancel₀ μ ha).symm
        _ = 1 * a := by rw [h1]
        _ = a := one_mul a
    · refine ⟨k, ⟨Nat.pos_of_ne_zero hk0, hk_lt.le⟩, ?_⟩
      rw [hwk]
      exact (div_mul_cancel₀ μ ha).symm

private lemma solution_aux : type_of% @OMA.S_mo_118478.main := by
  intro n
  ext s
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨d, hd, rfl⟩
    let P : ℂ := ∏ i : Fin (n + 1), d i
    have hnormP : ‖P‖ = 1 := by
      dsimp [P]
      rw [norm_prod]
      exact Finset.prod_eq_one fun i _ => hd i
    let a : ℂ := Complex.exp (((Complex.arg P / (n + 1 : ℝ)) : ℝ) * Complex.I)
    let w : ℂ := Complex.exp (2 * Real.pi * Complex.I / (n + 1 : ℕ))
    have ha_norm : ‖a‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    have ha_ne : a ≠ 0 := fun h => by
      rw [h, norm_zero] at ha_norm
      exact zero_ne_one ha_norm
    have ha_pow : a ^ (n + 1) = P := by
      dsimp [a]
      rw [← Complex.exp_nat_mul]
      have hexp : ((n + 1 : ℕ) : ℂ) * (((Complex.arg P / (n + 1 : ℝ)) : ℝ) * Complex.I) =
          (Complex.arg P : ℂ) * Complex.I := by
        push_cast
        have hn : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
        field_simp [hn]
      rw [hexp]
      have hpolar := Complex.norm_mul_exp_arg_mul_I P
      rw [hnormP, Complex.ofReal_one, one_mul] at hpolar
      exact hpolar
    have hw : IsPrimitiveRoot w (n + 1) :=
      Complex.isPrimitiveRoot_exp (n + 1) (Nat.succ_ne_zero n)
    refine ⟨a, w, ha_norm, hw, ?_⟩
    rw [spec_diagonal_cyc n d hd, roots_eq_pow_eq n ha_ne hw, ha_pow]
  · rintro ⟨a, w, ha_norm, hw, rfl⟩
    have ha_ne : a ≠ 0 := fun h => by
      rw [h, norm_zero] at ha_norm
      exact zero_ne_one ha_norm
    refine ⟨fun _ => a, fun _ => ha_norm, ?_⟩
    rw [spec_diagonal_cyc n (fun _ => a) (fun _ => ha_norm)]
    have hprod : (∏ _i : Fin (n + 1), a) = a ^ (n + 1) := by simp
    rw [hprod, roots_eq_pow_eq n ha_ne hw]

end OMA.P_mo_118478

theorem OMA.solution : type_of% @OMA.S_mo_118478.main := OMA.P_mo_118478.solution_aux
