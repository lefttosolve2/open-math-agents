import OMAStatements.S_mo_313576
import Mathlib

/-!
# Proof for MO 313576

For `d ≥ 2`:
- At `z = 0`, `x ↦ 0 * x ^ d + x` is `id`, hence bijective.
- For `z ≠ 0` and any `y : ℂ`, every solution of `z * x ^ d + x = y` is a root of the
  nonzero degree-`d` polynomial `C z * X ^ d + X - C y`, giving at most `d` solutions.
- At `y = 0`, `z * x ^ d + x = x * (z * x ^ (d - 1) + 1)`, giving `0` and the `d - 1`
  distinct nonzero roots of `C z * X ^ (d - 1) + 1`, for a total of `d` solutions.
-/

theorem OMA.solution : type_of% @OMA.S_mo_313576.main := by
  intro d hd
  constructor
  · simp only [zero_mul, zero_add]
    exact Function.bijective_id
  · intro z hz
    have hd1 : 1 ≤ d - 1 := by omega
    have hpow : ∀ x : ℂ, z * x ^ d + x = x * (z * x ^ (d - 1) + 1) := by
      intro x
      conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
      ring
    constructor
    · intro y
      let P : Polynomial ℂ :=
        Polynomial.C z * Polynomial.X ^ d + (Polynomial.X - Polynomial.C y)
      have hA_deg : (Polynomial.C z * Polynomial.X ^ d).natDegree = d := by
        rw [Polynomial.natDegree_C_mul_X_pow d z hz]
      have hB_deg : (Polynomial.X - Polynomial.C y).natDegree = 1 :=
        Polynomial.natDegree_X_sub_C y
      have hP_deg : P.natDegree = d := by
        dsimp [P]
        rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega), hA_deg]
      have hP_ne : P ≠ 0 := by
        intro h0
        rw [h0, Polynomial.natDegree_zero] at hP_deg
        omega
      have hsub : {x : ℂ | z * x ^ d + x = y} ⊆ (P.roots.toFinset : Set ℂ) := by
        intro x hx
        rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP_ne]
        simp only [P, Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub]
        change z * x ^ d + (x - y) = 0
        have hx' : z * x ^ d + x = y := hx
        rw [← hx']
        ring
      calc
        {x : ℂ | z * x ^ d + x = y}.ncard
            ≤ (P.roots.toFinset : Set ℂ).ncard :=
          Set.ncard_le_ncard hsub P.roots.toFinset.finite_toSet
        _ = P.roots.toFinset.card := Set.ncard_coe_finset _
        _ ≤ P.roots.card := Multiset.toFinset_card_le _
        _ ≤ P.natDegree := Polynomial.card_roots' P
        _ = d := hP_deg
    · let m : ℕ := d - 1
      let Q : Polynomial ℂ := Polynomial.C z * Polynomial.X ^ m + 1
      have hQ_deg : Q.natDegree = m := by
        dsimp [Q]
        rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
        · exact Polynomial.natDegree_C_mul_X_pow m z hz
        · rw [Polynomial.natDegree_one, Polynomial.natDegree_C_mul_X_pow m z hz]
          exact hd1
      have hQ_ne : Q ≠ 0 := by
        intro h0
        rw [h0, Polynomial.natDegree_zero] at hQ_deg
        omega
      have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hQ_deriv : Q.derivative = Polynomial.C (z * (m : ℂ)) * Polynomial.X ^ (m - 1) := by
        dsimp [Q]
        simp [Polynomial.derivative_X_pow]
        ring
      have hQ_coprime : IsCoprime Q Q.derivative := by
        refine ⟨1, -Polynomial.C ((m : ℂ)⁻¹) * Polynomial.X, ?_⟩
        rw [hQ_deriv]
        have hx : (Polynomial.X : Polynomial ℂ) * Polynomial.X ^ (m - 1) = Polynomial.X ^ m := by
          rw [← pow_succ', Nat.sub_add_cancel hd1]
        have hzm : (m : ℂ)⁻¹ * (z * (m : ℂ)) = z := by field_simp
        calc
          1 * Q + (-Polynomial.C (m : ℂ)⁻¹ * Polynomial.X) *
              (Polynomial.C (z * (m : ℂ)) * Polynomial.X ^ (m - 1))
              = (Polynomial.C z * Polynomial.X ^ m + 1) -
                  Polynomial.C ((m : ℂ)⁻¹ * (z * (m : ℂ))) *
                    (Polynomial.X * Polynomial.X ^ (m - 1)) := by
                dsimp [Q]; simp only [Polynomial.C_mul]; ring
          _ = 1 := by
                rw [hx, hzm]
                ring
      have hQ_sep : Q.Separable := hQ_coprime
      have hQ_splits : Q.Splits := IsAlgClosed.splits Q
      have hQ_card : Q.roots.card = m := by
        rw [← Polynomial.Splits.natDegree_eq_card_roots hQ_splits, hQ_deg]
      have hQ_nodup : Q.roots.Nodup := Polynomial.nodup_roots hQ_sep
      have hQ_fcard : Q.roots.toFinset.card = m := by
        rw [Multiset.toFinset_card_of_nodup hQ_nodup, hQ_card]
      have h0_not_mem : (0 : ℂ) ∉ Q.roots.toFinset := by
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ_ne, Polynomial.IsRoot]
        simp [Q, show m ≠ 0 by omega]
      have hset : {x : ℂ | z * x ^ d + x = 0} =
          ((insert 0 Q.roots.toFinset : Finset ℂ) : Set ℂ) := by
        ext x
        simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_insert,
          Multiset.mem_toFinset, Polynomial.mem_roots hQ_ne, Polynomial.IsRoot]
        rw [hpow x, mul_eq_zero]
        simp [Q, m]
      rw [hset, Set.ncard_coe_finset, Finset.card_insert_of_notMem h0_not_mem, hQ_fcard]
      omega
