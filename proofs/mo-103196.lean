import OMAStatements.S_mo_103196
import Mathlib.Tactic

/-!
# Proof of mo-103196

Proves that over `ZMod 2`, `X + 1 ≠ 0` and for every `N ≥ 6`,
`weight (f N * (X + 1)) + weight (g N * (X + 1)) < weight (f N) + weight (g N)`.
Indeed `f N` has 5 distinct nonzero terms `{N, 3, 2, 1, 0}` and `g N` has 6 distinct
nonzero terms `{N, 4, 3, 2, 1, 0}`, giving RHS `11`, whereas over `ZMod 2` both
`f N * (X + 1) = X ^ (N + 1) + X ^ N + X ^ 4 + 1` and
`g N * (X + 1) = X ^ (N + 1) + X ^ N + X ^ 5 + 1` have at most 4 nonzero terms each (`8 < 11`).
-/

namespace OMA.Proof.mo_103196

open OMA.S_mo_103196 Polynomial

private lemma weight_add_le (p q : (ZMod 2)[X]) : weight (p + q) ≤ weight p + weight q := by
  unfold weight
  exact (Finset.card_le_card support_add).trans (Finset.card_union_le _ _)

private lemma weight_X_pow_le (k : ℕ) : weight (X ^ k : (ZMod 2)[X]) ≤ 1 := by
  unfold weight
  rw [support_X_pow]
  simp

private lemma weight_one_le : weight (1 : (ZMod 2)[X]) ≤ 1 := by
  unfold weight
  have h1 : (1 : (ZMod 2)[X]) = C 1 := rfl
  rw [h1, support_C (by decide)]
  simp

private lemma two_eq_zero_poly : (2 : (ZMod 2)[X]) = 0 := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  rw [← map_ofNat (C : ZMod 2 →+* (ZMod 2)[X]) 2, h2, map_zero]

private lemma weight_f {N : ℕ} (hN : 6 ≤ N) : weight (f N) = 5 := by
  unfold weight f
  have hsupp : (X ^ N + X ^ 3 + X ^ 2 + X + 1 : (ZMod 2)[X]).support = {N, 3, 2, 1, 0} := by
    ext k
    simp only [mem_support_iff, coeff_add, coeff_X_pow, coeff_X, coeff_one, Finset.mem_insert,
      Finset.mem_singleton]
    by_cases hkN : k = N
    · subst hkN
      simp [show k ≠ 3 by omega, show k ≠ 2 by omega, show k ≠ 1 by omega,
        show 1 ≠ k by omega, show k ≠ 0 by omega]
    · rw [if_neg hkN]
      simp only [hkN, false_or, eq_comm (a := 1) (b := k)]
      by_cases hk3 : k = 3 <;> by_cases hk2 : k = 2 <;>
        by_cases hk1 : k = 1 <;> by_cases hk0 : k = 0 <;>
        simp [hk3, hk2, hk1, hk0]
  rw [hsupp]
  have hNmem : N ∉ ({3, 2, 1, 0} : Finset ℕ) := by simp; omega
  rw [Finset.card_insert_of_notMem hNmem]
  decide

private lemma weight_g {N : ℕ} (hN : 6 ≤ N) : weight (g N) = 6 := by
  unfold weight g
  have hsupp : (X ^ N + X ^ 4 + X ^ 3 + X ^ 2 + X + 1 : (ZMod 2)[X]).support = {N, 4, 3, 2, 1, 0} := by
    ext k
    simp only [mem_support_iff, coeff_add, coeff_X_pow, coeff_X, coeff_one, Finset.mem_insert,
      Finset.mem_singleton]
    by_cases hkN : k = N
    · subst hkN
      simp [show k ≠ 4 by omega, show k ≠ 3 by omega, show k ≠ 2 by omega,
        show k ≠ 1 by omega, show 1 ≠ k by omega, show k ≠ 0 by omega]
    · rw [if_neg hkN]
      simp only [hkN, false_or, eq_comm (a := 1) (b := k)]
      by_cases hk4 : k = 4 <;> by_cases hk3 : k = 3 <;> by_cases hk2 : k = 2 <;>
        by_cases hk1 : k = 1 <;> by_cases hk0 : k = 0 <;>
        simp [hk4, hk3, hk2, hk1, hk0]
  rw [hsupp]
  have hNmem : N ∉ ({4, 3, 2, 1, 0} : Finset ℕ) := by simp; omega
  rw [Finset.card_insert_of_notMem hNmem]
  decide

end OMA.Proof.mo_103196

open OMA.Proof.mo_103196 OMA.S_mo_103196 Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_103196.main := by
  intro N hN
  refine ⟨?_, ?_⟩
  · intro h0
    have hc := congrArg (fun p : (ZMod 2)[X] => p.coeff 1) h0
    simp only [coeff_add, coeff_X, coeff_one, coeff_zero] at hc
    exact absurd hc (by decide)
  · have hfp : f N * (X + 1) = X ^ (N + 1) + X ^ N + X ^ 4 + 1 := by
      unfold f
      have h2 := two_eq_zero_poly
      linear_combination (X ^ 3 + X ^ 2 + X) * h2
    have hgp : g N * (X + 1) = X ^ (N + 1) + X ^ N + X ^ 5 + 1 := by
      unfold g
      have h2 := two_eq_zero_poly
      linear_combination (X ^ 4 + X ^ 3 + X ^ 2 + X) * h2
    have wfp : weight (f N * (X + 1)) ≤ 4 := by
      rw [hfp]
      have h1 := weight_add_le (X ^ (N + 1) + X ^ N + X ^ 4) 1
      have h2 := weight_add_le (X ^ (N + 1) + X ^ N) (X ^ 4)
      have h3 := weight_add_le (X ^ (N + 1)) (X ^ N)
      have a1 := weight_X_pow_le (N + 1)
      have a2 := weight_X_pow_le N
      have a3 := weight_X_pow_le 4
      have a4 := weight_one_le
      omega
    have wgp : weight (g N * (X + 1)) ≤ 4 := by
      rw [hgp]
      have h1 := weight_add_le (X ^ (N + 1) + X ^ N + X ^ 5) 1
      have h2 := weight_add_le (X ^ (N + 1) + X ^ N) (X ^ 5)
      have h3 := weight_add_le (X ^ (N + 1)) (X ^ N)
      have a1 := weight_X_pow_le (N + 1)
      have a2 := weight_X_pow_le N
      have a3 := weight_X_pow_le 5
      have a4 := weight_one_le
      omega
    rw [weight_f hN, weight_g hN]
    omega
