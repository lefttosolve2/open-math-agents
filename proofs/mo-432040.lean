import OMAStatements.S_mo_432040

/-!
# Disproof of MathOverflow 432040

For every `N ≥ 3`, we construct an explicit smooth irreducible complex projective hypersurface
`X_N = V(F_N) ⊆ ℙ^{N+1}(ℂ)` of dimension `N` and degree `2N - 1`:
  `F_N(x) = ∑_{k=0}^{N-1} c_k x_{k+2} x_0^{2(N-1-k)} x_1^{2k} + ∑_{k=0}^{N-1} x_{k+2}^{2N-1}`
with `c_0 = c_{N-1} = N` and `c_k = 1` for `1 ≤ k ≤ N - 2`.

1. Smoothness: if `∇F_N(v) = 0` at `v ≠ 0`, setting `A_k = ‖c_k‖ ‖v_{k+2}‖ ‖v_0‖^{2(N-1-k)}
   ‖v_1‖^{2k}` forces `N A_k ≤ A_0` (when `‖v_1‖ ≤ ‖v_0‖`) or `N A_k ≤ A_{N-1}` (when
   `‖v_0‖ ≤ ‖v_1‖`) for `1 ≤ k ≤ N - 2`, contradicting `v_0 ∂_0 F_N(v) = 0` or `v_1 ∂_1 F_N(v) = 0`.
2. Irreducibility: any nontrivial factorization `F_N = G H` is homogeneous; restricting to
   `x_0 = 0, x_1 = 1, x_2 = t, x_{j≥3} = 0` yields `g(t) h(t) = t^{2N-1}`, forcing
   `G(e_1) = H(e_1) = 0` and hence `∂_{N+1} F_N(e_1) = 0`, contradicting `∂_{N+1} F_N(e_1) = N`.
3. Nonempty disjoint locus: for `p_0 = [e_0] ∈ X_N`, `L_2 = span(e_1, e_2 - e_3) ⊆ X_N` is
   disjoint from `p_0`.
4. Zariski isolation of `L_0 = span(e_0, e_1) ⊆ X_N` (which meets `p_0`): in the affine chart
   `p_{01} ≠ 0` on `Gr(2, N + 2)`, the `2N` defining equations of `F_1(X_N)` have linear part
   `c_k a_k, c_k b_k` and higher terms of degree `2N - 1 ≥ 5`, so Nakayama's lemma yields a
   polynomial `s` with `s(0) = 1` and `s · X_p ∈ I`. Homogenizing `s` in Plücker coordinates
   produces a nonconstant homogeneous polynomial vanishing on every line `L ≠ L_0` in `X_N`
   (hence on all of `DisjointChowLines F_N p_0`) while nonvanishing on `L_0`.
-/

namespace OMA.P_mo_432040

open OMA.S_mo_432040 MvPolynomial

private def idx0 (N : ℕ) : Fin (N + 2) := ⟨0, by omega⟩
private def idx1 (N : ℕ) : Fin (N + 2) := ⟨1, by omega⟩
private def idxShift {N : ℕ} (k : Fin N) : Fin (N + 2) := ⟨k.val + 2, by omega⟩

private lemma idxShift_ne_idx0 {N : ℕ} (k : Fin N) : idxShift k ≠ idx0 N := by
  intro h
  have := congrArg Fin.val h
  simp [idxShift, idx0] at this

private lemma idxShift_ne_idx1 {N : ℕ} (k : Fin N) : idxShift k ≠ idx1 N := by
  intro h
  have := congrArg Fin.val h
  simp [idxShift, idx1] at this

private lemma idx0_ne_idx1 (N : ℕ) : idx0 N ≠ idx1 N := by
  intro h
  have := congrArg Fin.val h
  simp [idx0, idx1] at this

private lemma idxShift_injective (N : ℕ) : Function.Injective (@idxShift N) := by
  intro j k h
  ext
  have := congrArg Fin.val h
  simp [idxShift] at this
  exact this

private def coeffC (N : ℕ) (k : Fin N) : ℂ :=
  if k.val = 0 ∨ k.val = N - 1 then (N : ℂ) else 1

private lemma coeffC_ne_zero {N : ℕ} (hN : 3 ≤ N) (k : Fin N) : coeffC N k ≠ 0 := by
  unfold coeffC
  split_ifs
  · exact Nat.cast_ne_zero.mpr (by omega)
  · exact one_ne_zero

private lemma norm_coeffC_zero {N : ℕ} (hN : 3 ≤ N) :
    ‖coeffC N ⟨0, by omega⟩‖ = (N : ℝ) := by
  simp [coeffC]

private lemma norm_coeffC_last {N : ℕ} (hN : 3 ≤ N) :
    ‖coeffC N ⟨N - 1, by omega⟩‖ = (N : ℝ) := by
  simp [coeffC]

private lemma norm_coeffC_mid {N : ℕ} {k : Fin N} (hk0 : k.val ≠ 0) (hk1 : k.val ≠ N - 1) :
    ‖coeffC N k‖ = 1 := by
  simp [coeffC, hk0, hk1]

private noncomputable def polyF (N : ℕ) : MvPolynomial (Fin (N + 2)) ℂ :=
  (∑ k : Fin N,
    C (coeffC N k) * X (idxShift k) *
      X (idx0 N) ^ (2 * (N - 1 - k.val)) * X (idx1 N) ^ (2 * k.val)) +
  ∑ k : Fin N, X (idxShift k) ^ (2 * N - 1)

private lemma polyF_isHomogeneous {N : ℕ} (hN : 3 ≤ N) :
    (polyF N).IsHomogeneous (2 * N - 1) := by
  unfold polyF
  apply IsHomogeneous.add
  · apply IsHomogeneous.sum
    intro k _
    have h1 : (C (coeffC N k) : MvPolynomial (Fin (N + 2)) ℂ).IsHomogeneous 0 :=
      isHomogeneous_C _ _
    have h2 : (X (idxShift k) : MvPolynomial (Fin (N + 2)) ℂ).IsHomogeneous 1 :=
      isHomogeneous_X _ _
    have h3 : (X (idx0 N) ^ (2 * (N - 1 - k.val)) : MvPolynomial (Fin (N + 2)) ℂ).IsHomogeneous
        (2 * (N - 1 - k.val)) := by
      simpa using (isHomogeneous_X ℂ (idx0 N)).pow (2 * (N - 1 - k.val))
    have h4 : (X (idx1 N) ^ (2 * k.val) : MvPolynomial (Fin (N + 2)) ℂ).IsHomogeneous
        (2 * k.val) := by
      simpa using (isHomogeneous_X ℂ (idx1 N)).pow (2 * k.val)
    have hprod := ((h1.mul h2).mul h3).mul h4
    have hdeg : 0 + 1 + 2 * (N - 1 - k.val) + 2 * k.val = 2 * N - 1 := by omega
    rwa [hdeg] at hprod
  · apply IsHomogeneous.sum
    intro k _
    simpa using (isHomogeneous_X ℂ (idxShift k)).pow (2 * N - 1)

private lemma eval_polyF (N : ℕ) (v : Fin (N + 2) → ℂ) :
    eval v (polyF N) =
      (∑ k : Fin N,
        coeffC N k * v (idxShift k) *
          v (idx0 N) ^ (2 * (N - 1 - k.val)) * v (idx1 N) ^ (2 * k.val)) +
      ∑ k : Fin N, v (idxShift k) ^ (2 * N - 1) := by
  simp [polyF, map_add, map_sum, map_mul, map_pow]

private lemma eval_pderiv_shift {N : ℕ} (hN : 3 ≤ N) (v : Fin (N + 2) → ℂ) (k : Fin N) :
    eval v (pderiv (idxShift k) (polyF N)) =
      coeffC N k * v (idx0 N) ^ (2 * (N - 1 - k.val)) * v (idx1 N) ^ (2 * k.val) +
        ((2 * N - 1 : ℕ) : ℂ) * v (idxShift k) ^ (2 * N - 2) := by
  have hD : 2 * N - 1 - 1 = 2 * N - 2 := by omega
  unfold polyF
  rw [map_add, map_add, map_sum, map_sum, map_sum, map_sum]
  have hsum1 :
      (∑ j : Fin N,
        eval v (pderiv (idxShift k)
          (C (coeffC N j) * X (idxShift j) *
            X (idx0 N) ^ (2 * (N - 1 - j.val)) * X (idx1 N) ^ (2 * j.val)))) =
        coeffC N k * v (idx0 N) ^ (2 * (N - 1 - k.val)) * v (idx1 N) ^ (2 * k.val) := by
    rw [Finset.sum_eq_single k]
    · simp [Derivation.leibniz, Derivation.leibniz_pow,
        (idxShift_ne_idx0 k).symm, (idxShift_ne_idx1 k).symm]
      ring
    · intro j _ hjk
      have hne : idxShift j ≠ idxShift k := fun h => hjk (idxShift_injective N h)
      simp [Derivation.leibniz, Derivation.leibniz_pow,
        hne, (idxShift_ne_idx0 k).symm, (idxShift_ne_idx1 k).symm]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  have hsum2 :
      (∑ j : Fin N, eval v (pderiv (idxShift k) (X (idxShift j) ^ (2 * N - 1)))) =
        ((2 * N - 1 : ℕ) : ℂ) * v (idxShift k) ^ (2 * N - 2) := by
    rw [Finset.sum_eq_single k]
    · simp [Derivation.leibniz_pow, hD]
    · intro j _ hjk
      have hne : idxShift j ≠ idxShift k := fun h => hjk (idxShift_injective N h)
      simp [Derivation.leibniz_pow, hne]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  rw [hsum1, hsum2]

private lemma mul_nat_mul_pow_sub_one (z : ℂ) (m : ℕ) :
    z * ((m : ℂ) * z ^ (m - 1)) = (m : ℂ) * z ^ m := by
  cases m with
  | zero => simp
  | succ m =>
    simp only [Nat.add_sub_cancel, pow_succ]
    ring

private lemma eval_mul_pderiv_zero {N : ℕ} (v : Fin (N + 2) → ℂ) :
    v (idx0 N) * eval v (pderiv (idx0 N) (polyF N)) =
      ∑ k : Fin N,
        ((2 * (N - 1 - k.val) : ℕ) : ℂ) * coeffC N k * v (idxShift k) *
          v (idx0 N) ^ (2 * (N - 1 - k.val)) * v (idx1 N) ^ (2 * k.val) := by
  unfold polyF
  rw [map_add, map_add, map_sum, map_sum, map_sum, map_sum]
  have hsum2 : (∑ j : Fin N, eval v (pderiv (idx0 N) (X (idxShift j) ^ (2 * N - 1)))) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    simp [Derivation.leibniz_pow, idxShift_ne_idx0 j]
  rw [hsum2, add_zero, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  have hterm :
      eval v (pderiv (idx0 N)
        (C (coeffC N k) * X (idxShift k) *
          X (idx0 N) ^ (2 * (N - 1 - k.val)) * X (idx1 N) ^ (2 * k.val))) =
        coeffC N k * v (idxShift k) *
          (((2 * (N - 1 - k.val) : ℕ) : ℂ) * v (idx0 N) ^ (2 * (N - 1 - k.val) - 1)) *
          v (idx1 N) ^ (2 * k.val) := by
    simp [Derivation.leibniz, Derivation.leibniz_pow,
      idxShift_ne_idx0 k, (idx0_ne_idx1 N).symm]
    ring
  rw [hterm]
  have hm := mul_nat_mul_pow_sub_one (v (idx0 N)) (2 * (N - 1 - k.val))
  calc
    v (idx0 N) *
        (coeffC N k * v (idxShift k) *
          (((2 * (N - 1 - k.val) : ℕ) : ℂ) * v (idx0 N) ^ (2 * (N - 1 - k.val) - 1)) *
          v (idx1 N) ^ (2 * k.val))
        = coeffC N k * v (idxShift k) *
            (v (idx0 N) *
              (((2 * (N - 1 - k.val) : ℕ) : ℂ) * v (idx0 N) ^ (2 * (N - 1 - k.val) - 1))) *
            v (idx1 N) ^ (2 * k.val) := by ring
    _ = coeffC N k * v (idxShift k) *
          (((2 * (N - 1 - k.val) : ℕ) : ℂ) * v (idx0 N) ^ (2 * (N - 1 - k.val))) *
          v (idx1 N) ^ (2 * k.val) := by rw [hm]
    _ = ((2 * (N - 1 - k.val) : ℕ) : ℂ) * coeffC N k * v (idxShift k) *
          v (idx0 N) ^ (2 * (N - 1 - k.val)) * v (idx1 N) ^ (2 * k.val) := by ring

private lemma eval_mul_pderiv_one {N : ℕ} (v : Fin (N + 2) → ℂ) :
    v (idx1 N) * eval v (pderiv (idx1 N) (polyF N)) =
      ∑ k : Fin N,
        ((2 * k.val : ℕ) : ℂ) * coeffC N k * v (idxShift k) *
          v (idx0 N) ^ (2 * (N - 1 - k.val)) * v (idx1 N) ^ (2 * k.val) := by
  unfold polyF
  rw [map_add, map_add, map_sum, map_sum, map_sum, map_sum]
  have hsum2 : (∑ j : Fin N, eval v (pderiv (idx1 N) (X (idxShift j) ^ (2 * N - 1)))) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    simp [Derivation.leibniz_pow, idxShift_ne_idx1 j]
  rw [hsum2, add_zero, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  have hterm :
      eval v (pderiv (idx1 N)
        (C (coeffC N k) * X (idxShift k) *
          X (idx0 N) ^ (2 * (N - 1 - k.val)) * X (idx1 N) ^ (2 * k.val))) =
        coeffC N k * v (idxShift k) * v (idx0 N) ^ (2 * (N - 1 - k.val)) *
          (((2 * k.val : ℕ) : ℂ) * v (idx1 N) ^ (2 * k.val - 1)) := by
    simp [Derivation.leibniz, Derivation.leibniz_pow,
      idxShift_ne_idx1 k, idx0_ne_idx1 N]
  rw [hterm]
  have hm := mul_nat_mul_pow_sub_one (v (idx1 N)) (2 * k.val)
  calc
    v (idx1 N) *
        (coeffC N k * v (idxShift k) * v (idx0 N) ^ (2 * (N - 1 - k.val)) *
          (((2 * k.val : ℕ) : ℂ) * v (idx1 N) ^ (2 * k.val - 1)))
        = coeffC N k * v (idxShift k) * v (idx0 N) ^ (2 * (N - 1 - k.val)) *
            (v (idx1 N) * (((2 * k.val : ℕ) : ℂ) * v (idx1 N) ^ (2 * k.val - 1))) := by ring
    _ = coeffC N k * v (idxShift k) * v (idx0 N) ^ (2 * (N - 1 - k.val)) *
          (((2 * k.val : ℕ) : ℂ) * v (idx1 N) ^ (2 * k.val)) := by rw [hm]
    _ = ((2 * k.val : ℕ) : ℂ) * coeffC N k * v (idxShift k) *
          v (idx0 N) ^ (2 * (N - 1 - k.val)) * v (idx1 N) ^ (2 * k.val) := by ring

private lemma polyF_smooth {N : ℕ} (hN : 3 ≤ N) :
    ∀ v : Fin (N + 2) → ℂ, v ≠ 0 →
      ∃ i : Fin (N + 2), eval v (pderiv i (polyF N)) ≠ 0 := by
  intro v hv
  by_contra hall
  push Not at hall
  have hshift : ∀ k : Fin N,
      ((2 * N - 1 : ℕ) : ℝ) * ‖v (idxShift k)‖ ^ (2 * N - 2) =
        ‖coeffC N k‖ * ‖v (idx0 N)‖ ^ (2 * (N - 1 - k.val)) * ‖v (idx1 N)‖ ^ (2 * k.val) := by
    intro k
    have h0 := hall (idxShift k)
    rw [eval_pderiv_shift hN] at h0
    have heq :
        ((2 * N - 1 : ℕ) : ℂ) * v (idxShift k) ^ (2 * N - 2) =
          -(coeffC N k * v (idx0 N) ^ (2 * (N - 1 - k.val)) * v (idx1 N) ^ (2 * k.val)) := by
      linear_combination h0
    have hn := congrArg (fun z : ℂ => ‖z‖) heq
    simpa [norm_mul, norm_pow, norm_neg] using hn
  let A : Fin N → ℝ := fun k =>
    ‖coeffC N k‖ * ‖v (idxShift k)‖ *
      ‖v (idx0 N)‖ ^ (2 * (N - 1 - k.val)) * ‖v (idx1 N)‖ ^ (2 * k.val)
  have hA_nonneg : ∀ k : Fin N, 0 ≤ A k := fun k => by positivity
  have hA_pow : ∀ k : Fin N,
      ((2 * N - 1 : ℕ) : ℝ) * (A k) ^ (2 * N - 2) =
        ‖coeffC N k‖ ^ (2 * N - 1) *
          (‖v (idx0 N)‖ ^ (2 * (N - 1 - k.val)) * ‖v (idx1 N)‖ ^ (2 * k.val)) ^ (2 * N - 1) := by
    intro k
    have hD : 2 * N - 1 = (2 * N - 2) + 1 := by omega
    have hk := hshift k
    dsimp only [A]
    conv_rhs => rw [hD, pow_succ, pow_succ]
    calc
      ((2 * N - 1 : ℕ) : ℝ) *
          (‖coeffC N k‖ * ‖v (idxShift k)‖ *
            ‖v (idx0 N)‖ ^ (2 * (N - 1 - k.val)) * ‖v (idx1 N)‖ ^ (2 * k.val)) ^ (2 * N - 2)
          = (((2 * N - 1 : ℕ) : ℝ) * ‖v (idxShift k)‖ ^ (2 * N - 2)) *
              ‖coeffC N k‖ ^ (2 * N - 2) *
              (‖v (idx0 N)‖ ^ (2 * (N - 1 - k.val)) *
                ‖v (idx1 N)‖ ^ (2 * k.val)) ^ (2 * N - 2) := by ring
      _ = (‖coeffC N k‖ * ‖v (idx0 N)‖ ^ (2 * (N - 1 - k.val)) * ‖v (idx1 N)‖ ^ (2 * k.val)) *
            ‖coeffC N k‖ ^ (2 * N - 2) *
            (‖v (idx0 N)‖ ^ (2 * (N - 1 - k.val)) *
              ‖v (idx1 N)‖ ^ (2 * k.val)) ^ (2 * N - 2) := by rw [hk]
      _ = ‖coeffC N k‖ ^ (2 * N - 2) * ‖coeffC N k‖ *
            ((‖v (idx0 N)‖ ^ (2 * (N - 1 - k.val)) *
              ‖v (idx1 N)‖ ^ (2 * k.val)) ^ (2 * N - 2) *
              (‖v (idx0 N)‖ ^ (2 * (N - 1 - k.val)) * ‖v (idx1 N)‖ ^ (2 * k.val))) := by ring
  by_cases h01 : v (idx0 N) = 0 ∧ v (idx1 N) = 0
  · apply hv
    funext i
    by_cases hi0 : i.val = 0
    · have : i = idx0 N := Fin.ext hi0
      rw [this, h01.1]; rfl
    · by_cases hi1 : i.val = 1
      · have : i = idx1 N := Fin.ext hi1
        rw [this, h01.2]; rfl
      · have hi2 : i.val - 2 < N := by omega
        let k : Fin N := ⟨i.val - 2, hi2⟩
        have hik : i = idxShift k := Fin.ext (by simp [idxShift, k]; omega)
        rw [hik]
        have hk := hshift k
        have hzero :
            ‖v (idx0 N)‖ ^ (2 * (N - 1 - k.val)) * ‖v (idx1 N)‖ ^ (2 * k.val) = 0 := by
          rw [h01.1, h01.2, norm_zero]
          by_cases hk0 : k.val = 0
          · have hpos : 2 * (N - 1 - k.val) ≠ 0 := by omega
            simp [zero_pow hpos]
          · have hpos : 2 * k.val ≠ 0 := by omega
            simp [zero_pow hpos]
        rw [mul_assoc, hzero, mul_zero] at hk
        have hposD : ((2 * N - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : 2 * N - 1 ≠ 0)
        have hpow0 : ‖v (idxShift k)‖ ^ (2 * N - 2) = 0 :=
          (mul_eq_zero.mp hk).resolve_left hposD
        exact norm_eq_zero.mp (eq_zero_of_pow_eq_zero hpow0)
  · have hposD : (0 : ℝ) < ((2 * N - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < 2 * N - 1)
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    rcases le_total ‖v (idx1 N)‖ ‖v (idx0 N)‖ with hle | hle
    · have hv0 : v (idx0 N) ≠ 0 := by
        intro h0
        apply h01
        refine ⟨h0, ?_⟩
        rw [h0, norm_zero] at hle
        exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
      have hnv0 : 0 < ‖v (idx0 N)‖ := norm_pos_iff.mpr hv0
      let k0 : Fin N := ⟨0, by omega⟩
      have hA0_pos : 0 < A k0 := by
        have hp := hA_pow k0
        have hrhs :
            0 < ‖coeffC N k0‖ ^ (2 * N - 1) *
              (‖v (idx0 N)‖ ^ (2 * (N - 1 - k0.val)) *
                ‖v (idx1 N)‖ ^ (2 * k0.val)) ^ (2 * N - 1) := by
          simp only [k0, Nat.sub_zero, mul_zero, pow_zero, mul_one, norm_coeffC_zero hN]
          positivity
        rw [← hp] at hrhs
        have hpow_pos : 0 < (A k0) ^ (2 * N - 2) := pos_of_mul_pos_right hrhs hposD.le
        rcases eq_or_lt_of_le (hA_nonneg k0) with h0 | hpos
        · rw [← h0, zero_pow (by omega)] at hpow_pos
          exact absurd hpow_pos (lt_irrefl 0)
        · exact hpos
      have hAk_le : ∀ k : Fin N, k.val ≠ 0 → k.val ≠ N - 1 → (N : ℝ) * A k ≤ A k0 := by
        intro k hk0 hk1
        have hmon :
            ‖v (idx0 N)‖ ^ (2 * (N - 1 - k.val)) * ‖v (idx1 N)‖ ^ (2 * k.val) ≤
              ‖v (idx0 N)‖ ^ (2 * (N - 1)) := by
          have h1 : ‖v (idx1 N)‖ ^ (2 * k.val) ≤ ‖v (idx0 N)‖ ^ (2 * k.val) :=
            pow_le_pow_left₀ (norm_nonneg _) hle _
          calc
            ‖v (idx0 N)‖ ^ (2 * (N - 1 - k.val)) * ‖v (idx1 N)‖ ^ (2 * k.val)
                ≤ ‖v (idx0 N)‖ ^ (2 * (N - 1 - k.val)) * ‖v (idx0 N)‖ ^ (2 * k.val) :=
                  mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = ‖v (idx0 N)‖ ^ (2 * (N - 1 - k.val) + 2 * k.val) := (pow_add _ _ _).symm
            _ = ‖v (idx0 N)‖ ^ (2 * (N - 1)) := by congr 1; omega
        have hpow_le :
            ((2 * N - 1 : ℕ) : ℝ) * ((N : ℝ) * A k) ^ (2 * N - 2) ≤
              ((2 * N - 1 : ℕ) : ℝ) * (A k0) ^ (2 * N - 2) := by
          rw [mul_pow, ← mul_assoc, mul_comm (((2 * N - 1 : ℕ) : ℝ)) ((N : ℝ) ^ (2 * N - 2)),
            mul_assoc, hA_pow k, hA_pow k0, norm_coeffC_mid hk0 hk1, norm_coeffC_zero hN]
          simp only [one_pow, one_mul, k0, Nat.sub_zero, mul_zero, pow_zero, mul_one]
          have hNpow : (N : ℝ) ^ (2 * N - 2) ≤ (N : ℝ) ^ (2 * N - 1) := by
            have hD : 2 * N - 1 = (2 * N - 2) + 1 := by omega
            rw [hD, pow_succ]
            have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
            nlinarith [pow_nonneg hN_pos.le (2 * N - 2)]
          have hm :
              (‖v (idx0 N)‖ ^ (2 * (N - 1 - k.val)) * ‖v (idx1 N)‖ ^ (2 * k.val)) ^ (2 * N - 1) ≤
                (‖v (idx0 N)‖ ^ (2 * (N - 1))) ^ (2 * N - 1) :=
            pow_le_pow_left₀ (by positivity) hmon _
          exact mul_le_mul hNpow hm (by positivity) (by positivity)
        have hpow_le' : ((N : ℝ) * A k) ^ (2 * N - 2) ≤ (A k0) ^ (2 * N - 2) :=
          le_of_mul_le_mul_left hpow_le hposD
        by_contra hlt
        push Not at hlt
        have hstr : (A k0) ^ (2 * N - 2) < ((N : ℝ) * A k) ^ (2 * N - 2) :=
          pow_lt_pow_left₀ hlt (hA_nonneg k0) (by omega)
        linarith
      have hz0 : v (idx0 N) * eval v (pderiv (idx0 N) (polyF N)) = 0 := by
        rw [hall (idx0 N), mul_zero]
      rw [eval_mul_pderiv_zero] at hz0
      let term0 : Fin N → ℂ := fun k =>
        ((2 * (N - 1 - k.val) : ℕ) : ℂ) * coeffC N k * v (idxShift k) *
          v (idx0 N) ^ (2 * (N - 1 - k.val)) * v (idx1 N) ^ (2 * k.val)
      have hterm0_norm : ∀ k : Fin N, ‖term0 k‖ = ((2 * (N - 1 - k.val) : ℕ) : ℝ) * A k := by
        intro k
        simp only [term0, A, norm_mul, norm_pow, Complex.norm_natCast]
        ring
      have hsplit : term0 k0 = -(∑ k ∈ Finset.univ.erase k0, term0 k) := by
        have hs := Finset.add_sum_erase Finset.univ term0 (Finset.mem_univ k0)
        change ∑ k : Fin N, term0 k = 0 at hz0
        rw [hz0] at hs
        linear_combination hs
      have hnorm_le :
          ‖term0 k0‖ ≤ ∑ k ∈ Finset.univ.erase k0, ‖term0 k‖ := by
        rw [hsplit, norm_neg]
        exact norm_sum_le _ _
      have hmid_le :
          ∑ k ∈ Finset.univ.erase k0, ‖term0 k‖ ≤
            ∑ k ∈ (Finset.univ.erase k0).erase ⟨N - 1, by omega⟩,
              ((2 * (N - 1) : ℕ) : ℝ) * (A k0 / (N : ℝ)) := by
        let klast : Fin N := ⟨N - 1, by omega⟩
        have hkl_mem : klast ∈ Finset.univ.erase k0 := by
          rw [Finset.mem_erase]
          refine ⟨?_, Finset.mem_univ _⟩
          intro h
          have := congrArg Fin.val h
          simp [klast, k0] at this
          omega
        rw [← Finset.add_sum_erase _ _ hkl_mem]
        have hkl_zero : ‖term0 klast‖ = 0 := by
          rw [hterm0_norm]
          simp [klast]
        rw [hkl_zero, zero_add]
        apply Finset.sum_le_sum
        intro k hk
        rw [Finset.mem_erase, Finset.mem_erase] at hk
        have hk1 : k.val ≠ N - 1 := fun h => hk.1 (Fin.ext h)
        have hk0' : k.val ≠ 0 := fun h => hk.2.1 (Fin.ext h)
        rw [hterm0_norm]
        have hcoeff_le : ((2 * (N - 1 - k.val) : ℕ) : ℝ) ≤ ((2 * (N - 1) : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 2 * (N - 1 - k.val) ≤ 2 * (N - 1))
        have hAk_div : A k ≤ A k0 / (N : ℝ) := by
          rw [le_div_iff₀ hN_pos, mul_comm]
          exact hAk_le k hk0' hk1
        exact mul_le_mul hcoeff_le hAk_div (hA_nonneg k) (by positivity)
      have hcard : ((Finset.univ.erase k0).erase (⟨N - 1, by omega⟩ : Fin N)).card = N - 2 := by
        let klast : Fin N := ⟨N - 1, by omega⟩
        have hkl_mem : klast ∈ Finset.univ.erase k0 := by
          rw [Finset.mem_erase]
          refine ⟨?_, Finset.mem_univ _⟩
          intro h
          have := congrArg Fin.val h
          simp [klast, k0] at this
          omega
        rw [Finset.card_erase_of_mem hkl_mem, Finset.card_erase_of_mem (Finset.mem_univ k0),
          Finset.card_univ, Fintype.card_fin]
        omega
      rw [Finset.sum_const, hcard, nsmul_eq_mul] at hmid_le
      have hLHS : ‖term0 k0‖ = ((2 * (N - 1) : ℕ) : ℝ) * A k0 := by
        rw [hterm0_norm]; simp [k0]
      have hcomb : ((2 * (N - 1) : ℕ) : ℝ) * A k0 ≤
          ((N - 2 : ℕ) : ℝ) * (((2 * (N - 1) : ℕ) : ℝ) * (A k0 / (N : ℝ))) :=
        hLHS ▸ hnorm_le.trans hmid_le
      have hpos2N : (0 : ℝ) < ((2 * (N - 1) : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 0 < 2 * (N - 1))
      have hlt : ((N - 2 : ℕ) : ℝ) < (N : ℝ) := by
        exact_mod_cast (by omega : N - 2 < N)
      have hmul := mul_le_mul_of_nonneg_right hcomb hN_pos.le
      have hrhs_eq :
          ((N - 2 : ℕ) : ℝ) * (((2 * (N - 1) : ℕ) : ℝ) * (A k0 / (N : ℝ))) * (N : ℝ) =
            ((N - 2 : ℕ) : ℝ) * (((2 * (N - 1) : ℕ) : ℝ) * A k0) := by
        field_simp [hN_pos.ne']
      rw [hrhs_eq] at hmul
      have hprod_pos : 0 < ((2 * (N - 1) : ℕ) : ℝ) * A k0 := mul_pos hpos2N hA0_pos
      nlinarith
    · have hv1 : v (idx1 N) ≠ 0 := by
        intro h1
        apply h01
        refine ⟨?_, h1⟩
        rw [h1, norm_zero] at hle
        exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
      have hnv1 : 0 < ‖v (idx1 N)‖ := norm_pos_iff.mpr hv1
      let klast : Fin N := ⟨N - 1, by omega⟩
      have hAl_pos : 0 < A klast := by
        have hp := hA_pow klast
        have hrhs :
            0 < ‖coeffC N klast‖ ^ (2 * N - 1) *
              (‖v (idx0 N)‖ ^ (2 * (N - 1 - klast.val)) *
                ‖v (idx1 N)‖ ^ (2 * klast.val)) ^ (2 * N - 1) := by
          simp only [klast, Nat.sub_self, mul_zero, pow_zero, one_mul, norm_coeffC_last hN]
          positivity
        rw [← hp] at hrhs
        have hpow_pos : 0 < (A klast) ^ (2 * N - 2) := pos_of_mul_pos_right hrhs hposD.le
        rcases eq_or_lt_of_le (hA_nonneg klast) with h0 | hpos
        · rw [← h0, zero_pow (by omega)] at hpow_pos
          exact absurd hpow_pos (lt_irrefl 0)
        · exact hpos
      have hAk_le : ∀ k : Fin N, k.val ≠ 0 → k.val ≠ N - 1 → (N : ℝ) * A k ≤ A klast := by
        intro k hk0 hk1
        have hmon :
            ‖v (idx0 N)‖ ^ (2 * (N - 1 - k.val)) * ‖v (idx1 N)‖ ^ (2 * k.val) ≤
              ‖v (idx1 N)‖ ^ (2 * (N - 1)) := by
          have h1 : ‖v (idx0 N)‖ ^ (2 * (N - 1 - k.val)) ≤
              ‖v (idx1 N)‖ ^ (2 * (N - 1 - k.val)) :=
            pow_le_pow_left₀ (norm_nonneg _) hle _
          calc
            ‖v (idx0 N)‖ ^ (2 * (N - 1 - k.val)) * ‖v (idx1 N)‖ ^ (2 * k.val)
                ≤ ‖v (idx1 N)‖ ^ (2 * (N - 1 - k.val)) * ‖v (idx1 N)‖ ^ (2 * k.val) :=
                  mul_le_mul_of_nonneg_right h1 (by positivity)
            _ = ‖v (idx1 N)‖ ^ (2 * (N - 1 - k.val) + 2 * k.val) := (pow_add _ _ _).symm
            _ = ‖v (idx1 N)‖ ^ (2 * (N - 1)) := by congr 1; omega
        have hpow_le :
            ((2 * N - 1 : ℕ) : ℝ) * ((N : ℝ) * A k) ^ (2 * N - 2) ≤
              ((2 * N - 1 : ℕ) : ℝ) * (A klast) ^ (2 * N - 2) := by
          rw [mul_pow, ← mul_assoc, mul_comm (((2 * N - 1 : ℕ) : ℝ)) ((N : ℝ) ^ (2 * N - 2)),
            mul_assoc, hA_pow k, hA_pow klast, norm_coeffC_mid hk0 hk1, norm_coeffC_last hN]
          simp only [one_pow, one_mul, klast, Nat.sub_self, mul_zero, pow_zero]
          have hNpow : (N : ℝ) ^ (2 * N - 2) ≤ (N : ℝ) ^ (2 * N - 1) := by
            have hD : 2 * N - 1 = (2 * N - 2) + 1 := by omega
            rw [hD, pow_succ]
            have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
            nlinarith [pow_nonneg hN_pos.le (2 * N - 2)]
          have hm :
              (‖v (idx0 N)‖ ^ (2 * (N - 1 - k.val)) * ‖v (idx1 N)‖ ^ (2 * k.val)) ^ (2 * N - 1) ≤
                (‖v (idx1 N)‖ ^ (2 * (N - 1))) ^ (2 * N - 1) :=
            pow_le_pow_left₀ (by positivity) hmon _
          exact mul_le_mul hNpow hm (by positivity) (by positivity)
        have hpow_le' : ((N : ℝ) * A k) ^ (2 * N - 2) ≤ (A klast) ^ (2 * N - 2) :=
          le_of_mul_le_mul_left hpow_le hposD
        by_contra hlt
        push Not at hlt
        have hstr : (A klast) ^ (2 * N - 2) < ((N : ℝ) * A k) ^ (2 * N - 2) :=
          pow_lt_pow_left₀ hlt (hA_nonneg klast) (by omega)
        linarith
      have hz1 : v (idx1 N) * eval v (pderiv (idx1 N) (polyF N)) = 0 := by
        rw [hall (idx1 N), mul_zero]
      rw [eval_mul_pderiv_one] at hz1
      let term1 : Fin N → ℂ := fun k =>
        ((2 * k.val : ℕ) : ℂ) * coeffC N k * v (idxShift k) *
          v (idx0 N) ^ (2 * (N - 1 - k.val)) * v (idx1 N) ^ (2 * k.val)
      have hterm1_norm : ∀ k : Fin N, ‖term1 k‖ = ((2 * k.val : ℕ) : ℝ) * A k := by
        intro k
        simp only [term1, A, norm_mul, norm_pow, Complex.norm_natCast]
        ring
      have hsplit : term1 klast = -(∑ k ∈ Finset.univ.erase klast, term1 k) := by
        have hs := Finset.add_sum_erase Finset.univ term1 (Finset.mem_univ klast)
        change ∑ k : Fin N, term1 k = 0 at hz1
        rw [hz1] at hs
        linear_combination hs
      have hnorm_le :
          ‖term1 klast‖ ≤ ∑ k ∈ Finset.univ.erase klast, ‖term1 k‖ := by
        rw [hsplit, norm_neg]
        exact norm_sum_le _ _
      let k0 : Fin N := ⟨0, by omega⟩
      have hmid_le :
          ∑ k ∈ Finset.univ.erase klast, ‖term1 k‖ ≤
            ∑ k ∈ (Finset.univ.erase klast).erase k0,
              ((2 * (N - 1) : ℕ) : ℝ) * (A klast / (N : ℝ)) := by
        have hk0_mem : k0 ∈ Finset.univ.erase klast := by
          rw [Finset.mem_erase]
          refine ⟨?_, Finset.mem_univ _⟩
          intro h
          have := congrArg Fin.val h
          simp [klast, k0] at this
          omega
        rw [← Finset.add_sum_erase _ _ hk0_mem]
        have hk0_zero : ‖term1 k0‖ = 0 := by
          rw [hterm1_norm]
          simp [k0]
        rw [hk0_zero, zero_add]
        apply Finset.sum_le_sum
        intro k hk
        rw [Finset.mem_erase, Finset.mem_erase] at hk
        have hk0' : k.val ≠ 0 := fun h => hk.1 (Fin.ext h)
        have hk1 : k.val ≠ N - 1 := fun h => hk.2.1 (Fin.ext h)
        rw [hterm1_norm]
        have hcoeff_le : ((2 * k.val : ℕ) : ℝ) ≤ ((2 * (N - 1) : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 2 * k.val ≤ 2 * (N - 1))
        have hAk_div : A k ≤ A klast / (N : ℝ) := by
          rw [le_div_iff₀ hN_pos, mul_comm]
          exact hAk_le k hk0' hk1
        exact mul_le_mul hcoeff_le hAk_div (hA_nonneg k) (by positivity)
      have hcard : ((Finset.univ.erase klast).erase k0).card = N - 2 := by
        have hk0_mem : k0 ∈ Finset.univ.erase klast := by
          rw [Finset.mem_erase]
          refine ⟨?_, Finset.mem_univ _⟩
          intro h
          have := congrArg Fin.val h
          simp [klast, k0] at this
          omega
        rw [Finset.card_erase_of_mem hk0_mem, Finset.card_erase_of_mem (Finset.mem_univ klast),
          Finset.card_univ, Fintype.card_fin]
        omega
      rw [Finset.sum_const, hcard, nsmul_eq_mul] at hmid_le
      have hLHS : ‖term1 klast‖ = ((2 * (N - 1) : ℕ) : ℝ) * A klast :=
        hterm1_norm klast
      have hcomb : ((2 * (N - 1) : ℕ) : ℝ) * A klast ≤
          ((N - 2 : ℕ) : ℝ) * (((2 * (N - 1) : ℕ) : ℝ) * (A klast / (N : ℝ))) :=
        hLHS ▸ hnorm_le.trans hmid_le
      have hpos2N : (0 : ℝ) < ((2 * (N - 1) : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 0 < 2 * (N - 1))
      have hlt : ((N - 2 : ℕ) : ℝ) < (N : ℝ) := by
        exact_mod_cast (by omega : N - 2 < N)
      have hmul := mul_le_mul_of_nonneg_right hcomb hN_pos.le
      have hrhs_eq :
          ((N - 2 : ℕ) : ℝ) * (((2 * (N - 1) : ℕ) : ℝ) * (A klast / (N : ℝ))) * (N : ℝ) =
            ((N - 2 : ℕ) : ℝ) * (((2 * (N - 1) : ℕ) : ℝ) * A klast) := by
        field_simp [hN_pos.ne']
      rw [hrhs_eq] at hmul
      have hprod_pos : 0 < ((2 * (N - 1) : ℕ) : ℝ) * A klast := mul_pos hpos2N hAl_pos
      nlinarith

/-! ### Irreducibility of `polyF N` -/

private lemma finsupp_sum_eq_weight {σ : Type*} (m : σ →₀ ℕ) :
    (m.sum fun _ e => e) = Finsupp.weight 1 m := by
  simp [Finsupp.weight_apply, Finsupp.sum]

private lemma homog_comp_eq_self {σ : Type*} {P : MvPolynomial σ ℂ} {d : ℕ}
    (hP : P.IsHomogeneous d) : homogeneousComponent d P = P := by
  ext m
  rw [coeff_homogeneousComponent]
  by_cases hm : coeff m P = 0
  · simp [hm]
  · have hd : Finsupp.degree m = d := (finsupp_sum_eq_weight m).trans (hP hm)
    rw [if_pos hd]

private lemma homog_comp_eq_zero {σ : Type*} {P : MvPolynomial σ ℂ} {d k : ℕ}
    (hP : P.IsHomogeneous d) (hk : k ≠ d) : homogeneousComponent k P = 0 := by
  ext m
  rw [coeff_homogeneousComponent, coeff_zero]
  by_cases hm : coeff m P = 0
  · simp [hm]
  · have hd : Finsupp.degree m = d := (finsupp_sum_eq_weight m).trans (hP hm)
    rw [if_neg (by omega)]

private noncomputable def scaleHom {σ : Type*} :
    MvPolynomial σ ℂ →+* Polynomial (MvPolynomial σ ℂ) :=
  eval₂Hom (Polynomial.C.comp C) (fun i => Polynomial.C (X i) * Polynomial.X)

private lemma scaleHom_coeff {σ : Type*} (P : MvPolynomial σ ℂ) (d : ℕ) :
    (scaleHom P).coeff d = homogeneousComponent d P := by
  induction P using MvPolynomial.induction_on' with
  | monomial s a =>
    have hms : scaleHom (monomial s a) =
        Polynomial.C (monomial s a) * Polynomial.X ^ (s.sum fun _ e => e) := by
      rw [monomial_eq, map_mul]
      have hC : scaleHom (C a : MvPolynomial σ ℂ) = Polynomial.C (C a) := by simp [scaleHom]
      have hprod :
          scaleHom (s.prod fun n e => X n ^ e) =
            Polynomial.C (s.prod fun n e => X n ^ e) *
              Polynomial.X ^ (s.sum fun _ e => e) := by
        rw [Finsupp.prod, map_prod]
        have hstep :
            (∏ x ∈ s.support, scaleHom (X x ^ s x)) =
              (∏ x ∈ s.support, Polynomial.C (X x ^ s x)) *
                (∏ x ∈ s.support, Polynomial.X ^ s x) := by
          rw [← Finset.prod_mul_distrib]
          apply Finset.prod_congr rfl
          intro x _
          simp [scaleHom, map_pow, mul_pow]
        rw [hstep, ← map_prod, Finset.prod_pow_eq_pow_sum]
        rfl
      rw [hC, hprod, ← mul_assoc, ← map_mul]
    have hhom : (monomial s a : MvPolynomial σ ℂ).IsHomogeneous (s.sum fun _ e => e) := by
      classical
      intro t ht
      rw [coeff_monomial] at ht
      by_cases h : s = t
      · subst h; exact (finsupp_sum_eq_weight s).symm
      · simp [h] at ht
    rw [hms, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases h : d = s.sum fun _ e => e
    · subst h
      rw [if_pos rfl, mul_one, homog_comp_eq_self hhom]
    · rw [if_neg h, mul_zero, homog_comp_eq_zero hhom h]
  | add p q hp hq =>
    simp [map_add, hp, hq]

private lemma scaleHom_eq_of_isHomogeneous {σ : Type*} {P : MvPolynomial σ ℂ} {D : ℕ}
    (hP : P.IsHomogeneous D) :
    scaleHom P = Polynomial.C P * Polynomial.X ^ D := by
  ext d
  rw [scaleHom_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hd : d = D
  · subst hd
    rw [if_pos rfl, mul_one, homog_comp_eq_self hP]
  · rw [if_neg hd, mul_zero, homog_comp_eq_zero hP hd]

private lemma isHomogeneous_of_comp_zero {σ : Type*} {P : MvPolynomial σ ℂ} (hP0 : P ≠ 0)
    (d : ℕ) (hcomp : ∀ k, k ≠ d → homogeneousComponent k P = 0) :
    P.IsHomogeneous d := by
  have hsumP : ∑ i ∈ Finset.range (P.totalDegree + 1), homogeneousComponent i P = P :=
    sum_homogeneousComponent P
  by_cases hmem : d ∈ Finset.range (P.totalDegree + 1)
  · have hPeq : P = homogeneousComponent d P := by
      conv_lhs => rw [← hsumP]
      rw [Finset.sum_eq_single d]
      · intro k _ hkd; exact hcomp k hkd
      · intro h; exact absurd hmem h
    rw [hPeq]
    exact homogeneousComponent_isHomogeneous d P
  · exfalso
    apply hP0
    rw [← hsumP]
    apply Finset.sum_eq_zero
    intro k hk
    exact hcomp k (fun h => hmem (h ▸ hk))

private lemma isHomogeneous_factors {σ : Type*} {F G H : MvPolynomial σ ℂ} {D : ℕ}
    (hF : F.IsHomogeneous D) (hF0 : F ≠ 0) (hGH : F = G * H) :
    ∃ dG dH : ℕ, G.IsHomogeneous dG ∧ H.IsHomogeneous dH ∧ dG + dH = D := by
  have hG0 : G ≠ 0 := by rintro rfl; exact hF0 (by simp [hGH])
  have hH0 : H ≠ 0 := by rintro rfl; exact hF0 (by simp [hGH])
  have hmul : scaleHom G * scaleHom H = Polynomial.C F * Polynomial.X ^ D := by
    rw [← map_mul, ← hGH, scaleHom_eq_of_isHomogeneous hF]
  have hsG0 : scaleHom G ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hmul
    have := congrArg (fun p => p.coeff D) hmul
    simp at this
    exact hF0 this.symm
  have hsH0 : scaleHom H ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hmul
    have := congrArg (fun p => p.coeff D) hmul
    simp at this
    exact hF0 this.symm
  have hdeg : (scaleHom G).natDegree + (scaleHom H).natDegree = D := by
    rw [← Polynomial.natDegree_mul hsG0 hsH0, hmul,
      Polynomial.natDegree_C_mul_X_pow D F hF0]
  have htdeg : (scaleHom G).natTrailingDegree + (scaleHom H).natTrailingDegree = D := by
    rw [← Polynomial.natTrailingDegree_mul hsG0 hsH0, hmul,
      Polynomial.natTrailingDegree_mul (Polynomial.C_ne_zero.mpr hF0)
        (pow_ne_zero D Polynomial.X_ne_zero),
      Polynomial.natTrailingDegree_C, Polynomial.natTrailingDegree_X_pow, zero_add]
  have hleG : (scaleHom G).natTrailingDegree ≤ (scaleHom G).natDegree :=
    Polynomial.natTrailingDegree_le_natDegree (scaleHom G)
  have hleH : (scaleHom H).natTrailingDegree ≤ (scaleHom H).natDegree :=
    Polynomial.natTrailingDegree_le_natDegree (scaleHom H)
  have heqG : (scaleHom G).natTrailingDegree = (scaleHom G).natDegree := by omega
  have heqH : (scaleHom H).natTrailingDegree = (scaleHom H).natDegree := by omega
  have hG_hom : G.IsHomogeneous (scaleHom G).natDegree :=
    isHomogeneous_of_comp_zero hG0 _ fun k hk => by
      rw [← scaleHom_coeff]
      rcases lt_or_gt_of_ne hk with hlt | hgt
      · exact Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (heqG ▸ hlt)
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt hgt
  have hH_hom : H.IsHomogeneous (scaleHom H).natDegree :=
    isHomogeneous_of_comp_zero hH0 _ fun k hk => by
      rw [← scaleHom_coeff]
      rcases lt_or_gt_of_ne hk with hlt | hgt
      · exact Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (heqH ▸ hlt)
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt hgt
  exact ⟨_, _, hG_hom, hH_hom, hdeg⟩

private lemma polyF_irreducible {N : ℕ} (hN : 3 ≤ N) : Irreducible (polyF N) := by
  have hFhom := polyF_isHomogeneous hN
  have hF0 : polyF N ≠ 0 := by
    intro h0
    let e2 : Fin (N + 2) → ℂ := Pi.single (idxShift ⟨0, by omega⟩) 1
    have hv : eval e2 (polyF N) = 1 := by
      rw [eval_polyF]
      have h1 :
          (∑ k : Fin N,
            coeffC N k * e2 (idxShift k) *
              e2 (idx0 N) ^ (2 * (N - 1 - k.val)) * e2 (idx1 N) ^ (2 * k.val)) = 0 := by
        apply Finset.sum_eq_zero
        intro k _
        have h0' : e2 (idx0 N) = 0 := Pi.single_eq_of_ne (idxShift_ne_idx0 _).symm _
        have h1' : e2 (idx1 N) = 0 := Pi.single_eq_of_ne (idxShift_ne_idx1 _).symm _
        rw [h0', h1']
        by_cases hk : k.val = 0
        · simp [zero_pow (by omega : 2 * (N - 1 - k.val) ≠ 0)]
        · simp [zero_pow (by omega : 2 * k.val ≠ 0)]
      have h2 : (∑ k : Fin N, e2 (idxShift k) ^ (2 * N - 1)) = 1 := by
        rw [Finset.sum_eq_single ⟨0, by omega⟩]
        · simp [e2]
        · intro k _ hk
          have hne : idxShift k ≠ idxShift ⟨0, by omega⟩ :=
            fun h => hk (idxShift_injective N h)
          simp [e2, Pi.single_eq_of_ne hne, zero_pow (by omega : 2 * N - 1 ≠ 0)]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [h1, h2, zero_add]
    rw [h0, map_zero] at hv
    exact zero_ne_one hv
  refine ⟨?_, ?_⟩
  · intro hu
    rcases hu with ⟨u, hu⟩
    have hmul : (polyF N) * (u⁻¹ : (MvPolynomial (Fin (N + 2)) ℂ)ˣ) = 1 := by
      rw [← hu]; exact Units.mul_inv u
    have h0 := congrArg (eval 0) hmul
    have hFzero : eval 0 (polyF N) = 0 := by
      rw [eval_polyF]
      have h1 : (∑ k : Fin N,
          coeffC N k * (0 : ℂ) * (0 : ℂ) ^ (2 * (N - 1 - k.val)) * (0 : ℂ) ^ (2 * k.val)) = 0 := by
        simp
      have h2 : (∑ k : Fin N, (0 : ℂ) ^ (2 * N - 1)) = 0 := by
        simp [zero_pow (by omega : 2 * N - 1 ≠ 0)]
      simpa using congrArg₂ (· + ·) h1 h2
    rw [map_mul, map_one, hFzero, zero_mul] at h0
    exact zero_ne_one h0
  · intro G H hGH
    by_contra hnot
    push Not at hnot
    rcases isHomogeneous_factors hFhom hF0 hGH with ⟨dG, dH, hGhom, hHhom, hdsum⟩
    have hdG : 1 ≤ dG := by
      by_contra h0
      have hd0 : dG = 0 := by omega
      subst hd0
      have hGc : G = C (coeff 0 G) := by
        conv_lhs => rw [← homog_comp_eq_self hGhom]
        exact homogeneousComponent_zero G
      have hc0 : coeff 0 G ≠ 0 := by
        intro hc
        rw [hc, map_zero] at hGc
        exact hF0 (by rw [hGH, hGc, zero_mul])
      apply hnot.1
      rw [hGc]
      exact (IsUnit.mk0 _ hc0).map C
    have hdH : 1 ≤ dH := by
      by_contra h0
      have hd0 : dH = 0 := by omega
      subst hd0
      have hHc : H = C (coeff 0 H) := by
        conv_lhs => rw [← homog_comp_eq_self hHhom]
        exact homogeneousComponent_zero H
      have hc0 : coeff 0 H ≠ 0 := by
        intro hc
        rw [hc, map_zero] at hHc
        exact hF0 (by rw [hGH, hHc, mul_zero])
      apply hnot.2
      rw [hHc]
      exact (IsUnit.mk0 _ hc0).map C
    let k0 : Fin N := ⟨0, by omega⟩
    let ψ : MvPolynomial (Fin (N + 2)) ℂ →+* Polynomial ℂ :=
      eval₂Hom Polynomial.C (fun i =>
        if i = idx1 N then 1 else if i = idxShift k0 then Polynomial.X else 0)
    have hψF : ψ (polyF N) = Polynomial.X ^ (2 * N - 1) := by
      unfold polyF
      rw [map_add, map_sum, map_sum]
      have h1 :
          (∑ k : Fin N,
            ψ (C (coeffC N k) * X (idxShift k) *
              X (idx0 N) ^ (2 * (N - 1 - k.val)) * X (idx1 N) ^ (2 * k.val))) = 0 := by
        apply Finset.sum_eq_zero
        intro k _
        simp only [ψ, map_mul, map_pow, eval₂Hom_C, eval₂Hom_X', idx0_ne_idx1 N,
          (idxShift_ne_idx0 k0).symm, ↓reduceIte]
        by_cases hk : k = k0
        · subst hk
          have hpos : 2 * (N - 1 - k0.val) ≠ 0 := by simp [k0]; omega
          simp [zero_pow hpos]
        · have hne1 : idxShift k ≠ idx1 N := idxShift_ne_idx1 k
          have hne2 : idxShift k ≠ idxShift k0 := fun h => hk (idxShift_injective N h)
          simp [hne1, hne2]
      have h2 : (∑ k : Fin N, ψ (X (idxShift k) ^ (2 * N - 1))) = Polynomial.X ^ (2 * N - 1) := by
        rw [Finset.sum_eq_single k0]
        · simp [ψ, idxShift_ne_idx1 k0]
        · intro k _ hk
          have hne1 : idxShift k ≠ idx1 N := idxShift_ne_idx1 k
          have hne2 : idxShift k ≠ idxShift k0 := fun h => hk (idxShift_injective N h)
          simp [ψ, hne1, hne2, zero_pow (by omega : 2 * N - 1 ≠ 0)]
        · intro h; exact absurd (Finset.mem_univ k0) h
      rw [h1, h2, zero_add]
    have hψ_deg : ∀ (P : MvPolynomial (Fin (N + 2)) ℂ) (d : ℕ),
        P.IsHomogeneous d → (ψ P).natDegree ≤ d := by
      intro P d hP
      rw [P.as_sum, map_sum]
      refine (Polynomial.natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le d, ?_⟩
      intro m hm
      dsimp only [Function.comp_apply]
      have hmd : (m.sum fun _ e => e) = d := by
        rw [finsupp_sum_eq_weight]
        exact hP (mem_support_iff.mp hm)
      rw [monomial_eq, map_mul, Finsupp.prod, map_prod]
      have hterm :
          ψ (C (coeff m P)) * (∏ i ∈ m.support, ψ (X i ^ m i)) =
            Polynomial.C (coeff m P) *
              (∏ i ∈ m.support,
                (if i = idx1 N then (1 : Polynomial ℂ)
                  else if i = idxShift k0 then Polynomial.X else 0) ^ m i) := by
        simp [ψ]
      rw [hterm]
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      refine (Polynomial.natDegree_prod_le _ _).trans ?_
      calc
        ∑ i ∈ m.support,
            ((if i = idx1 N then (1 : Polynomial ℂ)
              else if i = idxShift k0 then Polynomial.X else 0) ^ m i).natDegree
            ≤ ∑ i ∈ m.support, m i := by
              apply Finset.sum_le_sum
              intro i _
              split_ifs
              · simp
              · simp
              · by_cases hmi : m i = 0
                · simp [hmi]
                · simp [zero_pow hmi]
        _ = m.sum fun _ e => e := rfl
        _ = d := hmd
    have hψmul : ψ G * ψ H = Polynomial.X ^ (2 * N - 1) := by
      rw [← map_mul, ← hGH, hψF]
    have hψG0 : ψ G ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hψmul
      exact pow_ne_zero _ Polynomial.X_ne_zero hψmul.symm
    have hψH0 : ψ H ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hψmul
      exact pow_ne_zero _ Polynomial.X_ne_zero hψmul.symm
    have hnd_sum : (ψ G).natDegree + (ψ H).natDegree = 2 * N - 1 := by
      rw [← Polynomial.natDegree_mul hψG0 hψH0, hψmul, Polynomial.natDegree_X_pow]
    have hnt_sum : (ψ G).natTrailingDegree + (ψ H).natTrailingDegree = 2 * N - 1 := by
      rw [← Polynomial.natTrailingDegree_mul hψG0 hψH0, hψmul,
        Polynomial.natTrailingDegree_X_pow]
    have hndG_le := hψ_deg G dG hGhom
    have hndH_le := hψ_deg H dH hHhom
    have hntG_le := Polynomial.natTrailingDegree_le_natDegree (ψ G)
    have hntH_le := Polynomial.natTrailingDegree_le_natDegree (ψ H)
    have hntG_pos : 1 ≤ (ψ G).natTrailingDegree := by omega
    have hntH_pos : 1 ≤ (ψ H).natTrailingDegree := by omega
    have hG0_eval : (ψ G).eval 0 = 0 := by
      rw [← Polynomial.coeff_zero_eq_eval_zero]
      exact Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hntG_pos
    have hH0_eval : (ψ H).eval 0 = 0 := by
      rw [← Polynomial.coeff_zero_eq_eval_zero]
      exact Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hntH_pos
    let v1 : Fin (N + 2) → ℂ := Pi.single (idx1 N) 1
    have hψ_eval0 : ∀ P : MvPolynomial (Fin (N + 2)) ℂ, (ψ P).eval 0 = eval v1 P := by
      intro P
      change (Polynomial.evalRingHom 0).comp ψ P = eval v1 P
      congr 1
      apply MvPolynomial.ringHom_ext
      · intro c; simp [ψ]
      · intro i
        simp only [RingHom.comp_apply, Polynomial.coe_evalRingHom, ψ, eval₂Hom_X', eval_X, v1]
        by_cases hi1 : i = idx1 N
        · subst hi1; simp
        · rw [if_neg hi1, Pi.single_eq_of_ne hi1]
          split_ifs <;> simp
    have hGv1 : eval v1 G = 0 := by rw [← hψ_eval0, hG0_eval]
    have hHv1 : eval v1 H = 0 := by rw [← hψ_eval0, hH0_eval]
    let klast : Fin N := ⟨N - 1, by omega⟩
    have hpd := congrArg (fun P => eval v1 (pderiv (idxShift klast) P)) hGH
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, hGv1, hHv1,
      zero_mul, zero_mul, add_zero] at hpd
    rw [eval_pderiv_shift hN] at hpd
    have hv1_1 : v1 (idx1 N) = 1 := Pi.single_eq_same _ _
    have hv1_l : v1 (idxShift klast) = 0 := Pi.single_eq_of_ne (idxShift_ne_idx1 klast) _
    simp only [klast, Nat.sub_self, mul_zero, pow_zero, hv1_1, one_pow, mul_one, hv1_l,
      zero_pow (by omega : 2 * N - 2 ≠ 0), add_zero] at hpd
    exact coeffC_ne_zero hN klast hpd

private lemma polyF_isSmoothIrred {N : ℕ} (hN : 3 ≤ N) :
    IsSmoothIrredHypersurface N (polyF N) :=
  ⟨⟨2 * N - 1, by omega, polyF_isHomogeneous hN⟩,
   polyF_irreducible hN,
   fun v hv _ => polyF_smooth hN v hv⟩

/-! ### Explicit point `p0` and lines `L0`, `L2` -/

private def stdVec (N : ℕ) (i : Fin (N + 2)) : Fin (N + 2) → ℂ := Pi.single i 1

private noncomputable def pt0 (N : ℕ) : ProjPoint (N + 1) :=
  ⟨Submodule.span ℂ {stdVec N (idx0 N)}, by
    rw [finrank_span_singleton]
    intro h
    have := congrFun h (idx0 N)
    simp [stdVec] at this⟩

private noncomputable def pt1 (N : ℕ) : ProjPoint (N + 1) :=
  ⟨Submodule.span ℂ {stdVec N (idx1 N)}, by
    rw [finrank_span_singleton]
    intro h
    have := congrFun h (idx1 N)
    simp [stdVec] at this⟩

private lemma linIndep_pair_01 (N : ℕ) :
    LinearIndependent ℂ ![stdVec N (idx0 N), stdVec N (idx1 N)] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  fin_cases i
  · have h0 := congrFun hg (idx0 N)
    simp [Fin.sum_univ_two, stdVec, Pi.single_eq_of_ne (idx0_ne_idx1 N)] at h0
    exact h0
  · have h1 := congrFun hg (idx1 N)
    simp [Fin.sum_univ_two, stdVec, Pi.single_eq_of_ne (idx0_ne_idx1 N).symm] at h1
    exact h1

private noncomputable def line0 (N : ℕ) : ProjLine (N + 1) :=
  ⟨Submodule.span ℂ (Set.range ![stdVec N (idx0 N), stdVec N (idx1 N)]), by
    rw [finrank_span_eq_card (linIndep_pair_01 N), Fintype.card_fin]⟩

private lemma pt0_in_hypersurface {N : ℕ} (hN : 3 ≤ N) :
    PointInHypersurface (polyF N) (pt0 N) := by
  intro v hv
  rw [pt0, Submodule.mem_span_singleton] at hv
  rcases hv with ⟨c, rfl⟩
  rw [eval_polyF]
  have hsh : ∀ k : Fin N, (c • stdVec N (idx0 N)) (idxShift k) = 0 := fun k => by
    simp [stdVec, Pi.single_eq_of_ne (idxShift_ne_idx0 k)]
  simp [hsh, zero_pow (by omega : 2 * N - 1 ≠ 0)]

private lemma line0_in_hypersurface {N : ℕ} (hN : 3 ≤ N) :
    LineInHypersurface (polyF N) (line0 N) := by
  intro v hv
  have hsh : ∀ k : Fin N, v (idxShift k) = 0 := by
    intro k
    have hmem : v ∈ Submodule.span ℂ (Set.range ![stdVec N (idx0 N), stdVec N (idx1 N)]) := hv
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem
    rcases hmem with ⟨g, rfl⟩
    simp [Fin.sum_univ_two, stdVec, Pi.single_eq_of_ne (idxShift_ne_idx0 k),
      Pi.single_eq_of_ne (idxShift_ne_idx1 k)]
  rw [eval_polyF]
  simp [hsh, zero_pow (by omega : 2 * N - 1 ≠ 0)]

private lemma line0_mem_chowOutside {N : ℕ} (hN : 3 ≤ N) :
    line0 N ∈ ChowLinesOutsidePoint (polyF N) (pt0 N) := by
  refine ⟨line0_in_hypersurface hN, ?_⟩
  intro hall
  have h1le : (pt1 N).1 ≤ (line0 N).1 := by
    rw [pt1, Submodule.span_singleton_le_iff_mem]
    exact Submodule.subset_span ⟨1, rfl⟩
  have heq := hall (pt1 N) h1le
  have hmem : stdVec N (idx1 N) ∈ (pt0 N).1 := by
    rw [← heq]
    exact Submodule.subset_span (Set.mem_singleton _)
  rw [pt0, Submodule.mem_span_singleton] at hmem
  rcases hmem with ⟨c, hc⟩
  have := congrFun hc (idx1 N)
  simp [stdVec, Pi.single_eq_of_ne (idx0_ne_idx1 N).symm] at this

private def vecDiff {N : ℕ} (hN : 3 ≤ N) : Fin (N + 2) → ℂ :=
  stdVec N (idxShift ⟨0, by omega⟩) - stdVec N (idxShift ⟨1, by omega⟩)

private lemma linIndep_pair_L2 {N : ℕ} (hN : 3 ≤ N) :
    LinearIndependent ℂ ![stdVec N (idx1 N), vecDiff hN] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  fin_cases i
  · have h1 := congrFun hg (idx1 N)
    have hne0 : idx1 N ≠ idxShift ⟨0, by omega⟩ := (idxShift_ne_idx1 _).symm
    have hne1 : idx1 N ≠ idxShift ⟨1, by omega⟩ := (idxShift_ne_idx1 _).symm
    simp [Fin.sum_univ_two, vecDiff, stdVec, Pi.single_eq_of_ne hne0,
      Pi.single_eq_of_ne hne1] at h1
    exact h1
  · have h2 := congrFun hg (idxShift ⟨0, by omega⟩)
    have hne1 : idxShift (⟨0, by omega⟩ : Fin N) ≠ idx1 N := idxShift_ne_idx1 _
    have hne01 : idxShift (⟨0, by omega⟩ : Fin N) ≠ idxShift ⟨1, by omega⟩ := by
      intro h
      have := congrArg Fin.val (idxShift_injective N h)
      simp at this
    simp [Fin.sum_univ_two, vecDiff, stdVec, Pi.single_eq_of_ne hne1,
      Pi.single_eq_of_ne hne01] at h2
    exact h2

private noncomputable def line2 {N : ℕ} (hN : 3 ≤ N) : ProjLine (N + 1) :=
  ⟨Submodule.span ℂ (Set.range ![stdVec N (idx1 N), vecDiff hN]), by
    rw [finrank_span_eq_card (linIndep_pair_L2 hN), Fintype.card_fin]⟩

private lemma line2_mem_disjoint {N : ℕ} (hN : 3 ≤ N) :
    line2 hN ∈ DisjointChowLines (polyF N) (pt0 N) := by
  refine ⟨?_, ?_⟩
  · intro v hv
    have hmem : v ∈ Submodule.span ℂ (Set.range ![stdVec N (idx1 N), vecDiff hN]) := hv
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem
    rcases hmem with ⟨g, rfl⟩
    let s := g 1
    have hv0 : (∑ i : Fin 2, g i • ![stdVec N (idx1 N), vecDiff hN] i) (idx0 N) = 0 := by
      simp [Fin.sum_univ_two, vecDiff, stdVec, Pi.single_eq_of_ne (idx0_ne_idx1 N),
        Pi.single_eq_of_ne (idxShift_ne_idx0 _).symm]
    have hv_sh : ∀ k : Fin N,
        (∑ i : Fin 2, g i • ![stdVec N (idx1 N), vecDiff hN] i) (idxShift k) =
          if k.val = 0 then s else if k.val = 1 then -s else 0 := by
      intro k
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, vecDiff, Pi.sub_apply, stdVec, s]
      rw [Pi.single_eq_of_ne (idxShift_ne_idx1 k), mul_zero, zero_add]
      by_cases hk0 : k.val = 0
      · have hke : k = ⟨0, by omega⟩ := Fin.ext hk0
        have hne : idxShift (⟨0, by omega⟩ : Fin N) ≠ idxShift ⟨1, by omega⟩ := by
          intro h
          have hv := congrArg Fin.val (idxShift_injective N h)
          simp at hv
        rw [if_pos hk0, hke, Pi.single_eq_same, Pi.single_eq_of_ne hne, sub_zero, mul_one]
      · by_cases hk1 : k.val = 1
        · have hke : k = ⟨1, by omega⟩ := Fin.ext hk1
          have hne : idxShift (⟨1, by omega⟩ : Fin N) ≠ idxShift ⟨0, by omega⟩ := by
            intro h
            have hv := congrArg Fin.val (idxShift_injective N h)
            simp at hv
          rw [if_neg hk0, if_pos hk1, hke, Pi.single_eq_of_ne hne, Pi.single_eq_same, zero_sub,
            mul_neg, mul_one]
        · have hne0 : idxShift k ≠ idxShift ⟨0, by omega⟩ := by
            intro h; exact hk0 (congrArg Fin.val (idxShift_injective N h))
          have hne1 : idxShift k ≠ idxShift ⟨1, by omega⟩ := by
            intro h; exact hk1 (congrArg Fin.val (idxShift_injective N h))
          rw [if_neg hk0, if_neg hk1, Pi.single_eq_of_ne hne0, Pi.single_eq_of_ne hne1,
            sub_self, mul_zero]
    rw [eval_polyF]
    have hsum1 :
        (∑ k : Fin N,
          coeffC N k *
            (∑ i : Fin 2, g i • ![stdVec N (idx1 N), vecDiff hN] i) (idxShift k) *
            (∑ i : Fin 2, g i • ![stdVec N (idx1 N), vecDiff hN] i) (idx0 N) ^
              (2 * (N - 1 - k.val)) *
            (∑ i : Fin 2, g i • ![stdVec N (idx1 N), vecDiff hN] i) (idx1 N) ^
              (2 * k.val)) = 0 := by
      apply Finset.sum_eq_zero
      intro k _
      rw [hv0, hv_sh k]
      by_cases hk : k.val = N - 1
      · have h0 : k.val ≠ 0 := by omega
        have h1 : k.val ≠ 1 := by omega
        simp [h0, h1]
      · have hpos : 2 * (N - 1 - k.val) ≠ 0 := by omega
        simp [zero_pow hpos]
    have hsum2 :
        (∑ k : Fin N,
          (∑ i : Fin 2, g i • ![stdVec N (idx1 N), vecDiff hN] i) (idxShift k) ^
            (2 * N - 1)) = 0 := by
      have hodd : Odd (2 * N - 1) := ⟨N - 1, by omega⟩
      have hsub : (∑ k : Fin N,
          (if k.val = 0 then s else if k.val = 1 then -s else 0) ^ (2 * N - 1)) = 0 := by
        let k0 : Fin N := ⟨0, by omega⟩
        let k1 : Fin N := ⟨1, by omega⟩
        have hk1_mem : k1 ∈ Finset.univ.erase k0 := by
          rw [Finset.mem_erase]
          refine ⟨?_, Finset.mem_univ _⟩
          intro h; have := congrArg Fin.val h; simp [k0, k1] at this
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k0),
          ← Finset.add_sum_erase _ _ hk1_mem]
        have hrest :
            ∑ k ∈ (Finset.univ.erase k0).erase k1,
              (if k.val = 0 then s else if k.val = 1 then -s else 0) ^ (2 * N - 1) = 0 := by
          apply Finset.sum_eq_zero
          intro k hk
          rw [Finset.mem_erase, Finset.mem_erase] at hk
          have h1 : k.val ≠ 1 := fun h => hk.1 (Fin.ext h)
          have h0 : k.val ≠ 0 := fun h => hk.2.1 (Fin.ext h)
          simp [h0, h1, zero_pow (by omega : 2 * N - 1 ≠ 0)]
        rw [hrest, add_zero]
        simp only [k0, k1, ↓reduceIte, one_ne_zero, hodd.neg_pow]
        ring
      simpa only [hv_sh] using hsub
    rw [hsum1, hsum2, add_zero]
  · intro hle
    have hmem : stdVec N (idx0 N) ∈ (line2 hN).1 :=
      hle (Submodule.subset_span (Set.mem_singleton _))
    rw [line2, Submodule.mem_span_range_iff_exists_fun] at hmem
    rcases hmem with ⟨g, hg⟩
    have h0 := congrFun hg (idx0 N)
    simp [Fin.sum_univ_two, vecDiff, stdVec, Pi.single_eq_of_ne (idx0_ne_idx1 N),
      Pi.single_eq_of_ne (idxShift_ne_idx0 _).symm] at h0

/-! ### Zariski isolation of `line0 N` via Nakayama's Lemma and Plücker homogenization -/

private noncomputable def lineEq (N : ℕ) (p : Fin N × Fin 2) :
    MvPolynomial (Fin N × Fin 2) ℂ :=
  C (coeffC N p.1) * X p +
    C (((2 * N - 1).choose (2 * p.1.val + p.2.val) : ℕ) : ℂ) *
      ∑ j : Fin N,
        X (j, (0 : Fin 2)) ^ (2 * N - 1 - (2 * p.1.val + p.2.val)) *
          X (j, (1 : Fin 2)) ^ (2 * p.1.val + p.2.val)

private lemma eval_lineEq_zero_of_line {N : ℕ} (hN : 3 ≤ N)
    (a b : Fin N → ℂ)
    (hF : ∀ t : ℂ,
      eval (fun i : Fin (N + 2) =>
        if i.val = 0 then 1
        else if i.val = 1 then t
        else a ⟨i.val - 2, by omega⟩ + t * b ⟨i.val - 2, by omega⟩) (polyF N) = 0) :
    ∀ p : Fin N × Fin 2,
      eval (fun q : Fin N × Fin 2 => if q.2 = 0 then a q.1 else b q.1) (lineEq N p) = 0 := by
  let ab : Fin N × Fin 2 → ℂ := fun q => if q.2 = 0 then a q.1 else b q.1
  let P : Polynomial ℂ :=
    ∑ k : Fin N,
      (Polynomial.C (eval ab (lineEq N (k, 0))) * Polynomial.X ^ (2 * k.val) +
       Polynomial.C (eval ab (lineEq N (k, 1))) * Polynomial.X ^ (2 * k.val + 1))
  have hP_eval : ∀ t : ℂ, P.eval t = 0 := by
    intro t
    let v : Fin (N + 2) → ℂ := fun i =>
      if i.val = 0 then 1
      else if i.val = 1 then t
      else a ⟨i.val - 2, by omega⟩ + t * b ⟨i.val - 2, by omega⟩
    have hv0 : v (idx0 N) = 1 := by simp [v, idx0]
    have hv1 : v (idx1 N) = t := by simp [v, idx1]
    have hvsh : ∀ k : Fin N, v (idxShift k) = a k + t * b k := fun k => by
      simp [v, idxShift]
    have hP_eq : P.eval t = eval v (polyF N) := by
      rw [eval_polyF]
      simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, hv0, one_pow, mul_one,
        hv1, hvsh]
      have hlin :
          (∑ k : Fin N,
            (coeffC N k * a k * t ^ (2 * k.val) +
              coeffC N k * b k * t ^ (2 * k.val + 1))) =
          ∑ k : Fin N, coeffC N k * (a k + t * b k) * t ^ (2 * k.val) := by
        apply Finset.sum_congr rfl
        intro k _
        rw [pow_succ]
        ring
      have hbin :
          (∑ k : Fin N,
            ((((2 * N - 1).choose (2 * k.val) : ℕ) : ℂ) *
                (∑ j : Fin N, a j ^ (2 * N - 1 - 2 * k.val) * b j ^ (2 * k.val)) *
                t ^ (2 * k.val) +
             (((2 * N - 1).choose (2 * k.val + 1) : ℕ) : ℂ) *
                (∑ j : Fin N, a j ^ (2 * N - 1 - (2 * k.val + 1)) * b j ^ (2 * k.val + 1)) *
                t ^ (2 * k.val + 1))) =
          ∑ j : Fin N, (a j + t * b j) ^ (2 * N - 1) := by
        have hswap :
            (∑ k : Fin N,
              ((((2 * N - 1).choose (2 * k.val) : ℕ) : ℂ) *
                  (∑ j : Fin N, a j ^ (2 * N - 1 - 2 * k.val) * b j ^ (2 * k.val)) *
                  t ^ (2 * k.val) +
               (((2 * N - 1).choose (2 * k.val + 1) : ℕ) : ℂ) *
                  (∑ j : Fin N, a j ^ (2 * N - 1 - (2 * k.val + 1)) * b j ^ (2 * k.val + 1)) *
                  t ^ (2 * k.val + 1))) =
            ∑ j : Fin N,
              ∑ k : Fin N,
                (a j ^ (2 * N - 1 - 2 * k.val) * (t * b j) ^ (2 * k.val) *
                    (((2 * N - 1).choose (2 * k.val) : ℕ) : ℂ) +
                 a j ^ (2 * N - 1 - (2 * k.val + 1)) * (t * b j) ^ (2 * k.val + 1) *
                    (((2 * N - 1).choose (2 * k.val + 1) : ℕ) : ℂ)) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro k _
          rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul,
            ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro j _
          rw [mul_pow, mul_pow]
          ring
        rw [hswap]
        apply Finset.sum_congr rfl
        intro j _
        rw [add_comm (a j) (t * b j), add_pow]
        have hrange :
            ∑ m ∈ Finset.range (2 * N - 1 + 1),
              (t * b j) ^ m * a j ^ (2 * N - 1 - m) * ((2 * N - 1).choose m : ℂ) =
            ∑ m ∈ Finset.range (2 * N),
              a j ^ (2 * N - 1 - m) * (t * b j) ^ m * ((2 * N - 1).choose m : ℂ) := by
          have h2N : 2 * N - 1 + 1 = 2 * N := by omega
          rw [h2N]
          apply Finset.sum_congr rfl
          intro m _
          ring
        rw [hrange]
        have hpair : ∀ n : ℕ, ∀ f : ℕ → ℂ,
            (∑ k : Fin n, (f (2 * k.val) + f (2 * k.val + 1))) =
              ∑ m ∈ Finset.range (2 * n), f m := by
          intro n f
          induction n with
          | zero => simp
          | succ n ih =>
            rw [Fin.sum_univ_castSucc]
            simp only [Fin.val_castSucc, Fin.val_last]
            rw [ih]
            have h2s : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
            rw [h2s, Finset.sum_range_succ, Finset.sum_range_succ, add_assoc]
        exact hpair N (fun m => a j ^ (2 * N - 1 - m) * (t * b j) ^ m *
          ((2 * N - 1).choose m : ℂ))
      have heval_le : ∀ k : Fin N,
          eval ab (lineEq N (k, 0)) * t ^ (2 * k.val) +
            eval ab (lineEq N (k, 1)) * t ^ (2 * k.val + 1) =
          (coeffC N k * a k * t ^ (2 * k.val) +
            coeffC N k * b k * t ^ (2 * k.val + 1)) +
          ((((2 * N - 1).choose (2 * k.val) : ℕ) : ℂ) *
              (∑ j : Fin N, a j ^ (2 * N - 1 - 2 * k.val) * b j ^ (2 * k.val)) *
              t ^ (2 * k.val) +
           (((2 * N - 1).choose (2 * k.val + 1) : ℕ) : ℂ) *
              (∑ j : Fin N, a j ^ (2 * N - 1 - (2 * k.val + 1)) * b j ^ (2 * k.val + 1)) *
              t ^ (2 * k.val + 1)) := by
        intro k
        simp only [lineEq, map_add, map_mul, map_sum, map_pow, eval_C, eval_X, ab,
          ↓reduceIte, Fin.isValue, Fin.val_zero, add_zero, Fin.val_one, one_ne_zero]
        ring
      rw [Finset.sum_congr rfl (fun k _ => heval_le k), Finset.sum_add_distrib, hlin, hbin]
    rw [hP_eq]
    exact hF t
  have hP0 : P = 0 := Polynomial.funext (fun t => by simp [hP_eval t])
  rintro ⟨k0, r0⟩
  have hcoeff := congrArg (fun q : Polynomial ℂ => q.coeff (2 * k0.val + r0.val)) hP0
  simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_add, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, Polynomial.coeff_zero] at hcoeff
  rw [Finset.sum_eq_single k0] at hcoeff
  · fin_cases r0
    · simp at hcoeff
      exact hcoeff
    · simp at hcoeff
      exact hcoeff
  · intro k _ hkp
    have hne0 : 2 * k0.val + r0.val ≠ 2 * k.val := by
      intro h
      apply hkp
      ext
      have hp2 : r0.val < 2 := r0.isLt
      omega
    have hne1 : 2 * k0.val + r0.val ≠ 2 * k.val + 1 := by
      intro h
      apply hkp
      ext
      have hp2 : r0.val < 2 := r0.isLt
      omega
    simp [hne0, hne1]
  · intro h; exact absurd (Finset.mem_univ k0) h

private lemma exists_nakayama_poly {N : ℕ} (hN : 3 ≤ N) :
    ∃ s : MvPolynomial (Fin N × Fin 2) ℂ,
      eval 0 s = 1 ∧
      ∀ p : Fin N × Fin 2, s * X p ∈ Ideal.span (Set.range (lineEq N)) := by
  let R := MvPolynomial (Fin N × Fin 2) ℂ
  let I : Ideal R := Ideal.span (Set.range (lineEq N))
  let 𝔪 : Ideal R := Ideal.span (Set.range (X : Fin N × Fin 2 → R))
  let mk : R →ₗ[R] R ⧸ (I : Submodule R R) := Submodule.mkQ (I : Submodule R R)
  let M : Submodule R (R ⧸ (I : Submodule R R)) := Submodule.map mk (𝔪 : Submodule R R)
  have h𝔪_fg : (𝔪 : Submodule R R).FG :=
    Submodule.fg_span (Set.finite_range (X : Fin N × Fin 2 → R))
  have hM_fg : M.FG := Submodule.FG.map mk h𝔪_fg
  have hmk_mul : ∀ (r y : R), mk (r * y) = r • mk y := fun r y => by
    change mk (r • y) = r • mk y
    exact map_smul mk r y
  have hle : M ≤ 𝔪 • M := by
    rintro _ ⟨x, hx, rfl⟩
    have hmem : x ∈ (𝔪 : Submodule R R) := hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
    · rintro _ ⟨p, rfl⟩
      let c_inv : R := -(C (coeffC N p.1)⁻¹)
      let c_bin : R := C (((2 * N - 1).choose (2 * p.1.val + p.2.val) : ℕ) : ℂ)
      let S_p : R := ∑ j : Fin N,
        X (j, (0 : Fin 2)) ^ (2 * N - 1 - (2 * p.1.val + p.2.val)) *
          X (j, (1 : Fin 2)) ^ (2 * p.1.val + p.2.val)
      have heq_quot : mk (X p) = mk (c_inv * (c_bin * S_p)) := by
        rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
        have hlin : lineEq N p ∈ I := Ideal.subset_span ⟨p, rfl⟩
        have hscaled : C (coeffC N p.1)⁻¹ * lineEq N p ∈ I := I.mul_mem_left _ hlin
        have hc : C (coeffC N p.1)⁻¹ * C (coeffC N p.1) = (1 : R) := by
          rw [← map_mul, inv_mul_cancel₀ (coeffC_ne_zero hN p.1), map_one]
        have hcalc : X p - c_inv * (c_bin * S_p) = C (coeffC N p.1)⁻¹ * lineEq N p := by
          dsimp only [c_inv, c_bin, S_p]
          unfold lineEq
          calc
            X p - -(C (coeffC N p.1)⁻¹) *
                (C (((2 * N - 1).choose (2 * p.1.val + p.2.val) : ℕ) : ℂ) *
                  ∑ j : Fin N,
                    X (j, (0 : Fin 2)) ^ (2 * N - 1 - (2 * p.1.val + p.2.val)) *
                      X (j, (1 : Fin 2)) ^ (2 * p.1.val + p.2.val))
                = 1 * X p + C (coeffC N p.1)⁻¹ *
                    (C (((2 * N - 1).choose (2 * p.1.val + p.2.val) : ℕ) : ℂ) *
                      ∑ j : Fin N,
                        X (j, (0 : Fin 2)) ^ (2 * N - 1 - (2 * p.1.val + p.2.val)) *
                          X (j, (1 : Fin 2)) ^ (2 * p.1.val + p.2.val)) := by ring
            _ = (C (coeffC N p.1)⁻¹ * C (coeffC N p.1)) * X p + C (coeffC N p.1)⁻¹ *
                    (C (((2 * N - 1).choose (2 * p.1.val + p.2.val) : ℕ) : ℂ) *
                      ∑ j : Fin N,
                        X (j, (0 : Fin 2)) ^ (2 * N - 1 - (2 * p.1.val + p.2.val)) *
                          X (j, (1 : Fin 2)) ^ (2 * p.1.val + p.2.val)) := by rw [hc]
            _ = C (coeffC N p.1)⁻¹ *
                  (C (coeffC N p.1) * X p +
                    C (((2 * N - 1).choose (2 * p.1.val + p.2.val) : ℕ) : ℂ) *
                      ∑ j : Fin N,
                        X (j, (0 : Fin 2)) ^ (2 * N - 1 - (2 * p.1.val + p.2.val)) *
                          X (j, (1 : Fin 2)) ^ (2 * p.1.val + p.2.val)) := by ring
        rw [hcalc]
        exact hscaled
      rw [heq_quot, hmk_mul, hmk_mul]
      refine Submodule.smul_mem _ c_inv (Submodule.smul_mem _ c_bin ?_)
      dsimp only [S_p]
      rw [map_sum]
      refine Submodule.sum_mem _ fun j _ => ?_
      set m := 2 * p.1.val + p.2.val
      have hm_lt : m ≤ 2 * N - 1 := by
        have hp1 := p.1.isLt
        have hp2 := p.2.isLt
        omega
      by_cases h1 : 2 ≤ 2 * N - 1 - m
      · have heq : 2 * N - 1 - m = (2 * N - 1 - m - 2) + 1 + 1 := by omega
        rw [heq, pow_succ, pow_succ]
        have hfac :
            X (j, (0 : Fin 2)) ^ (2 * N - 1 - m - 2) * X (j, (0 : Fin 2)) *
              X (j, (0 : Fin 2)) * X (j, (1 : Fin 2)) ^ m =
              (X (j, (0 : Fin 2)) : R) *
                (X (j, (0 : Fin 2)) ^ (2 * N - 1 - m - 2) * X (j, (1 : Fin 2)) ^ m *
                  X (j, (0 : Fin 2))) := by ring
        rw [hfac, hmk_mul]
        refine Submodule.smul_mem_smul (Ideal.subset_span ⟨(j, 0), rfl⟩) ?_
        exact ⟨_, Ideal.mul_mem_left 𝔪 _ (Ideal.subset_span ⟨(j, 0), rfl⟩), rfl⟩
      · have h2 : 2 ≤ m := by omega
        have heq : m = (m - 2) + 1 + 1 := by omega
        have hpow : (X (j, (1 : Fin 2)) : R) ^ m =
            X (j, (1 : Fin 2)) ^ (m - 2) * X (j, (1 : Fin 2)) * X (j, (1 : Fin 2)) := by
          conv_lhs => rw [heq]
          rw [pow_succ, pow_succ]
        rw [hpow]
        have hfac :
            X (j, (0 : Fin 2)) ^ (2 * N - 1 - m) *
              (X (j, (1 : Fin 2)) ^ (m - 2) * X (j, (1 : Fin 2)) * X (j, (1 : Fin 2))) =
              (X (j, (1 : Fin 2)) : R) *
                (X (j, (0 : Fin 2)) ^ (2 * N - 1 - m) * X (j, (1 : Fin 2)) ^ (m - 2) *
                  X (j, (1 : Fin 2))) := by ring
        rw [hfac, hmk_mul]
        refine Submodule.smul_mem_smul (Ideal.subset_span ⟨(j, 1), rfl⟩) ?_
        exact ⟨_, Ideal.mul_mem_left 𝔪 _ (Ideal.subset_span ⟨(j, 1), rfl⟩), rfl⟩
    · rw [map_zero]; exact Submodule.zero_mem _
    · intro a b _ _ ha hb; rw [map_add]; exact Submodule.add_mem _ ha hb
    · intro r a _ ha; rw [map_smul]; exact Submodule.smul_mem _ r ha
  rcases Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul 𝔪 M hM_fg hle with
    ⟨s, hs1, hsM⟩
  refine ⟨s, ?_, ?_⟩
  · have hker : ∀ y ∈ 𝔪, eval 0 y = 0 := by
      intro y hy
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨p, rfl⟩; simp
      · exact map_zero (eval 0)
      · intro a b _ _ ha hb; rw [map_add, ha, hb, add_zero]
      · intro r a _ ha; rw [smul_eq_mul, map_mul, ha, mul_zero]
    have h0 := hker (s - 1) hs1
    rw [map_sub, map_one, sub_eq_zero] at h0
    exact h0
  · intro p
    have hz := hsM (mk (X p)) ⟨X p, Ideal.subset_span ⟨p, rfl⟩, rfl⟩
    rw [← hmk_mul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hz
    exact hz

private def pluckerIdx {N : ℕ} (p : Fin N × Fin 2) : Fin (N + 2) × Fin (N + 2) :=
  if p.2 = 0 then (idxShift p.1, idx1 N) else (idx0 N, idxShift p.1)

private noncomputable def homogenizePlucker {N : ℕ}
    (s : MvPolynomial (Fin N × Fin 2) ℂ) :
    MvPolynomial (Fin (N + 2) × Fin (N + 2)) ℂ :=
  ∑ m ∈ s.support,
    C (coeff m s) *
      X (idx0 N, idx1 N) ^ (s.totalDegree + 1 - (m.sum fun _ e => e)) *
      ∏ p ∈ m.support, X (pluckerIdx p) ^ m p

private lemma homogenizePlucker_isHomogeneous {N : ℕ}
    (s : MvPolynomial (Fin N × Fin 2) ℂ) :
    (homogenizePlucker s).IsHomogeneous (s.totalDegree + 1) := by
  unfold homogenizePlucker
  apply IsHomogeneous.sum
  intro m hm
  have hmle : (m.sum fun _ e => e) ≤ s.totalDegree := le_totalDegree hm
  have h1 : (C (coeff m s) : MvPolynomial (Fin (N + 2) × Fin (N + 2)) ℂ).IsHomogeneous 0 :=
    isHomogeneous_C _ _
  have h2 :
      (X (idx0 N, idx1 N) ^ (s.totalDegree + 1 - (m.sum fun _ e => e)) :
        MvPolynomial (Fin (N + 2) × Fin (N + 2)) ℂ).IsHomogeneous
        (s.totalDegree + 1 - (m.sum fun _ e => e)) := by
    simpa using (isHomogeneous_X ℂ (idx0 N, idx1 N)).pow _
  have h3 :
      (∏ p ∈ m.support,
        (X (pluckerIdx p) : MvPolynomial (Fin (N + 2) × Fin (N + 2)) ℂ) ^ m p).IsHomogeneous
        (m.sum fun _ e => e) := by
    change IsHomogeneous _ (∑ p ∈ m.support, m p)
    refine IsHomogeneous.prod m.support _ (fun p => m p) ?_
    intro p _
    simpa using (isHomogeneous_X ℂ (pluckerIdx p)).pow (m p)
  have hprod := (h1.mul h2).mul h3
  have hdeg : 0 + (s.totalDegree + 1 - (m.sum fun _ e => e)) + (m.sum fun _ e => e) =
      s.totalDegree + 1 := by omega
  rwa [hdeg] at hprod

private lemma eval_homogenizePlucker_zero_p01 {N : ℕ}
    (s : MvPolynomial (Fin N × Fin 2) ℂ) (x : Fin (N + 2) × Fin (N + 2) → ℂ)
    (hx : x (idx0 N, idx1 N) = 0) :
    eval x (homogenizePlucker s) = 0 := by
  unfold homogenizePlucker
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro m hm
  have hmle : (m.sum fun _ e => e) ≤ s.totalDegree := le_totalDegree hm
  have hpos : s.totalDegree + 1 - (m.sum fun _ e => e) ≠ 0 := by omega
  simp [hx, zero_pow hpos]

private lemma eval_homogenizePlucker_chart {N : ℕ}
    (s : MvPolynomial (Fin N × Fin 2) ℂ) (w0 w1 : Fin (N + 2) → ℂ)
    (hw00 : w0 (idx0 N) = 1) (hw01 : w0 (idx1 N) = 0)
    (hw10 : w1 (idx0 N) = 0) (hw11 : w1 (idx1 N) = 1) :
    eval (pluckerVec w0 w1) (homogenizePlucker s) =
      eval (fun p : Fin N × Fin 2 =>
        if p.2 = 0 then w0 (idxShift p.1) else w1 (idxShift p.1)) s := by
  unfold homogenizePlucker
  conv_rhs => rw [s.as_sum]
  rw [map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro m _
  have hp01 : pluckerVec w0 w1 (idx0 N, idx1 N) = 1 := by
    simp [pluckerVec, hw00, hw01, hw10, hw11]
  have hpi : ∀ p : Fin N × Fin 2,
      pluckerVec w0 w1 (pluckerIdx p) =
        if p.2 = 0 then w0 (idxShift p.1) else w1 (idxShift p.1) := by
    intro p
    unfold pluckerIdx pluckerVec
    split_ifs <;> simp [hw00, hw01, hw10, hw11]
  simp only [map_mul, map_pow, map_prod, eval_C, eval_X, hp01, one_pow, mul_one, hpi,
    eval_monomial]
  rfl

private lemma eval_homog_smul {σ : Type*} {P : MvPolynomial σ ℂ} {k : ℕ}
    (hP : P.IsHomogeneous k) (c : ℂ) (x : σ → ℂ) :
    eval (c • x) P = c ^ k * eval x P := by
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have hmk : (m.sum fun _ e => e) = k := by
    rw [finsupp_sum_eq_weight]
    exact hP (mem_support_iff.mp hm)
  simp only [eval_monomial, Finsupp.prod, Pi.smul_apply, smul_eq_mul, mul_pow,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  change coeff m P * (c ^ (m.sum fun _ e => e) * ∏ i ∈ m.support, x i ^ m i) =
    c ^ k * (coeff m P * ∏ i ∈ m.support, x i ^ m i)
  rw [hmk]
  ring

private lemma line0_isolated_plucker {N : ℕ} (hN : 3 ≤ N) :
    ∃ (k : ℕ) (P : MvPolynomial (Fin (N + 2) × Fin (N + 2)) ℂ),
      1 ≤ k ∧ P.IsHomogeneous k ∧
      ¬ VanishesOnLine P (line0 N) ∧
      ∀ L : ProjLine (N + 1), LineInHypersurface (polyF N) L → L ≠ line0 N →
        VanishesOnLine P L := by
  rcases exists_nakayama_poly hN with ⟨s, hs0, hsI⟩
  refine ⟨s.totalDegree + 1, homogenizePlucker s, by omega,
    homogenizePlucker_isHomogeneous s, ?_, ?_⟩
  · intro hvan
    have he0 : stdVec N (idx0 N) ∈ (line0 N).1 := Submodule.subset_span ⟨0, rfl⟩
    have he1 : stdVec N (idx1 N) ∈ (line0 N).1 := Submodule.subset_span ⟨1, rfl⟩
    have hz := hvan _ _ he0 he1
    rw [eval_homogenizePlucker_chart s _ _
      (by simp [stdVec])
      (by simp [stdVec, Pi.single_eq_of_ne (idx0_ne_idx1 N).symm])
      (by simp [stdVec, Pi.single_eq_of_ne (idx0_ne_idx1 N)])
      (by simp [stdVec])] at hz
    have hzero : (fun p : Fin N × Fin 2 =>
        if p.2 = 0 then stdVec N (idx0 N) (idxShift p.1)
        else stdVec N (idx1 N) (idxShift p.1)) = 0 := by
      funext p
      split_ifs <;> simp [stdVec, Pi.single_eq_of_ne (idxShift_ne_idx0 p.1),
        Pi.single_eq_of_ne (idxShift_ne_idx1 p.1)]
    rw [hzero, hs0] at hz
    exact one_ne_zero hz
  · intro L hL hne u v hu hv
    set Δ := pluckerVec u v (idx0 N, idx1 N)
    by_cases hΔ : Δ = 0
    · exact eval_homogenizePlucker_zero_p01 s _ hΔ
    · let w0 : Fin (N + 2) → ℂ := Δ⁻¹ • (v (idx1 N) • u - u (idx1 N) • v)
      let w1 : Fin (N + 2) → ℂ := Δ⁻¹ • (-v (idx0 N) • u + u (idx0 N) • v)
      have hw0_mem : w0 ∈ L.1 :=
        L.1.smul_mem _ (L.1.sub_mem (L.1.smul_mem _ hu) (L.1.smul_mem _ hv))
      have hw1_mem : w1 ∈ L.1 :=
        L.1.smul_mem _ (L.1.add_mem (L.1.smul_mem _ hu) (L.1.smul_mem _ hv))
      have hw00 : w0 (idx0 N) = 1 := by
        simp only [w0, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        have : v (idx1 N) * u (idx0 N) - u (idx1 N) * v (idx0 N) = Δ := by
          simp [Δ, pluckerVec]; ring
        rw [this, inv_mul_cancel₀ hΔ]
      have hw01 : w0 (idx1 N) = 0 := by
        simp only [w0, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        ring
      have hw10 : w1 (idx0 N) = 0 := by
        simp only [w1, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
        ring
      have hw11 : w1 (idx1 N) = 1 := by
        simp only [w1, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
        have : -v (idx0 N) * u (idx1 N) + u (idx0 N) * v (idx1 N) = Δ := by
          simp [Δ, pluckerVec]; ring
        rw [this, inv_mul_cancel₀ hΔ]
      have hpl_eq : pluckerVec u v = Δ • pluckerVec w0 w1 := by
        funext idx
        simp only [pluckerVec, Pi.smul_apply, smul_eq_mul, w0, w1, Pi.sub_apply, Pi.add_apply]
        have hΔ' : Δ = u (idx0 N) * v (idx1 N) - u (idx1 N) * v (idx0 N) := rfl
        field_simp [hΔ]
        rw [hΔ']
        ring
      rw [hpl_eq, eval_homog_smul (homogenizePlucker_isHomogeneous s),
        eval_homogenizePlucker_chart s w0 w1 hw00 hw01 hw10 hw11]
      let a : Fin N → ℂ := fun k => w0 (idxShift k)
      let b : Fin N → ℂ := fun k => w1 (idxShift k)
      let ab : Fin N × Fin 2 → ℂ := fun p => if p.2 = 0 then a p.1 else b p.1
      have hF_t : ∀ t : ℂ,
          eval (fun i : Fin (N + 2) =>
            if i.val = 0 then 1
            else if i.val = 1 then t
            else a ⟨i.val - 2, by omega⟩ + t * b ⟨i.val - 2, by omega⟩) (polyF N) = 0 := by
        intro t
        have hvec_eq :
            (fun i : Fin (N + 2) =>
              if i.val = 0 then 1
              else if i.val = 1 then t
              else a ⟨i.val - 2, by omega⟩ + t * b ⟨i.val - 2, by omega⟩) =
            w0 + t • w1 := by
          funext i
          by_cases hi0 : i.val = 0
          · have : i = idx0 N := Fin.ext hi0
            subst this
            simp only [hi0, ↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hw00, hw10,
              mul_zero, add_zero]
          · by_cases hi1 : i.val = 1
            · have : i = idx1 N := Fin.ext hi1
              subst this
              simp only [hi1, ↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hw01,
                hw11, mul_one, zero_add]
              simp
            · simp only [hi0, hi1, ↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul, a, b]
              have hik : idxShift (⟨i.val - 2, by omega⟩ : Fin N) = i :=
                Fin.ext (by simp [idxShift]; omega)
              rw [hik]
        rw [hvec_eq]
        exact hL _ (L.1.add_mem hw0_mem (L.1.smul_mem t hw1_mem))
      have heq0 := eval_lineEq_zero_of_line hN a b hF_t
      have hI0 : ∀ r ∈ Ideal.span (Set.range (lineEq N)), eval ab r = 0 := by
        intro r hr
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hr
        · rintro _ ⟨p, rfl⟩; exact heq0 p
        · simp
        · intro x y _ _ hx hy; simp [hx, hy]
        · intro c x _ hx; simp [hx]
      have hs_zero : eval ab s = 0 := by
        by_contra hs_ne
        have hab0 : ∀ p : Fin N × Fin 2, ab p = 0 := by
          intro p
          have hmul0 := hI0 (s * X p) (hsI p)
          rw [map_mul, eval_X] at hmul0
          exact (mul_eq_zero.mp hmul0).resolve_left hs_ne
        have hw0_e0 : w0 = stdVec N (idx0 N) := by
          funext i
          by_cases hi0 : i.val = 0
          · have : i = idx0 N := Fin.ext hi0
            subst this; simp [stdVec, hw00]
          · by_cases hi1 : i.val = 1
            · have : i = idx1 N := Fin.ext hi1
              subst this; simp [stdVec, hw01, Pi.single_eq_of_ne (idx0_ne_idx1 N).symm]
            · let k : Fin N := ⟨i.val - 2, by omega⟩
              have hik : i = idxShift k := Fin.ext (by simp [idxShift, k]; omega)
              rw [hik]
              have ha0 : a k = 0 := by simpa [ab] using hab0 (k, 0)
              simp [stdVec, Pi.single_eq_of_ne (idxShift_ne_idx0 k), a] at ha0 ⊢
              exact ha0
        have hw1_e1 : w1 = stdVec N (idx1 N) := by
          funext i
          by_cases hi0 : i.val = 0
          · have : i = idx0 N := Fin.ext hi0
            subst this; simp [stdVec, hw10, Pi.single_eq_of_ne (idx0_ne_idx1 N)]
          · by_cases hi1 : i.val = 1
            · have : i = idx1 N := Fin.ext hi1
              subst this; simp [stdVec, hw11]
            · let k : Fin N := ⟨i.val - 2, by omega⟩
              have hik : i = idxShift k := Fin.ext (by simp [idxShift, k]; omega)
              rw [hik]
              have hb0 : b k = 0 := by simpa [ab] using hab0 (k, 1)
              simp [stdVec, Pi.single_eq_of_ne (idxShift_ne_idx1 k), b] at hb0 ⊢
              exact hb0
        have hle : (line0 N).1 ≤ L.1 := by
          rw [line0, Submodule.span_le]
          rintro _ ⟨j, rfl⟩
          fin_cases j
          · simpa [hw0_e0] using hw0_mem
          · simpa [hw1_e1] using hw1_mem
        have heqL : L = line0 N := by
          apply Subtype.ext
          exact (Submodule.eq_of_le_of_finrank_eq hle (by rw [L.2, (line0 N).2])).symm
        exact hne heqL
      change Δ ^ (s.totalDegree + 1) * eval ab s = 0
      rw [hs_zero, mul_zero]

end OMA.P_mo_432040

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_432040.main) := by
  intro hmain
  rcases hmain with ⟨C₀, hC₀⟩
  let N := max C₀ 3
  have hCN : C₀ ≤ N := le_max_left C₀ 3
  have h3N : 3 ≤ N := le_max_right C₀ 3
  have hdense :=
    hC₀ N hCN (OMA.P_mo_432040.polyF N) (OMA.P_mo_432040.polyF_isSmoothIrred h3N)
      (OMA.P_mo_432040.pt0 N) (OMA.P_mo_432040.pt0_in_hypersurface h3N)
      ⟨OMA.P_mo_432040.line2 h3N, OMA.P_mo_432040.line2_mem_disjoint h3N⟩
  rcases OMA.P_mo_432040.line0_isolated_plucker h3N with ⟨k, P, hk, hPhom, hnot0, hvan_other⟩
  have hvan_disj : ∀ L ∈ OMA.S_mo_432040.DisjointChowLines
      (OMA.P_mo_432040.polyF N) (OMA.P_mo_432040.pt0 N),
      OMA.S_mo_432040.VanishesOnLine P L := by
    intro L hL
    apply hvan_other L hL.1
    intro heq
    apply hL.2
    rw [heq]
    rw [OMA.P_mo_432040.pt0, Submodule.span_singleton_le_iff_mem]
    exact Submodule.subset_span ⟨0, rfl⟩
  exact hnot0 (hdense k P hk hPhom hvan_disj (OMA.P_mo_432040.line0 N)
    (OMA.P_mo_432040.line0_mem_chowOutside h3N))
