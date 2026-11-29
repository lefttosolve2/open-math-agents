import OMAStatements.S_oeis_a301421
import Mathlib

/-!
# Proof of OEIS A301421

We prove the generating function identity for `OMA.S_oeis_a301421.main` via a general
multinomial logarithmic-derivative identity on formal power series `ℚ⟦X⟧`.

For any `m ≥ 1` and coefficients `c : Fin m → ℚ`, let `P = ∑ i, C (c i) * X ^ (i + 1)` and
`L = ∑ r ≥ 1, (1 / r) • P ^ r`. Comparing the multinomial expansion of `coeff k (P ^ r)` with
the identity `(1 - P) * derivative L = derivative P` and instantiating at
`c i = C(m, i + 1)` and `c i = (-1)^i * C(m, i + 1)` yields generating functions for both
`∑ μ, absCoeff m k μ` and `∑ μ, meanCoeff m k μ`, whose average gives `a m k`.
-/

namespace OMA.A301421Proof

open OMA.S_oeis_a301421 PowerSeries

/-- Unsigned version of `meanCoeff m k μ` (omitting the sign `(-1) ^ (k + count μ)`). -/
private def absCoeff (m k : ℕ) (μ : Fin m → ℕ) : ℚ :=
  (k : ℚ) / (m : ℚ) *
    (((count μ - 1).factorial : ℚ) / ∏ i, ((μ i).factorial : ℚ)) *
      ∏ i, ((m.choose (i.val + 1) : ℕ) : ℚ) ^ μ i

private lemma meanCoeff_eq (m k : ℕ) (μ : Fin m → ℕ) :
    meanCoeff m k μ = (-1) ^ (k + count μ) * absCoeff m k μ := by
  unfold meanCoeff absCoeff
  ring

private lemma absCoeff_pos {m k : ℕ} (hm : 0 < m) (hk : 0 < k) (μ : Fin m → ℕ) :
    0 < absCoeff m k μ := by
  unfold absCoeff
  apply mul_pos
  · apply mul_pos
    · exact div_pos (Nat.cast_pos.mpr hk) (Nat.cast_pos.mpr hm)
    · apply div_pos
      · exact Nat.cast_pos.mpr (Nat.factorial_pos _)
      · exact Finset.prod_pos fun i _ => Nat.cast_pos.mpr (Nat.factorial_pos _)
  · exact Finset.prod_pos fun i _ => pow_pos (Nat.cast_pos.mpr (Nat.choose_pos i.isLt)) _

private lemma two_mul_a {m k : ℕ} (hm : 0 < m) (hk : 0 < k) :
    2 * a m k =
      (∑ μ ∈ monomials m k, absCoeff m k μ) +
      (∑ μ ∈ monomials m k, meanCoeff m k μ) := by
  rw [a, Finset.mul_sum, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun μ _ => ?_
  have hpos := absCoeff_pos hm hk μ
  rw [meanCoeff_eq]
  rcases Nat.even_or_odd (k + count μ) with ⟨t, ht⟩ | ⟨t, ht⟩
  · rw [ht, ← two_mul, pow_mul, show (-1 : ℚ) ^ 2 = 1 by norm_num, one_pow, one_mul, if_pos hpos]
    ring
  · rw [ht, pow_succ, pow_mul, show (-1 : ℚ) ^ 2 = 1 by norm_num, one_pow, one_mul,
      show (-1 : ℚ) * absCoeff m k μ = -absCoeff m k μ by ring, if_neg (by linarith)]
    ring

/-- The polynomial `∑ i : Fin m, C (c i) * X ^ (i.val + 1)` in `ℚ⟦X⟧`. -/
private noncomputable def polyP (m : ℕ) (c : Fin m → ℚ) : ℚ⟦X⟧ :=
  ∑ i : Fin m, C (c i) * X ^ (i.val + 1)

/-- Formal series `L = ∑ r ≥ 1, (1 / r) • P ^ r` defined coefficientwise. -/
private noncomputable def logSeries (m : ℕ) (c : Fin m → ℚ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun k =>
    ∑ r ∈ Finset.Icc 1 k, (1 / (r : ℚ)) * coeff k ((polyP m c) ^ r)

private lemma constantCoeff_polyP (m : ℕ) (c : Fin m → ℚ) :
    constantCoeff (polyP m c) = 0 := by
  simp [polyP]

private lemma coeff_pow_eq_zero_of_lt {f : ℚ⟦X⟧} (hf : constantCoeff f = 0) :
    ∀ {r k : ℕ}, k < r → coeff k (f ^ r) = 0
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | r + 1, k, h => by
    rw [pow_succ', coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hsum : p.1 + p.2 = k := by simpa using hp
    by_cases h1 : p.1 = 0
    · rw [h1, coeff_zero_eq_constantCoeff, hf, zero_mul]
    · have h2 : p.2 < r := by omega
      rw [coeff_pow_eq_zero_of_lt hf h2, mul_zero]

private lemma coeff_X_pow_mul (d k : ℕ) (f : ℚ⟦X⟧) :
    coeff k (X ^ d * f) = if d ≤ k then coeff (k - d) f else 0 := by
  rw [coeff_mul]
  by_cases h : d ≤ k
  · rw [if_pos h, Finset.sum_eq_single (d, k - d)]
    · simp
    · intro p hp hne
      have hsum : p.1 + p.2 = k := by simpa using hp
      have h1 : p.1 ≠ d := fun heq => hne (Prod.ext heq (by omega))
      simp [coeff_X_pow, h1]
    · intro hmem
      exfalso
      apply hmem
      simp
      omega
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hsum : p.1 + p.2 = k := by simpa using hp
    have h1 : p.1 ≠ d := by omega
    simp [coeff_X_pow, h1]

private lemma mem_monomials_iff {m k : ℕ} {μ : Fin m → ℕ} :
    μ ∈ monomials m k ↔ weight μ = k := by
  simp only [monomials, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro hw i
  have hi : μ i ≤ (i.val + 1) * μ i := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hle : (i.val + 1) * μ i ≤ weight μ :=
    Finset.single_le_sum (f := fun j : Fin m => (j.val + 1) * μ j)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

private lemma count_le_weight {m : ℕ} (μ : Fin m → ℕ) : count μ ≤ weight μ :=
  Finset.sum_le_sum fun _ _ => Nat.le_mul_of_pos_left _ (Nat.succ_pos _)

private lemma count_eq_zero_iff {m : ℕ} {μ : Fin m → ℕ} :
    count μ = 0 ↔ μ = 0 := by
  simp only [count, Finset.sum_eq_zero_iff, Finset.mem_univ, forall_true_left, funext_iff,
    Pi.zero_apply]

private lemma count_pos_of_mem_monomials {m k : ℕ} (hk : 0 < k) {μ : Fin m → ℕ}
    (hμ : μ ∈ monomials m k) : 0 < count μ := by
  by_contra h
  have h0 : count μ = 0 := by omega
  rw [count_eq_zero_iff] at h0
  have hw := mem_monomials_iff.mp hμ
  rw [h0] at hw
  simp [weight] at hw
  omega

private lemma mul_le_weight {m : ℕ} (μ : Fin m → ℕ) (i : Fin m) :
    (i.val + 1) * μ i ≤ weight μ :=
  Finset.single_le_sum (f := fun j : Fin m => (j.val + 1) * μ j)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

/-- Multinomial expansion of `coeff k ((polyP m c) ^ r)`. -/
private lemma coeff_polyP_pow (m : ℕ) (c : Fin m → ℚ) :
    ∀ r k : ℕ,
      coeff k ((polyP m c) ^ r) =
        ∑ μ ∈ (monomials m k).filter (fun μ => count μ = r),
          ((r.factorial : ℚ) / ∏ i, ((μ i).factorial : ℚ)) * ∏ i, (c i) ^ (μ i)
  | 0, k => by
    simp only [pow_zero, coeff_one]
    by_cases hk : k = 0
    · subst hk
      rw [if_pos rfl, Finset.sum_eq_single (0 : Fin m → ℕ)]
      · simp
      · intro μ hμ hne
        simp only [Finset.mem_filter, count_eq_zero_iff] at hμ
        exact absurd hμ.2 hne
      · intro h0
        exfalso; apply h0
        simp [mem_monomials_iff, weight, count]
    · rw [if_neg hk]
      symm
      refine Finset.sum_eq_zero fun μ hμ => ?_
      simp only [Finset.mem_filter, mem_monomials_iff, count_eq_zero_iff] at hμ
      rw [hμ.2] at hμ
      simp [weight] at hμ
      exact absurd hμ.symm hk
  | r + 1, k => by
    rw [pow_succ', show polyP m c * polyP m c ^ r =
      (∑ i : Fin m, C (c i) * X ^ (i.val + 1)) * polyP m c ^ r from rfl, Finset.sum_mul, map_sum]
    have hstep : ∀ i : Fin m,
        coeff k (C (c i) * X ^ (i.val + 1) * (polyP m c) ^ r) =
          ∑ μ ∈ (monomials m k).filter (fun μ => count μ = r + 1),
            (μ i : ℚ) * ((r.factorial : ℚ) / ∏ j, ((μ j).factorial : ℚ)) *
              ∏ j, (c j) ^ (μ j) := by
      intro i
      rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul]
      by_cases hi : i.val + 1 ≤ k
      · rw [if_pos hi, coeff_polyP_pow m c r (k - (i.val + 1)), Finset.mul_sum]
        symm
        rw [← Finset.sum_filter_of_ne (p := fun μ => 0 < μ i)]
        · refine Finset.sum_bij (fun μ _ => Function.update μ i (μ i - 1)) ?_ ?_ ?_ ?_
          · intro μ hμ
            simp only [Finset.mem_filter, mem_monomials_iff] at hμ ⊢
            rcases hμ with ⟨⟨hw, hc⟩, hpos⟩
            refine ⟨?_, ?_⟩
            · have hupd : weight (Function.update μ i (μ i - 1)) + (i.val + 1) = weight μ := by
                unfold weight
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
                  ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
                have hrest :
                    ∑ j ∈ Finset.univ.erase i, (j.val + 1) * Function.update μ i (μ i - 1) j =
                    ∑ j ∈ Finset.univ.erase i, (j.val + 1) * μ j :=
                  Finset.sum_congr rfl fun j hj => by
                    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
                rw [hrest, Function.update_self]
                have : (i.val + 1) * (μ i - 1) + (i.val + 1) = (i.val + 1) * μ i := by
                  cases hμi : μ i with
                  | zero => omega
                  | succ n => simp only [Nat.add_sub_cancel]; ring
                omega
              omega
            · have hupd : count (Function.update μ i (μ i - 1)) + 1 = count μ := by
                unfold count
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
                  ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
                have hrest :
                    ∑ j ∈ Finset.univ.erase i, Function.update μ i (μ i - 1) j =
                    ∑ j ∈ Finset.univ.erase i, μ j :=
                  Finset.sum_congr rfl fun j hj => by
                    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
                rw [hrest, Function.update_self]
                omega
              omega
          · intro μ₁ h₁ μ₂ h₂ heq
            simp only [Finset.mem_filter] at h₁ h₂
            ext j
            by_cases hj : j = i
            · subst hj
              have := congr_fun heq j
              simp only [Function.update_self] at this
              omega
            · have := congr_fun heq j
              simpa [Function.update_of_ne hj] using this
          · intro ν hν
            simp only [Finset.mem_filter, mem_monomials_iff] at hν
            refine ⟨Function.update ν i (ν i + 1), ?_, ?_⟩
            · simp only [Finset.mem_filter, mem_monomials_iff]
              refine ⟨⟨?_, ?_⟩, by simp⟩
              · unfold weight
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
                have hrest :
                    ∑ j ∈ Finset.univ.erase i, (j.val + 1) * Function.update ν i (ν i + 1) j =
                    ∑ j ∈ Finset.univ.erase i, (j.val + 1) * ν j :=
                  Finset.sum_congr rfl fun j hj => by
                    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
                rw [hrest, Function.update_self]
                have hw := hν.1
                unfold weight at hw
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hw
                have : (i.val + 1) * (ν i + 1) = (i.val + 1) * ν i + (i.val + 1) := by ring
                omega
              · unfold count
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
                have hrest :
                    ∑ j ∈ Finset.univ.erase i, Function.update ν i (ν i + 1) j =
                    ∑ j ∈ Finset.univ.erase i, ν j :=
                  Finset.sum_congr rfl fun j hj => by
                    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
                rw [hrest, Function.update_self]
                have hc := hν.2
                unfold count at hc
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hc
                omega
            · ext j
              by_cases hj : j = i
              · subst hj; simp
              · simp [Function.update_of_ne hj]
          · intro μ hμ
            simp only [Finset.mem_filter] at hμ
            have hpos : 0 < μ i := hμ.2
            have hfac :
                (∏ j, ((μ j).factorial : ℚ)) =
                  (μ i : ℚ) * ∏ j, (((Function.update μ i (μ i - 1) j).factorial : ℚ)) := by
              rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
                ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
              have hrest :
                  ∏ j ∈ Finset.univ.erase i, (((Function.update μ i (μ i - 1) j).factorial : ℚ)) =
                  ∏ j ∈ Finset.univ.erase i, ((μ j).factorial : ℚ) :=
                Finset.prod_congr rfl fun j hj => by
                  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
              rw [hrest, Function.update_self]
              have hfi : ((μ i).factorial : ℚ) = (μ i : ℚ) * ((μ i - 1).factorial : ℚ) := by
                cases hμi : μ i with
                | zero => omega
                | succ n =>
                  simp only [Nat.factorial_succ, Nat.add_sub_cancel, Nat.cast_mul]
              rw [hfi, mul_assoc]
            have hpow :
                (∏ j, (c j) ^ (μ j)) =
                  c i * ∏ j, (c j) ^ (Function.update μ i (μ i - 1) j) := by
              rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
                ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
              have hrest :
                  ∏ j ∈ Finset.univ.erase i, (c j) ^ (Function.update μ i (μ i - 1) j) =
                  ∏ j ∈ Finset.univ.erase i, (c j) ^ (μ j) :=
                Finset.prod_congr rfl fun j hj => by
                  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
              rw [hrest, Function.update_self]
              have hpi : (c i) ^ (μ i) = c i * (c i) ^ (μ i - 1) := by
                cases hμi : μ i with
                | zero => omega
                | succ n => simp [pow_succ']
              rw [hpi, mul_assoc]
            have hμne : (μ i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            rw [hfac, hpow]
            field_simp
        · intro μ _ hne
          by_contra hnot
          have h0 : μ i = 0 := by omega
          exact hne (by rw [h0]; norm_num)
      · rw [if_neg hi, mul_zero]
        symm
        refine Finset.sum_eq_zero fun μ hμ => ?_
        simp only [Finset.mem_filter, mem_monomials_iff] at hμ
        have hle := mul_le_weight μ i
        have h0 : μ i = 0 := by
          by_contra hne
          have : 1 ≤ μ i := Nat.pos_of_ne_zero hne
          have : i.val + 1 ≤ (i.val + 1) * μ i := Nat.le_mul_of_pos_right _ this
          omega
        rw [h0]
        norm_num
    simp_rw [hstep]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ hμ => ?_
    simp only [Finset.mem_filter] at hμ
    rw [← Finset.sum_mul, ← Finset.sum_mul]
    have hsum : (∑ i : Fin m, (μ i : ℚ)) = ((r + 1 : ℕ) : ℚ) := by
      rw [← Nat.cast_sum]
      exact congrArg Nat.cast hμ.2
    rw [hsum]
    have hfac : ((r + 1).factorial : ℚ) = ((r + 1 : ℕ) : ℚ) * (r.factorial : ℚ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    rw [hfac]
    ring

/-- The derivative of `logSeries m c` has coefficients given by the multinomial sum over all
`μ ∈ monomials m (n + 1)`. -/
private lemma coeff_derivative_logSeries (m : ℕ) (c : Fin m → ℚ) (n : ℕ) :
    coeff n (derivative ℚ (logSeries m c)) =
      ∑ μ ∈ monomials m (n + 1),
        ((n + 1 : ℕ) : ℚ) *
          (((count μ - 1).factorial : ℚ) / ∏ i, ((μ i).factorial : ℚ)) *
            ∏ i, (c i) ^ (μ i) := by
  rw [coeff_derivative, logSeries, coeff_mk, mul_comm, ← Nat.cast_add_one, Finset.mul_sum]
  have hterm : ∀ r ∈ Finset.Icc 1 (n + 1),
      ((n + 1 : ℕ) : ℚ) * ((1 / (r : ℚ)) * coeff (n + 1) ((polyP m c) ^ r)) =
        ∑ μ ∈ (monomials m (n + 1)).filter (fun μ => count μ = r),
          ((n + 1 : ℕ) : ℚ) *
            (((count μ - 1).factorial : ℚ) / ∏ i, ((μ i).factorial : ℚ)) *
              ∏ i, (c i) ^ (μ i) := by
    intro r hr
    rw [Finset.mem_Icc] at hr
    rw [coeff_polyP_pow, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ hμ => ?_
    rw [Finset.mem_filter] at hμ
    rw [hμ.2]
    have hrne : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hfac : (r.factorial : ℚ) = (r : ℚ) * ((r - 1).factorial : ℚ) := by
      cases r with
      | zero => omega
      | succ t => simp [Nat.factorial_succ]
    rw [hfac]
    field_simp
  rw [Finset.sum_congr rfl hterm]
  exact Finset.sum_fiberwise_of_maps_to (fun μ hμ => by
    rw [Finset.mem_Icc]
    exact ⟨count_pos_of_mem_monomials (Nat.succ_pos n) hμ,
      (count_le_weight μ).trans (mem_monomials_iff.mp hμ).le⟩) _

/-- Logarithmic-derivative identity: `(1 - P) * derivative ℚ L = derivative ℚ P`. -/
private lemma one_sub_polyP_mul_derivative_logSeries (m : ℕ) (c : Fin m → ℚ) :
    (1 - polyP m c) * derivative ℚ (logSeries m c) = derivative ℚ (polyP m c) := by
  ext n
  set P := polyP m c
  set LN : ℚ⟦X⟧ := ∑ r ∈ Finset.Icc 1 (n + 1), C (1 / (r : ℚ)) * P ^ r
  have hP0 : constantCoeff P = 0 := constantCoeff_polyP m c
  have hcoeff_eq : ∀ j ≤ n, coeff j (derivative ℚ (logSeries m c)) = coeff j (derivative ℚ LN) := by
    intro j hj
    rw [coeff_derivative, coeff_derivative, logSeries, coeff_mk]
    congr 1
    simp only [LN, map_sum, coeff_C_mul]
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega)) ?_
    intro r hr hnot
    rw [Finset.mem_Icc] at hr hnot
    have hlt : j + 1 < r := by omega
    rw [coeff_pow_eq_zero_of_lt hP0 hlt, mul_zero]
  have hmul_eq :
      coeff n ((1 - P) * derivative ℚ (logSeries m c)) = coeff n ((1 - P) * derivative ℚ LN) := by
    rw [coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hsum : p.1 + p.2 = n := by simpa using hp
    rw [hcoeff_eq p.2 (by omega)]
  rw [hmul_eq]
  have hdLN : derivative ℚ LN = (∑ j ∈ Finset.range (n + 1), P ^ j) * derivative ℚ P := by
    simp only [LN, map_sum]
    have hterm : ∀ r ∈ Finset.Icc 1 (n + 1),
        derivative ℚ (C (1 / (r : ℚ)) * P ^ r) = P ^ (r - 1) * derivative ℚ P := by
      intro r hr
      rw [Finset.mem_Icc] at hr
      rw [Derivation.leibniz, derivative_C, smul_zero, add_zero, smul_eq_mul, derivative_pow,
        ← map_natCast C]
      have h1 : C (1 / (r : ℚ)) * C (r : ℚ) = 1 := by
        rw [← map_mul, one_div_mul_cancel (Nat.cast_ne_zero.mpr (by omega)), map_one]
      calc C (1 / (r : ℚ)) * (C (r : ℚ) * P ^ (r - 1) * derivative ℚ P)
          = (C (1 / (r : ℚ)) * C (r : ℚ)) * (P ^ (r - 1) * derivative ℚ P) := by ring
        _ = P ^ (r - 1) * derivative ℚ P := by rw [h1, one_mul]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
    congr 1
    refine Finset.sum_bij (fun r _ => r - 1) ?_ ?_ ?_ ?_
    · intro r hr; rw [Finset.mem_Icc] at hr; rw [Finset.mem_range]; omega
    · intro r₁ h₁ r₂ h₂ heq; rw [Finset.mem_Icc] at h₁ h₂; omega
    · intro j hj; rw [Finset.mem_range] at hj
      exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro r _; rfl
  rw [hdLN, ← mul_assoc, mul_comm (1 - P), geom_sum_mul_neg, sub_mul, one_mul, map_sub]
  have hzero : coeff n (P ^ (n + 1) * derivative ℚ P) = 0 := by
    rw [coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hsum : p.1 + p.2 = n := by simpa using hp
    rw [coeff_pow_eq_zero_of_lt hP0 (by omega), zero_mul]
  rw [hzero, sub_zero]

private lemma polyP_choice1 (m : ℕ) :
    polyP m (fun i => ((m.choose (i.val + 1) : ℕ) : ℚ)) = (1 + X) ^ m - 1 := by
  have h := add_pow (X : ℚ⟦X⟧) 1 m
  rw [add_comm] at h
  rw [h, Finset.sum_range_succ']
  simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one, add_sub_cancel_right]
  unfold polyP
  rw [← Fin.sum_univ_eq_sum_range (fun j => X ^ (j + 1) * (m.choose (j + 1) : ℚ⟦X⟧))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm, ← map_natCast C]

private lemma polyP_choice2 (m : ℕ) :
    polyP m (fun i => (-1 : ℚ) ^ i.val * ((m.choose (i.val + 1) : ℕ) : ℚ)) = 1 - (1 - X) ^ m := by
  have h := add_pow (-X : ℚ⟦X⟧) 1 m
  rw [show (-X : ℚ⟦X⟧) + 1 = 1 - X by ring] at h
  rw [h, Finset.sum_range_succ']
  simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one]
  rw [show (1 : ℚ⟦X⟧) - ((∑ k ∈ Finset.range m, (-X) ^ (k + 1) * (m.choose (k + 1) : ℚ⟦X⟧)) + 1) =
    -∑ k ∈ Finset.range m, (-X) ^ (k + 1) * (m.choose (k + 1) : ℚ⟦X⟧) by ring]
  rw [← Finset.sum_neg_distrib,
    ← Fin.sum_univ_eq_sum_range (fun j => -((-X : ℚ⟦X⟧) ^ (j + 1) * (m.choose (j + 1) : ℚ⟦X⟧)))]
  unfold polyP
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_pow, map_neg, map_one, map_natCast, neg_pow, pow_succ]
  ring

private lemma generating_function_general {m : ℕ} (hm : 0 < m) :
    (PowerSeries.mk (fun n => a m (n + 1)) : ℚ⟦X⟧) * ((1 - X) * (2 - (1 + X) ^ m)) =
      -X * (1 + X) ^ (m - 1) + 1 := by
  set S_abs : ℚ⟦X⟧ := PowerSeries.mk fun n => ∑ μ ∈ monomials m (n + 1), absCoeff m (n + 1) μ
  set S_sig : ℚ⟦X⟧ := PowerSeries.mk fun n => ∑ μ ∈ monomials m (n + 1), meanCoeff m (n + 1) μ
  have hmne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hCcancel : ∀ {f g : ℚ⟦X⟧}, C (m : ℚ) * f = C (m : ℚ) * g → f = g := by
    intro f g hfg
    have := congrArg (C ((m : ℚ)⁻¹) * ·) hfg
    rw [← mul_assoc, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hmne, map_one, one_mul, one_mul] at this
    exact this
  -- Choice 1: (2 - (1 + X) ^ m) * S_abs = (1 + X) ^ (m - 1)
  have hS_abs : (2 - (1 + X) ^ m) * S_abs = (1 + X) ^ (m - 1) := by
    set c1 : Fin m → ℚ := fun i => ((m.choose (i.val + 1) : ℕ) : ℚ)
    have hid := one_sub_polyP_mul_derivative_logSeries m c1
    have hP : polyP m c1 = (1 + X) ^ m - 1 := polyP_choice1 m
    have hdL : derivative ℚ (logSeries m c1) = C (m : ℚ) * S_abs := by
      ext n
      rw [coeff_derivative_logSeries, coeff_C_mul, coeff_mk, Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      dsimp only [c1]
      unfold absCoeff
      field_simp
    have hdP : derivative ℚ (polyP m c1) = C (m : ℚ) * (1 + X) ^ (m - 1) := by
      rw [hP, map_sub, derivative_one, sub_zero, derivative_pow, map_add, derivative_one,
        derivative_X, zero_add, mul_one, ← map_natCast C]
    rw [hdL, hdP, hP, show (1 : ℚ⟦X⟧) - ((1 + X) ^ m - 1) = 2 - (1 + X) ^ m by ring] at hid
    exact hCcancel (by linear_combination hid)
  -- Choice 2: (1 - X) * S_sig = 1
  have hS_sig : (1 - X) * S_sig = 1 := by
    set c2 : Fin m → ℚ := fun i => (-1 : ℚ) ^ i.val * ((m.choose (i.val + 1) : ℕ) : ℚ)
    have hid := one_sub_polyP_mul_derivative_logSeries m c2
    have hP : polyP m c2 = 1 - (1 - X) ^ m := polyP_choice2 m
    have hdL : derivative ℚ (logSeries m c2) = C (m : ℚ) * S_sig := by
      ext n
      rw [coeff_derivative_logSeries, coeff_C_mul, coeff_mk, Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ hμ => ?_
      have hprod :
          (∏ i : Fin m, (c2 i) ^ (μ i)) =
            (-1 : ℚ) ^ ((n + 1) + count μ) *
              ∏ i : Fin m, ((m.choose (i.val + 1) : ℕ) : ℚ) ^ (μ i) := by
        simp only [c2, mul_pow, Finset.prod_mul_distrib]
        congr 1
        simp_rw [← pow_mul]
        rw [Finset.prod_pow_eq_pow_sum]
        have hw : (∑ i : Fin m, i.val * μ i) + count μ = n + 1 := by
          have := mem_monomials_iff.mp hμ
          unfold weight at this
          unfold count at ⊢
          rw [← Finset.sum_add_distrib]
          convert this using 2 with i
          ring
        have heq : (n + 1) + count μ = (∑ i : Fin m, i.val * μ i) + 2 * count μ := by omega
        rw [heq, pow_add, pow_mul, show (-1 : ℚ) ^ 2 = 1 by norm_num, one_pow, mul_one]
      rw [hprod]
      unfold meanCoeff
      field_simp
    have hdP : derivative ℚ (polyP m c2) = C (m : ℚ) * (1 - X) ^ (m - 1) := by
      rw [hP, map_sub, derivative_one, zero_sub, derivative_pow, map_sub, derivative_one,
        derivative_X, zero_sub, mul_neg_one, neg_neg, ← map_natCast C]
    rw [hdL, hdP, hP, show (1 : ℚ⟦X⟧) - (1 - (1 - X) ^ m) = (1 - X) ^ m by ring] at hid
    have h1 : (1 - X) ^ m * S_sig = (1 - X) ^ (m - 1) := hCcancel (by linear_combination hid)
    have hpow : (1 - X : ℚ⟦X⟧) ^ m = (1 - X) ^ (m - 1) * (1 - X) := by
      cases m with
      | zero => omega
      | succ t => simp [pow_succ]
    rw [hpow, mul_assoc] at h1
    have hunit : IsUnit ((1 - X : ℚ⟦X⟧) ^ (m - 1)) := by
      apply IsUnit.pow
      rw [PowerSeries.isUnit_iff_constantCoeff]
      simp
    exact hunit.mul_left_cancel (by simpa using h1)
  -- Combine Choice 1 and Choice 2
  have hC2 : C (2 : ℚ) = (2 : ℚ⟦X⟧) := by rw [map_ofNat]
  have h2a : (2 : ℚ⟦X⟧) * PowerSeries.mk (fun n => a m (n + 1)) = S_abs + S_sig := by
    ext n
    rw [← hC2, coeff_C_mul, map_add, coeff_mk, coeff_mk, coeff_mk]
    exact two_mul_a hm (Nat.succ_pos n)
  have h2eq :
      C (2 : ℚ) * (PowerSeries.mk (fun n => a m (n + 1)) * ((1 - X) * (2 - (1 + X) ^ m))) =
        C (2 : ℚ) * (-X * (1 + X) ^ (m - 1) + 1) := by
    rw [hC2]
    have hpow : (1 + X : ℚ⟦X⟧) ^ m = (1 + X) ^ (m - 1) * (1 + X) := by
      cases m with
      | zero => omega
      | succ t => simp [pow_succ]
    linear_combination
      ((1 - X) * (2 - (1 + X) ^ m)) * h2a + (1 - X) * hS_abs + (2 - (1 + X) ^ m) * hS_sig - hpow
  have hres := congrArg (C ((2 : ℚ)⁻¹) * ·) h2eq
  simp only [← mul_assoc, ← map_mul, inv_mul_cancel₀ (by norm_num : (2 : ℚ) ≠ 0), map_one,
    one_mul] at hres
  simpa [mul_assoc] using hres

theorem main_proof : type_of% @OMA.S_oeis_a301421.main := by
  have hden :
      (X ^ 7 + 5 * X ^ 6 + 9 * X ^ 5 + 5 * X ^ 4 - 5 * X ^ 3 - 9 * X ^ 2 - 7 * X + 1 : ℚ⟦X⟧) =
        (1 - X) * (2 - (1 + X) ^ 6) := by
    ring
  refine ⟨?_, hden⟩
  rw [hden]
  have h6 := generating_function_general (m := 6) (by decide)
  simpa [add_comm] using h6

end OMA.A301421Proof

open OMA.A301421Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a301421.main :=
  main_proof
