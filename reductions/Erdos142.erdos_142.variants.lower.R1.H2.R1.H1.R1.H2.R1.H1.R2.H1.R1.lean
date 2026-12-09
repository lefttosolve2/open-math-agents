import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R1_H1_R2

-- Reduction Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R1.H2.R1.H1.R2.H1.R1 of step Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R1.H2.R1.H1.R2.H1

/-!
# `L^∞` extraction, small-prime and linear-Fourier closure, and `k = 5` vs `k ≥ 6` split for the `U^{k-1}` inverse theorem

The target step `OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R1_H1_R2.H1` asks for
the Gowers `U^{k-1}` local polynomial-phase inverse theorem on `ZMod P` for all `k ≥ 5`.

Inside this reduction we prove unconditionally:
1. **`L^∞` extraction from large Gowers `U^{k-1}` cube sum** (`exists_large_point_of_gowers`):
   any function `f : ZMod P → ℝ` with `P ^ k * δ ^ (2 ^ (k - 1)) ≤ ∑_x ∑_h ∏_ω f(x + ∑ h_j)`
   attains `∃ a : ZMod P, δ ≤ |f a|`.
2. **Unconditional closure of the small-prime regime `P ^ (δ ^ C₁) ≤ 2`** (`small_prime_closure`):
   for every `C₁ > 0` and `C₂ ≥ 1`, taking `M = 1`, `a` from `exists_large_point_of_gowers`,
   `q = 1`, and `φ = 0` satisfies all conclusions unconditionally.
3. **Unconditional closure of large linear Fourier bias** (`large_linear_fourier_closure`):
   whenever `∃ ξ : ZMod P` with `δ ^ C₂ * P ≤ ‖∑_{n < P} f(n) e(n ξ / P)‖`, taking
   `M = P`, `a = 0`, `q = 1`, and the linear phase `φ(X) = (ξ.val / P) * X` (`natDegree ≤ 1 ≤ k - 2`)
   satisfies all conclusions unconditionally (using `P ^ (δ ^ C₁) / 2 ≤ P`).

This reduces the target cleanly to the genuinely higher-order large-prime regime
(`2 < P ^ (δ ^ C₁)` and small linear Fourier bias `∀ ξ, ‖f̂(ξ)‖ < δ ^ C₂ * P`), split into:
- `H1`: The `k = 5` (`U^4` inverse theorem, degree `≤ 3` local polynomial phases).
- `H2`: The `k ≥ 6` (`U^{k-1}` inverse theorem, degree `≤ k - 2` local polynomial phases).
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R1_H1_R2_H1_R1

open Finset BigOperators Real

/-- `U^4` local cubic-phase inverse theorem (`k = 5`) in the large-prime, small-linear-bias regime. -/
def H1 : Prop :=
  ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 1 ≤ C₂ ∧
    ∀ (P : ℕ) [Fact P.Prime], 5 ≤ P → ∀ (δ : ℝ), 0 < δ → δ ≤ 1 / 2 →
      2 < (P : ℝ) ^ (δ ^ C₁) →
      ∀ f : ZMod P → ℝ, (∀ x, |f x| ≤ 1) →
        (∀ ξ : ZMod P,
          ‖∑ n ∈ Finset.range P, ((f (n : ZMod P) : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) * ((ξ.val : ℝ) / (P : ℝ))) : ℂ))‖ <
            δ ^ C₂ * (P : ℝ)) →
        (P : ℝ) ^ 5 * δ ^ (2 ^ 4) ≤
          ∑ x : ZMod P, ∑ h : Fin 4 → ZMod P,
            ∏ ω : Finset (Fin 4), f (x + ∑ j ∈ ω, h j) →
        ∃ (M : ℕ) (a q : ZMod P) (φ : Polynomial ℝ),
          1 ≤ M ∧ M ≤ P ∧ q ≠ 0 ∧ φ.natDegree ≤ 3 ∧
          (P : ℝ) ^ (δ ^ C₁) / 2 ≤ (M : ℝ) ∧
          δ ^ C₂ * (M : ℝ) ≤
            ‖∑ n ∈ Finset.range M, ((f (a + (n : ZMod P) * q) : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * ((φ.eval (n : ℝ) : ℝ) : ℂ))‖

/-- `U^{k-1}` local polynomial-phase inverse theorem (`k ≥ 6`) in the large-prime, small-linear-bias
regime. -/
def H2 : Prop :=
  ∀ k : ℕ, 6 ≤ k → ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 1 ≤ C₂ ∧
    ∀ (P : ℕ) [Fact P.Prime], k ≤ P → ∀ (δ : ℝ), 0 < δ → δ ≤ 1 / 2 →
      2 < (P : ℝ) ^ (δ ^ C₁) →
      ∀ f : ZMod P → ℝ, (∀ x, |f x| ≤ 1) →
        (∀ ξ : ZMod P,
          ‖∑ n ∈ Finset.range P, ((f (n : ZMod P) : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) * ((ξ.val : ℝ) / (P : ℝ))) : ℂ))‖ <
            δ ^ C₂ * (P : ℝ)) →
        (P : ℝ) ^ k * δ ^ (2 ^ (k - 1)) ≤
          ∑ x : ZMod P, ∑ h : Fin (k - 1) → ZMod P,
            ∏ ω : Finset (Fin (k - 1)), f (x + ∑ j ∈ ω, h j) →
        ∃ (M : ℕ) (a q : ZMod P) (φ : Polynomial ℝ),
          1 ≤ M ∧ M ≤ P ∧ q ≠ 0 ∧ φ.natDegree ≤ k - 2 ∧
          (P : ℝ) ^ (δ ^ C₁) / 2 ≤ (M : ℝ) ∧
          δ ^ C₂ * (M : ℝ) ≤
            ‖∑ n ∈ Finset.range M, ((f (a + (n : ZMod P) * q) : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * ((φ.eval (n : ℝ) : ℝ) : ℂ))‖

section Proof

private lemma exists_large_point_of_gowers {k P : ℕ} [Fact P.Prime] (hk : 5 ≤ k) (hkP : k ≤ P)
    {δ : ℝ} (hδ : 0 < δ) {f : ZMod P → ℝ}
    (hgow : (P : ℝ) ^ k * δ ^ (2 ^ (k - 1)) ≤
      ∑ x : ZMod P, ∑ h : Fin (k - 1) → ZMod P,
        ∏ ω : Finset (Fin (k - 1)), f (x + ∑ j ∈ ω, h j)) :
    ∃ a : ZMod P, δ ≤ |f a| := by
  by_contra hno
  push Not at hno
  have hne : (Finset.univ : Finset (ZMod P)).Nonempty := ⟨0, Finset.mem_univ 0⟩
  let M : ℝ := (Finset.univ : Finset (ZMod P)).sup' hne (fun a => |f a|)
  have hM_nn : 0 ≤ M := le_trans (abs_nonneg (f 0)) (Finset.le_sup' (fun a => |f a|) (Finset.mem_univ 0))
  have hM_lt : M < δ := (Finset.sup'_lt_iff hne).mpr fun a _ => hno a
  have hprod_le : ∀ (x : ZMod P) (h : Fin (k - 1) → ZMod P),
      ∏ ω : Finset (Fin (k - 1)), f (x + ∑ j ∈ ω, h j) ≤ M ^ (2 ^ (k - 1)) := by
    intro x h
    calc (∏ ω : Finset (Fin (k - 1)), f (x + ∑ j ∈ ω, h j))
        ≤ |∏ ω : Finset (Fin (k - 1)), f (x + ∑ j ∈ ω, h j)| := le_abs_self _
      _ = ∏ ω : Finset (Fin (k - 1)), |f (x + ∑ j ∈ ω, h j)| := Finset.abs_prod _ _
      _ ≤ ∏ _ω : Finset (Fin (k - 1)), M :=
          Finset.prod_le_prod (fun _ _ => abs_nonneg _)
            (fun ω _ => Finset.le_sup' (fun a => |f a|) (Finset.mem_univ _))
      _ = M ^ (Finset.univ : Finset (Finset (Fin (k - 1)))).card := by
          rw [Finset.prod_const]
      _ = M ^ (2 ^ (k - 1)) := by
          simp
  have hsum_le :
      (∑ x : ZMod P, ∑ h : Fin (k - 1) → ZMod P,
        ∏ ω : Finset (Fin (k - 1)), f (x + ∑ j ∈ ω, h j)) ≤
      (P : ℝ) ^ k * M ^ (2 ^ (k - 1)) := by
    calc (∑ x : ZMod P, ∑ h : Fin (k - 1) → ZMod P,
            ∏ ω : Finset (Fin (k - 1)), f (x + ∑ j ∈ ω, h j))
        ≤ ∑ _x : ZMod P, ∑ _h : Fin (k - 1) → ZMod P, M ^ (2 ^ (k - 1)) :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun h _ => hprod_le x h
      _ = (P : ℝ) ^ k * M ^ (2 ^ (k - 1)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
          rw [← mul_assoc]
          congr 1
          have hk1 : 1 + (k - 1) = k := by omega
          calc (P : ℝ) * (P : ℝ) ^ (k - 1) = (P : ℝ) ^ 1 * (P : ℝ) ^ (k - 1) := by rw [pow_one]
            _ = (P : ℝ) ^ (1 + (k - 1)) := (pow_add _ _ _).symm
            _ = (P : ℝ) ^ k := by rw [hk1]
  have hP_pos : (0 : ℝ) < (P : ℝ) ^ k := by
    have : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (show 0 < P by omega)
    positivity
  have hpow_lt : M ^ (2 ^ (k - 1)) < δ ^ (2 ^ (k - 1)) :=
    pow_lt_pow_left₀ hM_lt hM_nn (by positivity)
  have hstrict : (P : ℝ) ^ k * M ^ (2 ^ (k - 1)) < (P : ℝ) ^ k * δ ^ (2 ^ (k - 1)) :=
    mul_lt_mul_of_pos_left hpow_lt hP_pos
  linarith

private lemma small_prime_closure {k P : ℕ} [Fact P.Prime] (hk : 5 ≤ k) (hkP : k ≤ P)
    {C₁ C₂ δ : ℝ} (hC₂ : 1 ≤ C₂) (hδ : 0 < δ) (hδ_le : δ ≤ 1 / 2)
    (hsmall : (P : ℝ) ^ (δ ^ C₁) ≤ 2) {f : ZMod P → ℝ}
    (hgow : (P : ℝ) ^ k * δ ^ (2 ^ (k - 1)) ≤
      ∑ x : ZMod P, ∑ h : Fin (k - 1) → ZMod P,
        ∏ ω : Finset (Fin (k - 1)), f (x + ∑ j ∈ ω, h j)) :
    ∃ (M : ℕ) (a q : ZMod P) (φ : Polynomial ℝ),
      1 ≤ M ∧ M ≤ P ∧ q ≠ 0 ∧ φ.natDegree ≤ k - 2 ∧
      (P : ℝ) ^ (δ ^ C₁) / 2 ≤ (M : ℝ) ∧
      δ ^ C₂ * (M : ℝ) ≤
        ‖∑ n ∈ Finset.range M, ((f (a + (n : ZMod P) * q) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * ((φ.eval (n : ℝ) : ℝ) : ℂ))‖ := by
  obtain ⟨a, ha⟩ := exists_large_point_of_gowers hk hkP hδ hgow
  have h1ne0 : (1 : ZMod P) ≠ 0 := by
    have : Nontrivial (ZMod P) := ZMod.nontrivial_iff.mpr (by omega)
    exact one_ne_zero
  refine ⟨1, a, 1, 0, le_rfl, by omega, h1ne0, by simp, ?_, ?_⟩
  · push_cast; linarith
  · simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul, add_zero,
      Polynomial.eval_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
      Complex.norm_real, Real.norm_eq_abs, Nat.cast_one]
    have hδ_pow : δ ^ C₂ ≤ δ := by
      calc δ ^ C₂ ≤ δ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hδ (by linarith) hC₂
        _ = δ := Real.rpow_one δ
    linarith

private lemma large_linear_fourier_closure {k P : ℕ} [Fact P.Prime] (hk : 5 ≤ k) (hkP : k ≤ P)
    {C₁ C₂ δ : ℝ} (hC₁ : 0 < C₁) (hδ : 0 < δ) (hδ_le : δ ≤ 1 / 2)
    {f : ZMod P → ℝ} {ξ : ZMod P}
    (hbias : δ ^ C₂ * (P : ℝ) ≤
      ‖∑ n ∈ Finset.range P, ((f (n : ZMod P) : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) * ((ξ.val : ℝ) / (P : ℝ))) : ℂ))‖) :
    ∃ (M : ℕ) (a q : ZMod P) (φ : Polynomial ℝ),
      1 ≤ M ∧ M ≤ P ∧ q ≠ 0 ∧ φ.natDegree ≤ k - 2 ∧
      (P : ℝ) ^ (δ ^ C₁) / 2 ≤ (M : ℝ) ∧
      δ ^ C₂ * (M : ℝ) ≤
        ‖∑ n ∈ Finset.range M, ((f (a + (n : ZMod P) * q) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * ((φ.eval (n : ℝ) : ℝ) : ℂ))‖ := by
  have h1ne0 : (1 : ZMod P) ≠ 0 := by
    have : Nontrivial (ZMod P) := ZMod.nontrivial_iff.mpr (by omega)
    exact one_ne_zero
  let φ : Polynomial ℝ := Polynomial.C ((ξ.val : ℝ) / (P : ℝ)) * Polynomial.X
  have hdeg : φ.natDegree ≤ k - 2 := by
    have h1 : φ.natDegree ≤ 1 := by
      calc φ.natDegree ≤ (Polynomial.C ((ξ.val : ℝ) / (P : ℝ))).natDegree +
            (Polynomial.X : Polynomial ℝ).natDegree := Polynomial.natDegree_mul_le
        _ ≤ 0 + 1 := by simp
        _ = 1 := by norm_num
    omega
  have hP_ge1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast (show 1 ≤ P by omega)
  have hδC₁_le1 : δ ^ C₁ ≤ 1 := Real.rpow_le_one hδ.le (by linarith) hC₁.le
  have hPpow : (P : ℝ) ^ (δ ^ C₁) / 2 ≤ (P : ℝ) := by
    have h1 : (P : ℝ) ^ (δ ^ C₁) ≤ (P : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hP_ge1 hδC₁_le1
    rw [Real.rpow_one] at h1
    linarith
  refine ⟨P, 0, 1, φ, by omega, le_rfl, h1ne0, hdeg, hPpow, ?_⟩
  refine hbias.trans_eq (congrArg norm (Finset.sum_congr rfl fun n _ => ?_))
  simp only [zero_add, mul_one, φ, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  push_cast
  ring_nf

end Proof

theorem main : H1 → H2 →
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R1_H1_R2.H1 := by
  intro h1 h2 k hk
  by_cases hk5 : k = 5
  · subst hk5
    obtain ⟨C₁, C₂, hC₁, hC₂, h5⟩ := h1
    refine ⟨C₁, C₂, hC₁, by linarith, fun P _ h5P δ hδ hδ_le f hf hgow => ?_⟩
    by_cases hsmall : (P : ℝ) ^ (δ ^ C₁) ≤ 2
    · exact small_prime_closure le_rfl h5P hC₂ hδ hδ_le hsmall hgow
    · by_cases hbias : ∃ ξ : ZMod P, δ ^ C₂ * (P : ℝ) ≤
          ‖∑ n ∈ Finset.range P, ((f (n : ZMod P) : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) * ((ξ.val : ℝ) / (P : ℝ))) : ℂ))‖
      · obtain ⟨ξ, hξ⟩ := hbias
        exact large_linear_fourier_closure le_rfl h5P hC₁ hδ hδ_le hξ
      · push Not at hbias
        exact h5 P h5P δ hδ hδ_le (lt_of_not_ge hsmall) f hf hbias hgow
  · have hk6 : 6 ≤ k := by omega
    obtain ⟨C₁, C₂, hC₁, hC₂, h6⟩ := h2 k hk6
    refine ⟨C₁, C₂, hC₁, by linarith, fun P _ hkP δ hδ hδ_le f hf hgow => ?_⟩
    by_cases hsmall : (P : ℝ) ^ (δ ^ C₁) ≤ 2
    · exact small_prime_closure hk hkP hC₂ hδ hδ_le hsmall hgow
    · by_cases hbias : ∃ ξ : ZMod P, δ ^ C₂ * (P : ℝ) ≤
          ‖∑ n ∈ Finset.range P, ((f (n : ZMod P) : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) * ((ξ.val : ℝ) / (P : ℝ))) : ℂ))‖
      · obtain ⟨ξ, hξ⟩ := hbias
        exact large_linear_fourier_closure hk hkP hC₁ hδ hδ_le hξ
      · push Not at hbias
        exact h6 P hkP δ hδ hδ_le (lt_of_not_ge hsmall) f hf hbias hgow

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R1_H1_R2_H1_R1
