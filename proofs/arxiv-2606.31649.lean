import OMAStatements.S_arxiv_2606_31649
import Mathlib

open Finset
open scoped BigOperators

namespace OMA.X_arxiv_2606_31649
open OMA.S_arxiv_2606_31649

theorem sum_inv_sqrt (N : ℕ) : ∑ n ∈ Icc 1 N, 1 / Real.sqrt n ≤ 2 * Real.sqrt N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    set a := Real.sqrt N
    set b := Real.sqrt ((N+1 : ℕ) : ℝ)
    have ha : 0 ≤ a := Real.sqrt_nonneg _
    have hb : 0 < b := Real.sqrt_pos.mpr (by positivity)
    have ha2 : a^2 = N := Real.sq_sqrt (by positivity)
    have hb2 : b^2 = N + 1 := by rw [Real.sq_sqrt (by positivity)]; push_cast; ring
    have hab : a ≤ b := Real.sqrt_le_sqrt (by push_cast; linarith)
    have key : 1 / b ≤ 2 * b - 2 * a := by
      rw [div_le_iff₀ hb]
      nlinarith
    linarith

theorem main' : ∀ F : ArithmeticFunction ℝ, F.IsMultiplicative →
    (∀ n, 0 ≤ F n) → (∀ n, ¬ Squarefree n → F n = 0) →
    ∀ c₀ : ℝ, 0 < c₀ → (∀ p, Nat.Prime p → F p ≤ c₀ / p) →
    ∀ x z : ℝ, 2 ≤ x → 2 ≤ z →
    ∑ n ∈ smoothRange x z, F n ≤
      Real.exp (2 * c₀ * Real.sqrt (Real.log x)) / Real.sqrt z := by
  intro F hF hF0 hsq c₀ hc₀ hFp x z hx hz
  classical
  set y := Real.log x with hy
  have hy0 : 0 ≤ y := Real.log_nonneg (by linarith)
  set N := ⌊y⌋₊ with hN
  set P := (Icc 1 N).filter Nat.Prime with hP
  set Rg := smoothRange x z with hRg
  have hz0 : 0 < Real.sqrt z := Real.sqrt_pos.mpr (by linarith)
  have hmem : ∀ n ∈ Rg, z ≤ (n:ℝ) ∧ ∀ p, Nat.Prime p → p ∣ n → (p : ℝ) ≤ y := by
    intro n hn
    simp only [hRg, smoothRange, mem_filter] at hn
    exact ⟨hn.2.1, hn.2.2.2⟩
  have hpf : ∀ n ∈ Rg, n.primeFactors ⊆ P := by
    intro n hn p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have := (hmem n hn).2 p hpp hpd
    simp only [hP, mem_filter, mem_Icc]
    exact ⟨⟨hpp.one_lt.le, Nat.le_floor this⟩, hpp⟩
  -- the multiplicative form
  set g : Finset ℕ → ℝ := fun S => ∏ p ∈ S, (F p * Real.sqrt p) with hg
  have hgnn : ∀ S, 0 ≤ g S := fun S => prod_nonneg (fun p _ => mul_nonneg (hF0 p) (Real.sqrt_nonneg _))
  have hform : ∀ n, Squarefree n → F n * Real.sqrt n = g n.primeFactors := by
    intro n hn
    have hprod := Nat.prod_primeFactors_of_squarefree hn
    have h1 : F n = ∏ p ∈ n.primeFactors, F p := by
      conv_lhs => rw [← hprod]
      exact ArithmeticFunction.IsMultiplicative.map_prod_of_prime hF _ (fun p hp => Nat.prime_of_mem_primeFactors hp)
    have h2 : Real.sqrt n = ∏ p ∈ n.primeFactors, Real.sqrt p := by
      conv_lhs => rw [← hprod]
      rw [Nat.cast_prod, Real.sqrt_prod _ (fun p _ => Nat.cast_nonneg p)]
    rw [h1, h2, ← prod_mul_distrib]
  -- step 1
  have step1 : ∑ n ∈ Rg, F n ≤ (∑ n ∈ Rg, F n * Real.sqrt n) / Real.sqrt z := by
    rw [sum_div]
    apply sum_le_sum
    intro n hn
    rw [mul_div_assoc]
    have : 1 ≤ Real.sqrt n / Real.sqrt z := by
      rw [le_div_iff₀ hz0, one_mul]
      exact Real.sqrt_le_sqrt (hmem n hn).1
    nlinarith [hF0 n]
  -- step 2
  have step2 : ∑ n ∈ Rg, F n * Real.sqrt n ≤ ∑ S ∈ P.powerset, g S := by
    rw [← sum_filter_of_ne (p := fun n => F n ≠ 0) (fun n _ h => by
      intro h0; apply h; rw [h0, zero_mul])]
    have hsqf : ∀ n ∈ Rg.filter (fun n => F n ≠ 0), Squarefree n := by
      intro n hn
      by_contra h
      exact (mem_filter.mp hn).2 (hsq n h)
    rw [sum_congr rfl (fun n hn => hform n (hsqf n hn))]
    rw [← sum_image (g := Nat.primeFactors) (f := g)]
    · apply sum_le_sum_of_subset_of_nonneg
      · intro S hS
        obtain ⟨n, hn, rfl⟩ := mem_image.mp hS
        exact mem_powerset.mpr (hpf n (mem_filter.mp hn).1)
      · intro S _ _; exact hgnn S
    · intro n hn m hm hnm
      have := Nat.prod_primeFactors_of_squarefree (hsqf n hn)
      have := Nat.prod_primeFactors_of_squarefree (hsqf m hm)
      rw [← Nat.prod_primeFactors_of_squarefree (hsqf n hn),
        ← Nat.prod_primeFactors_of_squarefree (hsqf m hm), hnm]
  -- step 3,4
  have step3 : ∑ S ∈ P.powerset, g S ≤ Real.exp (∑ p ∈ P, F p * Real.sqrt p) := by
    show ∑ S ∈ P.powerset, ∏ p ∈ S, (F p * Real.sqrt p) ≤ _
    rw [← prod_one_add, Real.exp_sum]
    apply prod_le_prod
    · intro p _; have := mul_nonneg (hF0 p) (Real.sqrt_nonneg (p:ℝ)); linarith
    · intro p _; have := Real.add_one_le_exp (F p * Real.sqrt p); linarith
  -- step 5
  have step5 : ∑ p ∈ P, F p * Real.sqrt p ≤ 2 * c₀ * Real.sqrt y := by
    have h1 : ∑ p ∈ P, F p * Real.sqrt p ≤ ∑ p ∈ P, c₀ * (1 / Real.sqrt p) := by
      apply sum_le_sum
      intro p hp
      have hpp : Nat.Prime p := (mem_filter.mp hp).2
      have hp0 : (0:ℝ) < p := by exact_mod_cast hpp.pos
      have hs : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp0
      have hsq2 : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp0.le
      have := mul_le_mul_of_nonneg_right (hFp p hpp) hs.le
      calc F p * Real.sqrt p ≤ c₀ / p * Real.sqrt p := this
        _ = c₀ * (1 / Real.sqrt p) := by
          field_simp
          linear_combination hsq2
    have h2 : ∑ p ∈ P, 1 / Real.sqrt p ≤ ∑ n ∈ Icc 1 N, 1 / Real.sqrt n :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    have h3 := sum_inv_sqrt N
    have h4 : Real.sqrt N ≤ Real.sqrt y := Real.sqrt_le_sqrt (Nat.floor_le hy0)
    rw [← mul_sum] at h1
    nlinarith
  calc ∑ n ∈ Rg, F n ≤ (∑ n ∈ Rg, F n * Real.sqrt n) / Real.sqrt z := step1
    _ ≤ Real.exp (2 * c₀ * Real.sqrt y) / Real.sqrt z := by
      apply div_le_div_of_nonneg_right _ hz0.le
      calc ∑ n ∈ Rg, F n * Real.sqrt n ≤ ∑ S ∈ P.powerset, g S := step2
        _ ≤ Real.exp (∑ p ∈ P, F p * Real.sqrt p) := step3
        _ ≤ Real.exp (2 * c₀ * Real.sqrt y) := Real.exp_le_exp.mpr step5

end OMA.X_arxiv_2606_31649

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_31649.main := OMA.X_arxiv_2606_31649.main'
