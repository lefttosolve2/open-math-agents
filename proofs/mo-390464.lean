import OMAStatements.S_mo_390464

open OMA.S_mo_390464 ArithmeticFunction Filter
open scoped BigOperators

namespace OMA.X_mo_390464

def weight (n : ℕ) : ℤ := (n : ℤ) * (sigma 0 n : ℤ) - (sigma 1 n : ℤ)

def slopeSum (ε : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ j ∈ Finset.range n, ε (j + 1) * (sigma 0 (j + 1) : ℤ)

lemma delta (ε : ℕ → ℤ) (n : ℕ) :
    signedSum ε (n + 1) - signedSum ε n = slopeSum ε n + ε (n + 1) * weight (n + 1) := by
  unfold signedSum
  rw [Finset.sum_range_succ]
  unfold slopeSum weight
  rw [add_sub_right_comm, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  push_cast
  ring

lemma weight_bound (n : ℕ) (h : n ≠ 0) (he : 2 ∣ n) :
    2 * (n : ℤ) - 3 ≤ weight n := by
  classical
  have hW : weight n = ∑ d ∈ n.divisors, ((n : ℤ) - d) := by
    rw [weight, sigma_zero_apply, sigma_one_apply, Nat.cast_sum, Finset.sum_sub_distrib]
    simp [mul_comm]
  rw [hW]
  have hSub : ({1, 2} : Finset ℕ) ⊆ n.divisors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl
    · exact Nat.mem_divisors.mpr ⟨one_dvd n, h⟩
    · exact Nat.mem_divisors.mpr ⟨he, h⟩
  calc
    _ = ∑ d ∈ ({1, 2} : Finset ℕ), ((n : ℤ) - d) := by norm_num
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hSub (by
      intro d hd _
      exact sub_nonneg.mpr (by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero h) (Nat.mem_divisors.mp hd).1))

end OMA.X_mo_390464

open OMA.X_mo_390464

theorem OMA.solution : type_of% @OMA.S_mo_390464.main := by
  refine ⟨fun n => (n : ℝ) / 16, ?_, ?_, 10, ?_⟩
  · intro a b hab
    exact div_lt_div_of_pos_right (by exact_mod_cast hab) (by norm_num)
  · simpa only [div_eq_mul_inv] using
      (Filter.tendsto_mul_const_atTop_of_pos (show 0 < (16 : ℝ)⁻¹ by positivity)).mpr
        (tendsto_natCast_atTop_atTop (R := ℝ))
  intro N hN ε hε
  obtain ⟨p, hp, hp₁, hp₂⟩ := Nat.bertrand ((N - 1) / 2) (by omega)
  have h_p : 4 < p := by omega
  have hpN : p + 1 ≤ N := by omega
  have hp_eq : p - 1 + 1 = p := by omega
  have hs0 : sigma 0 p = 2 := by
    simp [sigma_zero_apply, hp.divisors, Ne.symm hp.ne_one]
  have hs1 : sigma 1 p = 1 + p := by
    simp [sigma_one_apply, hp.divisors, Ne.symm hp.ne_one]
  have hw1 : weight p = (p : ℤ) - 1 := by rw [weight, hs0, hs1]; push_cast; ring
  have heven : 2 ∣ p + 1 := by
    obtain ⟨k, hk⟩ := hp.odd_of_ne_two (by omega)
    exact ⟨k + 1, by omega⟩
  have hw2 : 2 * (p : ℤ) - 1 ≤ weight (p + 1) := by
    have h := weight_bound (p + 1) (by omega) heven
    push_cast at h
    linarith
  have hS : slopeSum ε p = slopeSum ε (p - 1) + ε p * 2 := by
    conv_lhs => rw [← hp_eq, slopeSum, Finset.sum_range_succ, hp_eq, hs0]
    rfl
  have h₁ := delta ε (p - 1)
  rw [hp_eq, hw1] at h₁
  have h₂ := delta ε p
  rw [hS] at h₂
  have hd : signedSum ε (p + 1) - 2 * signedSum ε p + signedSum ε (p - 1) =
      ε (p + 1) * weight (p + 1) + ε p * (3 - (p : ℤ)) := by
    linear_combination h₂ - h₁
  by_contra! hn
  have hlt (i : ℕ) (hi : i ∈ Finset.Icc 1 N) : |(signedSum ε i : ℝ)| < (N : ℝ) / 16 := by
    have h := hn i hi
    exact_mod_cast h
  have m₁ : p - 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have m₂ : p ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have m₃ : p + 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, hpN⟩
  have l₁ := abs_lt.mp (hlt _ m₁)
  have l₂ := abs_lt.mp (hlt _ m₂)
  have l₃ := abs_lt.mp (hlt _ m₃)
  have hpReal : (N : ℝ) ≤ 2 * (p : ℝ) := by
    exact_mod_cast (show N ≤ 2 * p by omega)
  have hpMin : (4 : ℝ) < p := by exact_mod_cast h_p
  have hwReal : 2 * (p : ℝ) - 1 ≤ (weight (p + 1) : ℝ) := by exact_mod_cast hw2
  have hdReal := congrArg (fun z : ℤ => (z : ℝ)) hd
  rcases hε _ m₂ with hp_sign | hp_sign <;> rcases hε _ m₃ with hsucc_sign | hsucc_sign <;>
    rw [hp_sign, hsucc_sign] at hdReal <;> push_cast at hdReal <;> linarith
