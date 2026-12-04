import OMAStatements.S_arxiv_2312_08842
import Mathlib

namespace OMA.D231208

open Finset

lemma erase_full {n : ℕ} (s : Fin n → ℂ) (i : Fin n) (c : ℂ) :
    ∑ j ∈ univ.erase i, c / (s i - s j) = ∑ j, c / (s i - s j) := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  simp

lemma pairSym {n : ℕ} (s : Fin n → ℂ) (hs : Function.Injective s) :
    ∑ i, ∑ j ∈ univ.erase i, s i / (s i - s j) = (n : ℂ) * ((n : ℂ) - 1) / 2 := by
  simp only [erase_full]
  have hswap : ∑ i, ∑ j, s i / (s i - s j) = ∑ i, ∑ j, s j / (s j - s i) := Finset.sum_comm
  have hpair : ∀ i j, s i / (s i - s j) + s j / (s j - s i) = if i = j then 0 else 1 := by
    intro i j
    by_cases h : i = j
    · subst h; simp
    · rw [if_neg h]
      have hne : s i - s j ≠ 0 := sub_ne_zero.mpr (fun e => h (hs e))
      have hne' : s j - s i ≠ 0 := sub_ne_zero.mpr (fun e => h (hs e.symm))
      field_simp
      ring
  have htot : ∑ i, ∑ j, (s i / (s i - s j) + s j / (s j - s i)) = (n : ℂ) * ((n : ℂ) - 1) := by
    simp only [hpair]
    have hrow : ∀ i : Fin n, (∑ j : Fin n, if i = j then (0:ℂ) else 1) = (n : ℂ) - 1 := by
      intro i
      have : (∑ j : Fin n, if i = j then (0:ℂ) else 1) = ∑ j : Fin n, (1 - if i = j then 1 else 0) := by
        apply Finset.sum_congr rfl; intro j _; split_ifs <;> ring
      rw [this, Finset.sum_sub_distrib, Finset.sum_ite_eq]
      simp
    simp only [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h2 : 2 * ∑ i, ∑ j, s i / (s i - s j) = (n : ℂ) * ((n : ℂ) - 1) := by
    rw [← htot, two_mul]
    conv_lhs => arg 2; rw [hswap]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _
    rw [← Finset.sum_add_distrib]
  linear_combination h2 / 2

lemma mixed {d₀ d₁ : ℕ} (s : Fin d₀ → ℂ) (t : Fin d₁ → ℂ) (h : ∀ i j, s i ≠ t j) :
    (∑ i, ∑ j, s i / (s i - t j)) + (∑ j, ∑ i, t j / (t j - s i)) = (d₀ : ℂ) * d₁ := by
  rw [Finset.sum_comm (f := fun j i => t j / (t j - s i)), ← Finset.sum_add_distrib]
  have : ∀ i j, s i / (s i - t j) + t j / (t j - s i) = 1 := by
    intro i j
    have hne : s i - t j ≠ 0 := sub_ne_zero.mpr (h i j)
    have hne' : t j - s i ≠ 0 := sub_ne_zero.mpr (fun e => h i j e.symm)
    field_simp
    ring
  simp only [← Finset.sum_add_distrib, this, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]

theorem key_main : type_of% @OMA.S_arxiv_2312_08842.main := by
  intro d₀ d₁ m l s t hs ht hst hs0 hs1 ht0 hS hT k r
  have E1 : ∑ i, s i * ((1 / 2) / (s i - 1) + m / s i +
      (∑ j, 1 / (s i - t j)) - (∑ j ∈ univ.erase i, 1 / (s i - s j))) = 0 :=
    Finset.sum_eq_zero (fun i _ => by rw [hS i, mul_zero])
  have E2 : ∑ j, t j * (l / t j +
      (∑ i, 1 / (t j - s i)) - (∑ i ∈ univ.erase j, 1 / (t j - t i))) = 0 :=
    Finset.sum_eq_zero (fun j _ => by rw [hT j, mul_zero])
  have r1 : ∀ i, s i * ((1 / 2) / (s i - 1) + m / s i +
      (∑ j, 1 / (s i - t j)) - (∑ j ∈ univ.erase i, 1 / (s i - s j))) =
      (1 / 2) * (s i / (s i - 1)) + m + (∑ j, s i / (s i - t j)) -
        ∑ j ∈ univ.erase i, s i / (s i - s j) := by
    intro i
    have hm : s i * (m / s i) = m := by field_simp [hs0 i]
    rw [mul_sub, mul_add, mul_add, hm, Finset.mul_sum, Finset.mul_sum]
    simp only [mul_one_div]
    ring
  have r2 : ∀ j, t j * (l / t j +
      (∑ i, 1 / (t j - s i)) - (∑ i ∈ univ.erase j, 1 / (t j - t i))) =
      l + (∑ i, t j / (t j - s i)) - ∑ i ∈ univ.erase j, t j / (t j - t i) := by
    intro j
    have hl : t j * (l / t j) = l := by field_simp [ht0 j]
    rw [mul_sub, mul_add, hl, Finset.mul_sum, Finset.mul_sum]
    simp only [mul_one_div]
  simp only [r1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at E1
  simp only [r2, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at E2
  rw [pairSym s hs] at E1
  rw [pairSym t ht] at E2
  have hM := mixed s t hst
  simp only [k, r]
  linear_combination 2 * E1 + 2 * E2 - 2 * hM

end OMA.D231208

theorem OMA.solution : type_of% @OMA.S_arxiv_2312_08842.main := OMA.D231208.key_main
