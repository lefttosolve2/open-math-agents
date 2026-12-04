import OMAStatements.S_arxiv_2312_08842
import Mathlib

/-! Multiply each Bethe equation by its root and sum; the pair sums telescope. -/

namespace OMA.W2312

open Finset

theorem pair_sum {d : ℕ} (x : Fin d → ℂ) (hx : Function.Injective x) :
    2 * (∑ i, ∑ i' ∈ univ.erase i, x i / (x i - x i')) = (d : ℂ) * ((d : ℂ) - 1) := by
  have h1 : ∀ i, ∑ i' ∈ univ.erase i, x i / (x i - x i') = ∑ i', x i / (x i - x i') := by
    intro i
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ i), sub_self, div_zero, sub_zero]
  simp only [h1]
  have h2 : ∀ i i', x i / (x i - x i') + x i' / (x i' - x i) = 1 - if i = i' then 1 else 0 := by
    intro i i'
    by_cases h : i = i'
    · subst h; simp
    · have hne : x i - x i' ≠ 0 := sub_ne_zero.2 (fun e => h (hx e))
      have hne' : x i' - x i ≠ 0 := sub_ne_zero.2 (fun e => h (hx e).symm)
      rw [if_neg h, sub_zero, div_add_div _ _ hne hne', div_eq_one_iff_eq (mul_ne_zero hne hne')]
      ring
  calc 2 * (∑ i, ∑ i', x i / (x i - x i'))
      = (∑ i, ∑ i', x i / (x i - x i')) + ∑ i, ∑ i', x i' / (x i' - x i) := by
        rw [Finset.sum_comm (f := fun i i' => x i' / (x i' - x i))]
        ring
    _ = ∑ i, ∑ i', (1 - if i = i' then (1 : ℂ) else 0) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun i' _ => h2 i i')
    _ = (d : ℂ) * ((d : ℂ) - 1) := by
        simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        ring

end OMA.W2312

open Finset in
theorem OMA.solution : type_of% @OMA.S_arxiv_2312_08842.main := by
  intro d₀ d₁ m l s t hs ht hst hs0 hs1 ht0 heqs heqt
  dsimp only
  have hi : ∀ i, (1 / 2) * (s i / (s i - 1)) + m + (∑ j, s i / (s i - t j)) -
      (∑ i' ∈ univ.erase i, s i / (s i - s i')) = 0 := by
    intro i
    have h := congrArg (fun x => s i * x) (heqs i)
    simp only [mul_zero] at h
    rw [← h, mul_sub, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
    simp only [mul_one_div]
    have h2 : s i * (m / s i) = m := by field_simp [hs0 i]
    rw [h2]
    ring
  have hj : ∀ j, l + (∑ i, t j / (t j - s i)) - (∑ j' ∈ univ.erase j, t j / (t j - t j')) = 0 := by
    intro j
    have h := congrArg (fun x => t j * x) (heqt j)
    simp only [mul_zero] at h
    rw [← h, mul_sub, mul_add, Finset.mul_sum, Finset.mul_sum]
    simp only [mul_one_div]
    have h2 : t j * (l / t j) = l := by field_simp [ht0 j]
    rw [h2]
  have F1 : (1 / 2) * (∑ i, s i / (s i - 1)) + (d₀ : ℂ) * m + (∑ i, ∑ j, s i / (s i - t j)) -
      (∑ i, ∑ i' ∈ univ.erase i, s i / (s i - s i')) = 0 := by
    have := Finset.sum_congr (s₁ := (univ : Finset (Fin d₀))) rfl (fun i _ => hi i)
    rw [Finset.sum_const_zero] at this
    rw [← this, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have F2 : (d₁ : ℂ) * l + (∑ j, ∑ i, t j / (t j - s i)) -
      (∑ j, ∑ j' ∈ univ.erase j, t j / (t j - t j')) = 0 := by
    have := Finset.sum_congr (s₁ := (univ : Finset (Fin d₁))) rfl (fun j _ => hj j)
    rw [Finset.sum_const_zero] at this
    rw [← this, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have E3 := OMA.W2312.pair_sum s hs
  have E4 := OMA.W2312.pair_sum t ht
  have E5 : (∑ i, ∑ j, s i / (s i - t j)) + (∑ j, ∑ i, t j / (t j - s i)) =
      (d₀ : ℂ) * d₁ := by
    rw [Finset.sum_comm (f := fun j i => t j / (t j - s i)), ← Finset.sum_add_distrib]
    have : ∀ i j, s i / (s i - t j) + t j / (t j - s i) = 1 := by
      intro i j
      have hne : s i - t j ≠ 0 := sub_ne_zero.2 (hst i j)
      have hne' : t j - s i ≠ 0 := sub_ne_zero.2 (hst i j).symm
      rw [div_add_div _ _ hne hne', div_eq_one_iff_eq (mul_ne_zero hne hne')]
      ring
    simp only [← Finset.sum_add_distrib, this, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
  linear_combination 2 * F1 + 2 * F2 - 2 * E5 + E3 + E4
