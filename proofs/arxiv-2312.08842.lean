import OMAStatements.S_arxiv_2312_08842

open Finset

namespace OMA.GaudinSums

lemma pair_fraction (a b : ℂ) (h : a ≠ b) : a / (a - b) + b / (b - a) = 1 := by
  rw [show b - a = -(a - b) by ring, div_neg, ← sub_eq_add_neg, ← sub_div]
  exact div_self (sub_ne_zero.mpr h)

lemma pair_sum {n p : ℕ} (f : Fin n → Fin p → ℂ) (g : Fin p → Fin n → ℂ) :
    (∑ i, ∑ j, f i j) + (∑ j, ∑ i, g j i) =
      ∑ i, ∑ j, (f i j + g j i) := by
  simp only [sum_add_distrib]
  rw [sum_comm (f := g)]

lemma mixed_sum {n p : ℕ} (s : Fin n → ℂ) (t : Fin p → ℂ)
    (hst : ∀ i j, s i ≠ t j) :
    (∑ i, ∑ j, s i / (s i - t j)) + (∑ j, ∑ i, t j / (t j - s i)) =
      (n : ℂ) * (p : ℂ) := by
  rw [pair_sum (fun i j => s i / (s i - t j)) (fun j i => t j / (t j - s i))]
  simp [pair_fraction, hst, nsmul_eq_mul]

lemma self_sum {n : ℕ} (s : Fin n → ℂ) (hs : Function.Injective s) :
    2 * (∑ i, ∑ j ∈ univ.erase i, s i / (s i - s j)) =
      (n : ℂ) * ((n : ℂ) - 1) := by
  have hrow (i : Fin n) :
      (∑ j ∈ univ.erase i, s i / (s i - s j)) =
        ∑ j, s i / (s i - s j) := by
    rw [← sum_erase_add univ (fun j => s i / (s i - s j)) (mem_univ i),
      sub_self, div_zero, add_zero]
  simp only [hrow, two_mul]
  rw [pair_sum (fun i j => s i / (s i - s j)) (fun j i => s j / (s j - s i))]
  calc
    _ = ∑ i : Fin n, ∑ j : Fin n, (1 - if i = j then 1 else 0 : ℂ) := by
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      by_cases hij : i = j
      · subst j
        simp
      · rw [pair_fraction _ _ (fun h => hij (hs h)), if_neg hij, sub_zero]
    _ = _ := by
      simp [sum_sub_distrib, nsmul_eq_mul, mul_sub]

end OMA.GaudinSums

open OMA.GaudinSums

theorem OMA.solution : type_of% @OMA.S_arxiv_2312_08842.main := by
  intro d₀ d₁ m l s t hs ht hst hs0 _ ht0 hseq hteq
  dsimp only
  have hs' (i : Fin d₀) :
      (1 / 2 : ℂ) * (s i / (s i - 1)) + m +
        (∑ j, s i / (s i - t j)) -
        (∑ j ∈ univ.erase i, s i / (s i - s j)) = 0 := by
    simpa only [mul_zero, mul_add, mul_sub, mul_sum, ← mul_div_assoc, mul_one,
      mul_comm (s i) (1 / 2), mul_comm (s i) m, mul_div_cancel_right₀ _ (hs0 i)] using
      congrArg (fun z : ℂ => s i * z) (hseq i)
  have ht' (j : Fin d₁) :
      l + (∑ i, t j / (t j - s i)) -
        (∑ i ∈ univ.erase j, t j / (t j - t i)) = 0 := by
    simpa only [mul_zero, mul_add, mul_sub, mul_sum, ← mul_div_assoc, mul_one,
      mul_comm (t j) l, mul_div_cancel_right₀ _ (ht0 j)] using
      congrArg (fun z : ℂ => t j * z) (hteq j)
  have hs_sum : (1 / 2 : ℂ) * (∑ i, s i / (s i - 1)) + (d₀ : ℂ) * m +
      (∑ i, ∑ j, s i / (s i - t j)) -
      (∑ i, ∑ j ∈ univ.erase i, s i / (s i - s j)) = 0 := by
    simpa [sum_add_distrib, sum_sub_distrib, ← mul_sum, nsmul_eq_mul] using
      (sum_congr (rfl : (univ : Finset (Fin d₀)) = univ) fun i _ => hs' i)
  have ht_sum : (d₁ : ℂ) * l + (∑ j, ∑ i, t j / (t j - s i)) -
      (∑ j, ∑ i ∈ univ.erase j, t j / (t j - t i)) = 0 := by
    simpa [sum_add_distrib, sum_sub_distrib, nsmul_eq_mul] using
      (sum_congr (rfl : (univ : Finset (Fin d₁)) = univ) fun j _ => ht' j)
  linear_combination 2 * hs_sum + 2 * ht_sum - 2 * mixed_sum s t hst +
    self_sum s hs + self_sum t ht
