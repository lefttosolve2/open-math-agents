import OMAReductions.R_mo_193713_R1
import Mathlib

/-! For rows `S` and `T` of equal size, `S \ T` and `T \ S` have the same size `m`. The double sum in
`switchObs` with the indicator of `j` equals `m * ([j ∈ S \ T] - [j ∈ T \ S])`, so the observable is
`[j ∈ S] - [j ∈ T]` (both sides vanish when `m = 0`, since then `S = T`). Summing over the switch
partners of row `x` gives `2 * n * [j ∈ A x] - 2 * (column count of j)`, and the column count is `d`. -/

namespace MO193713

open OMA.S_mo_193713

theorem obs {n : ℕ} (j : Fin n) (S T : Finset (Fin n)) (h : S.card = T.card) :
    switchObs S T (fun a => if a = j then (1 : ℝ) else 0) =
      (if j ∈ S then (1 : ℝ) else 0) - (if j ∈ T then (1 : ℝ) else 0) := by
  have hc : (S \ T).card = (T \ S).card := by
    have h1 := Finset.card_sdiff_add_card_inter S T
    have h2 := Finset.card_sdiff_add_card_inter T S
    rw [Finset.inter_comm] at h2
    omega
  unfold switchObs
  have hsum : (∑ a ∈ S \ T, ∑ b ∈ T \ S,
      ((if a = j then (1 : ℝ) else 0) - (if b = j then (1 : ℝ) else 0))) =
      ((S \ T).card : ℝ) * ((if j ∈ S \ T then (1 : ℝ) else 0) -
        (if j ∈ T \ S then (1 : ℝ) else 0)) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
      Finset.sum_ite_eq', Finset.sum_ite_eq]
    rw [hc]
    ring
  rw [hsum]
  by_cases hm : (S \ T).card = 0
  · have hST : S \ T = ∅ := Finset.card_eq_zero.mp hm
    have hTS : T \ S = ∅ := Finset.card_eq_zero.mp (hc ▸ hm)
    have hsub1 : S ⊆ T := Finset.sdiff_eq_empty_iff_subset.mp hST
    have hsub2 : T ⊆ S := Finset.sdiff_eq_empty_iff_subset.mp hTS
    have hEq : S = T := Finset.Subset.antisymm hsub1 hsub2
    subst hEq
    simp
  · have hm' : ((S \ T).card : ℝ) ≠ 0 := by exact_mod_cast hm
    rw [mul_div_cancel_left₀ _ hm']
    by_cases h1 : j ∈ S <;> by_cases h2 : j ∈ T <;> simp [Finset.mem_sdiff, h1, h2]

end MO193713

open OMA.S_mo_193713 in
theorem OMA.solution : OMA.R_mo_193713_R1.H1 := by
  intro n d hn A hA x j
  simp only [tables, Finset.mem_filter, Finset.mem_univ, true_and] at hA
  obtain ⟨hrow, hcol⟩ := hA
  have ho : ∀ i k, switchObs (A i) (A k) (fun a => if a = j then (1 : ℝ) else 0) =
      (if j ∈ A i then (1 : ℝ) else 0) - (if j ∈ A k then (1 : ℝ) else 0) :=
    fun i k => MO193713.obs j _ _ ((hrow i).trans (hrow k).symm)
  have hD : scaledDrift A x j =
      ∑ k, ((if j ∈ A x then (1 : ℝ) else 0) - (if j ∈ A k then (1 : ℝ) else 0)) -
        ∑ i, ((if j ∈ A i then (1 : ℝ) else 0) - (if j ∈ A x then (1 : ℝ) else 0)) := by
    unfold scaledDrift
    simp only [ho]
    simp only [Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_comm]
      simp
    · simp
  have hcolsum : ∑ i, (if j ∈ A i then (1 : ℝ) else 0) = d := by
    rw [Finset.sum_boole]
    exact_mod_cast hcol j
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [hD]
  unfold centered
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, hcolsum]
  field_simp
  ring
