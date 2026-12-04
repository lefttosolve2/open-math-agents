import OMAStatements.S_arxiv_2312_08842

namespace OMA.P_arxiv_2312_08842

open OMA.S_arxiv_2312_08842 Finset
open scoped BigOperators

theorem solution : type_of% @OMA.S_arxiv_2312_08842.main := by
  intro d₀ d₁ m l s t hs ht hst hs0 hs1 ht0 heq1 heq2
  dsimp only
  -- Helper: for any injective u : Fin d → ℂ, 2 * ∑ i, ∑ j ∈ univ.erase i, u i / (u i - u j) = d * (d - 1)
  have hdiag : ∀ (d : ℕ) (u : Fin d → ℂ), Function.Injective u →
      2 * ∑ i : Fin d, ∑ j ∈ univ.erase i, u i / (u i - u j) = (d : ℂ) * ((d : ℂ) - 1) := by
    intro d u hu
    have hswap : (∑ i : Fin d, ∑ j ∈ univ.erase i, u i / (u i - u j)) =
        ∑ i : Fin d, ∑ j ∈ univ.erase i, u j / (u j - u i) := by
      have h1 : ∀ f : Fin d → Fin d → ℂ,
          (∑ i : Fin d, ∑ j ∈ univ.erase i, f i j) =
            ∑ i : Fin d, ∑ j : Fin d, if j = i then 0 else f i j := by
        intro f
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext j
        simp [ne_comm]
      rw [h1, h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : j = i
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    have hadd : (∑ i : Fin d, ∑ j ∈ univ.erase i, u i / (u i - u j)) +
        (∑ i : Fin d, ∑ j ∈ univ.erase i, u j / (u j - u i)) =
        (d : ℂ) * ((d : ℂ) - 1) := by
      rw [← Finset.sum_add_distrib]
      have hinner : ∀ i : Fin d,
          (∑ j ∈ univ.erase i, u i / (u i - u j)) + (∑ j ∈ univ.erase i, u j / (u j - u i)) =
            ((d : ℂ) - 1) := by
        intro i
        rw [← Finset.sum_add_distrib]
        have hterm : ∀ j ∈ univ.erase i, u i / (u i - u j) + u j / (u j - u i) = 1 := by
          intro j hj
          have hji : j ≠ i := (Finset.mem_erase.mp hj).1
          have hne1 : u i - u j ≠ 0 := sub_ne_zero.mpr (fun h => hji (hu h).symm)
          have hne2 : u j - u i ≠ 0 := sub_ne_zero.mpr (fun h => hji (hu h))
          field_simp [hne1, hne2]
          ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        have hd : 1 ≤ d := Fin.pos i
        rw [Nat.cast_sub hd, Nat.cast_one]
      rw [Finset.sum_congr rfl fun i _ => hinner i, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    rw [two_mul]
    conv_lhs => rhs; rw [hswap]
    exact hadd
  -- Multiply heq1 i by 2 * s i and sum over i
  have hS1 : (∑ i : Fin d₀, s i / (s i - 1)) + 2 * m * (d₀ : ℂ) +
      2 * (∑ i : Fin d₀, ∑ j : Fin d₁, s i / (s i - t j)) -
      (d₀ : ℂ) * ((d₀ : ℂ) - 1) = 0 := by
    have hsum : (∑ i : Fin d₀, 2 * s i * ((1 / 2) / (s i - 1) + m / s i +
        (∑ j : Fin d₁, 1 / (s i - t j)) - (∑ j ∈ univ.erase i, 1 / (s i - s j)))) = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [heq1 i, mul_zero]
    have hexp : ∀ i : Fin d₀,
        2 * s i * ((1 / 2) / (s i - 1) + m / s i +
          (∑ j : Fin d₁, 1 / (s i - t j)) - (∑ j ∈ univ.erase i, 1 / (s i - s j))) =
        (s i / (s i - 1) + 2 * m) +
          2 * (∑ j : Fin d₁, s i / (s i - t j)) -
          2 * (∑ j ∈ univ.erase i, s i / (s i - s j)) := by
      intro i
      have h1 : 2 * s i * ((1 / 2) / (s i - 1)) = s i / (s i - 1) := by
        have hne : s i - 1 ≠ 0 := sub_ne_zero.mpr (hs1 i)
        field_simp [hne]
      have h2 : 2 * s i * (m / s i) = 2 * m := by
        have hne : s i ≠ 0 := hs0 i
        field_simp [hne]
      have h3 : 2 * s i * (∑ j : Fin d₁, 1 / (s i - t j)) =
          2 * ∑ j : Fin d₁, s i / (s i - t j) := by
        rw [mul_assoc, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ => by ring
      have h4 : 2 * s i * (∑ j ∈ univ.erase i, 1 / (s i - s j)) =
          2 * ∑ j ∈ univ.erase i, s i / (s i - s j) := by
        rw [mul_assoc, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ => by ring
      linear_combination h1 + h2 + h3 - h4
    rw [Finset.sum_congr rfl fun i _ => hexp i, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib] at hsum
    simp_rw [← Finset.mul_sum] at hsum
    rw [hdiag d₀ s hs] at hsum
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    linear_combination hsum
  -- Multiply heq2 j by 2 * t j and sum over j
  have hS2 : 2 * l * (d₁ : ℂ) +
      2 * (∑ j : Fin d₁, ∑ i : Fin d₀, t j / (t j - s i)) -
      (d₁ : ℂ) * ((d₁ : ℂ) - 1) = 0 := by
    have hsum : (∑ j : Fin d₁, 2 * t j * (l / t j +
        (∑ i : Fin d₀, 1 / (t j - s i)) - (∑ i ∈ univ.erase j, 1 / (t j - t i)))) = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [heq2 j, mul_zero]
    have hexp : ∀ j : Fin d₁,
        2 * t j * (l / t j +
          (∑ i : Fin d₀, 1 / (t j - s i)) - (∑ i ∈ univ.erase j, 1 / (t j - t i))) =
        2 * l + 2 * (∑ i : Fin d₀, t j / (t j - s i)) -
          2 * (∑ i ∈ univ.erase j, t j / (t j - t i)) := by
      intro j
      have h1 : 2 * t j * (l / t j) = 2 * l := by
        have hne : t j ≠ 0 := ht0 j
        field_simp [hne]
      have h2 : 2 * t j * (∑ i : Fin d₀, 1 / (t j - s i)) =
          2 * ∑ i : Fin d₀, t j / (t j - s i) := by
        rw [mul_assoc, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ => by ring
      have h3 : 2 * t j * (∑ i ∈ univ.erase j, 1 / (t j - t i)) =
          2 * ∑ i ∈ univ.erase j, t j / (t j - t i) := by
        rw [mul_assoc, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ => by ring
      linear_combination h1 + h2 - h3
    rw [Finset.sum_congr rfl fun j _ => hexp j, Finset.sum_sub_distrib, Finset.sum_add_distrib] at hsum
    simp_rw [← Finset.mul_sum] at hsum
    rw [hdiag d₁ t ht] at hsum
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    linear_combination hsum
  -- Combine cross sums
  have hcross : (∑ i : Fin d₀, ∑ j : Fin d₁, s i / (s i - t j)) +
      (∑ j : Fin d₁, ∑ i : Fin d₀, t j / (t j - s i)) = (d₀ : ℂ) * (d₁ : ℂ) := by
    rw [Finset.sum_comm (s := (univ : Finset (Fin d₁))), ← Finset.sum_add_distrib]
    have hinner : ∀ i : Fin d₀,
        (∑ j : Fin d₁, s i / (s i - t j)) + (∑ j : Fin d₁, t j / (t j - s i)) = (d₁ : ℂ) := by
      intro i
      rw [← Finset.sum_add_distrib]
      have hterm : ∀ j : Fin d₁, s i / (s i - t j) + t j / (t j - s i) = 1 := by
        intro j
        have hne1 : s i - t j ≠ 0 := sub_ne_zero.mpr (hst i j)
        have hne2 : t j - s i ≠ 0 := sub_ne_zero.mpr (hst i j).symm
        field_simp [hne1, hne2]
        ring
      simp [hterm]
    simp [hinner]
  linear_combination hS1 + hS2 - 2 * hcross

end OMA.P_arxiv_2312_08842

theorem OMA.solution : type_of% @OMA.S_arxiv_2312_08842.main :=
  OMA.P_arxiv_2312_08842.solution
