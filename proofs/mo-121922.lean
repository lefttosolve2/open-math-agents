import OMAStatements.S_mo_121922
import Mathlib

private lemma mixtures_sub_121922 {n : ℕ} (L : OMA.S_mo_121922.Joint n → ℝ) (hc : Continuous L)
    (hlin : ∀ (x y : OMA.S_mo_121922.Joint n) (a b : ℝ), L (a • x + b • y) = a * L x + b * L y)
    (hprod : ∀ p ∈ stdSimplex ℝ (Fin n), 0 ≤ L (OMA.S_mo_121922.productLaw p)) :
    ∀ P ∈ OMA.S_mo_121922.mixtures n, 0 ≤ L P := by
  intro P hP
  have hsub : closure (convexHull ℝ (OMA.S_mo_121922.productLaw '' stdSimplex ℝ (Fin n))) ⊆
      {P | 0 ≤ L P} := by
    apply closure_minimal
    · apply convexHull_min
      · rintro _ ⟨p, hp, rfl⟩
        exact hprod p hp
      · intro x hx y hy a b ha hb _
        show 0 ≤ L (a • x + b • y)
        rw [hlin]
        exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
    · exact isClosed_le continuous_const hc
  exact hsub hP

private lemma part1_121922 (n : ℕ) (h : Fin n → ℝ) :
    ∀ P ∈ OMA.S_mo_121922.mixtures n, 0 ≤ OMA.S_mo_121922.expectation P h := by
  refine mixtures_sub_121922 (fun P => OMA.S_mo_121922.expectation P h) ?_ ?_ ?_
  · unfold OMA.S_mo_121922.expectation
    exact continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
      continuous_const.mul (continuous_apply (i, j))
  · intro x y a b
    simp only [OMA.S_mo_121922.expectation, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  · intro p _
    have e : OMA.S_mo_121922.expectation (OMA.S_mo_121922.productLaw p) h =
        (∑ i, h i * p i) * (∑ j, h j * p j) := by
      rw [Finset.sum_mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      show (h i * h j) * (p i * p j) = h i * p i * (h j * p j)
      ring
    show 0 ≤ OMA.S_mo_121922.expectation (OMA.S_mo_121922.productLaw p) h
    rw [e]
    exact mul_self_nonneg _

private lemma part2_121922 :
    ∀ P ∈ OMA.S_mo_121922.mixtures 5, 0 ≤ OMA.S_mo_121922.cycleGap P := by
  refine mixtures_sub_121922 (fun P => OMA.S_mo_121922.cycleGap P) ?_ ?_ ?_
  · unfold OMA.S_mo_121922.cycleGap
    fun_prop
  · intro x y a b
    simp only [OMA.S_mo_121922.cycleGap, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Fin.sum_univ_five]
    ring
  · intro p hp
    have h0 := hp.1 0
    have h1 := hp.1 1
    have h2 := hp.1 2
    have h3 := hp.1 3
    have h4 := hp.1 4
    simp only [OMA.S_mo_121922.cycleGap, OMA.S_mo_121922.productLaw, Fin.sum_univ_five]
    rcases le_total (p 3) (p 4) with hle | hle
    · nlinarith [sq_nonneg (p 0 - p 1 + p 2 + p 3 - p 4), mul_nonneg h1 h3,
        mul_nonneg h2 (sub_nonneg.mpr hle)]
    · nlinarith [sq_nonneg (p 0 - p 1 + p 2 - p 3 + p 4), mul_nonneg h1 h4,
        mul_nonneg h0 (sub_nonneg.mpr hle)]

private noncomputable def P121922 : OMA.S_mo_121922.Joint 5 :=
  fun ij => if ij.1 = ij.2 then 9 / 95 else
    if ij.2 = ij.1 + 1 ∨ ij.1 = ij.2 + 1 then 5 / 95 else 0

private lemma sym_121922 : OMA.S_mo_121922.symmetricProbability P121922 := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    unfold P121922
    split_ifs <;> norm_num
  · intro i j
    show (if i = j then (9 / 95 : ℝ) else if j = i + 1 ∨ i = j + 1 then 5 / 95 else 0) =
      (if j = i then (9 / 95 : ℝ) else if i = j + 1 ∨ j = i + 1 then 5 / 95 else 0)
    by_cases hij : i = j
    · subst hij
      rfl
    · have hji : ¬ j = i := fun h => hij h.symm
      rw [if_neg hij, if_neg hji]
      by_cases h2 : j = i + 1 ∨ i = j + 1
      · rw [if_pos h2, if_pos (Or.symm h2)]
      · rw [if_neg h2, if_neg (fun h => h2 (Or.symm h))]
  · simp [P121922, Fin.sum_univ_five]
    norm_num

private lemma psd_121922 (h : Fin 5 → ℝ) : 0 ≤ OMA.S_mo_121922.expectation P121922 h := by
  have e : OMA.S_mo_121922.expectation P121922 h =
      (9 * (h 0 + 5 / 9 * h 1 + 5 / 9 * h 4) ^ 2 +
        56 / 9 * (h 1 + 45 / 56 * h 2 - 25 / 56 * h 4) ^ 2 +
        279 / 56 * (h 2 + 280 / 279 * h 3 + 125 / 279 * h 4) ^ 2 +
        1111 / 279 * (h 3 + 70 / 101 * h 4) ^ 2 + 209 / 101 * (h 4) ^ 2) / 95 := by
    simp [OMA.S_mo_121922.expectation, P121922, Fin.sum_univ_five]
    ring
  rw [e]
  positivity

private lemma gap_121922 : OMA.S_mo_121922.cycleGap P121922 < 0 := by
  simp [OMA.S_mo_121922.cycleGap, P121922, Fin.sum_univ_five]
  norm_num

theorem OMA.solution : type_of% @OMA.S_mo_121922.main :=
  ⟨fun n P hP h => part1_121922 n h P hP, part2_121922,
    ⟨P121922, sym_121922, psd_121922, gap_121922,
      fun hP => absurd (part2_121922 P121922 hP) (not_le.mpr gap_121922)⟩⟩
