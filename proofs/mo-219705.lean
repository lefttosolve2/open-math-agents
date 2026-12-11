import OMAStatements.S_mo_219705

open OMA.S_mo_219705
open MeasureTheory
open scoped BigOperators

private lemma integrable_rpow_neg_two {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => t ^ (-2 : ℝ)) (Set.Ici a) := by
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  exact integrableOn_Ioi_rpow_of_lt (by norm_num) ha

private lemma integral_rpow_neg_two {a : ℝ} (ha : 0 < a) :
    (∫ t : ℝ in Set.Ici a, t ^ (-2 : ℝ)) = a⁻¹ := by
  rw [MeasureTheory.integral_Ici_eq_integral_Ioi]
  rw [integral_Ioi_rpow_of_lt (by norm_num) ha]
  norm_num [Real.rpow_neg_one]

private lemma integrable_term (c n : ℝ) :
    IntegrableOn (fun t : ℝ => (if n ≤ t then c else 0) * t ^ (-2 : ℝ))
      (Set.Ici 1) := by
  have hg : IntegrableOn (fun t : ℝ => t ^ (-2 : ℝ)) (Set.Ici 1) :=
    integrable_rpow_neg_two zero_lt_one
  have heq : (fun t : ℝ => (if n ≤ t then c else 0) * t ^ (-2 : ℝ)) =
      Set.indicator (Set.Ici n) (fun t : ℝ => c * t ^ (-2 : ℝ)) := by
    funext t
    by_cases h : n ≤ t <;> simp [Set.indicator, h]
  rw [heq]
  exact (hg.const_mul c).indicator measurableSet_Ici

private lemma integral_term (c n : ℝ) (hn : 1 ≤ n) :
    (∫ t : ℝ in Set.Ici 1, (if n ≤ t then c else 0) * t ^ (-2 : ℝ)) =
      c * n⁻¹ := by
  have hpos : 0 < n := lt_of_lt_of_le zero_lt_one hn
  have heq : (fun t : ℝ => (if n ≤ t then c else 0) * t ^ (-2 : ℝ)) =
      Set.indicator (Set.Ici n) (fun t : ℝ => c * t ^ (-2 : ℝ)) := by
    funext t
    by_cases h : n ≤ t <;> simp [Set.indicator, h]
  rw [heq, MeasureTheory.integral_indicator measurableSet_Ici]
  have hres :
      (MeasureTheory.volume.restrict (Set.Ici (1 : ℝ))).restrict (Set.Ici n) =
        MeasureTheory.volume.restrict (Set.Ici n) := by
    rw [MeasureTheory.Measure.restrict_restrict measurableSet_Ici]
    have hset : Set.Ici n ∩ Set.Ici (1 : ℝ) = Set.Ici n := by
      ext t
      simp only [Set.mem_inter_iff, Set.mem_Ici]
      constructor
      · intro ht
        exact ht.1
      · intro ht
        exact ⟨ht, hn.trans ht⟩
    rw [hset]
  rw [hres, MeasureTheory.integral_const_mul, integral_rpow_neg_two hpos]

theorem OMA.solution : type_of% @OMA.S_mo_219705.main := by
  intro P hP
  classical
  have hInt : ∀ S ∈ P.powerset,
      IntegrableOn (fun t : ℝ =>
        (if ((∏ p ∈ S, p : ℕ) : ℝ) ≤ t then (-1 : ℝ) ^ S.card else 0) *
          t ^ (-2 : ℝ)) (Set.Ici 1) := by
    intro S _hS
    exact integrable_term _ _
  have hn : ∀ S ∈ P.powerset, (1 : ℝ) ≤ ((∏ p ∈ S, p : ℕ) : ℝ) := by
    intro S hS
    have hsub : S ⊆ P := Finset.mem_powerset.mp hS
    have hpos : 0 < ∏ p ∈ S, p :=
      Finset.prod_pos fun p hp => (hP p (hsub hp)).pos
    have hnat : 1 ≤ ∏ p ∈ S, p := hpos
    exact_mod_cast hnat
  calc
    _ = ∑ S ∈ P.powerset,
        (-1 : ℝ) ^ S.card * (((∏ p ∈ S, p : ℕ) : ℝ))⁻¹ := by
      rw [MeasureTheory.integral_finsetSum P.powerset hInt]
      apply Finset.sum_congr rfl
      intro S hS
      exact integral_term ((-1 : ℝ) ^ S.card) (((∏ p ∈ S, p : ℕ) : ℝ)) (hn S hS)
    _ = ∑ S ∈ P.powerset, ∏ p ∈ S, (-(p : ℝ)⁻¹) := by
      apply Finset.sum_congr rfl
      intro S _hS
      calc
        (-1 : ℝ) ^ S.card * (((∏ p ∈ S, p : ℕ) : ℝ))⁻¹ =
            (∏ _p ∈ S, (-1 : ℝ)) * (∏ p ∈ S, (p : ℝ))⁻¹ := by
          simp
        _ = (∏ _p ∈ S, (-1 : ℝ)) * ∏ p ∈ S, (p : ℝ)⁻¹ := by
          rw [Finset.prod_inv_distrib]
        _ = ∏ p ∈ S, ((-1 : ℝ) * (p : ℝ)⁻¹) := by
          rw [Finset.prod_mul_distrib]
        _ = ∏ p ∈ S, (-(p : ℝ)⁻¹) := by
          apply Finset.prod_congr rfl
          intro p _hp
          ring
    _ = ∏ p ∈ P, (1 - (p : ℝ)⁻¹) := by
      symm
      simpa [sub_eq_add_neg, add_comm] using
        (Finset.prod_add (s := P) (f := fun p : ℕ => -(p : ℝ)⁻¹)
          (g := fun _ : ℕ => (1 : ℝ)))
