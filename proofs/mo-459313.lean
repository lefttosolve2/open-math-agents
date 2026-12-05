import OMAStatements.S_mo_459313

namespace OMA.P_mo_459313

open OMA.S_mo_459313 MeasureTheory
open scoped ENNReal

private lemma direction_add (x y : Phase) : direction (x + y) = direction x * direction y := by
  unfold direction
  rw [AddCircle.toCircle_add]
  rfl

private lemma norm_direction (x : Phase) : ‖direction x‖ = 1 := by
  unfold direction
  exact Circle.norm_coe _

private lemma measurePreserving_shift (n : ℕ) (a : Phase) :
    MeasurePreserving (fun x : Fin (n + 1) → Phase => Function.update x 0 (x 0 + a))
      (phases (n + 1)) (phases (n + 1)) := by
  let g : (i : Fin (n + 1)) → Phase → Phase := fun i y => if i = 0 then y + a else y
  have hfun : (fun x : Fin (n + 1) → Phase => Function.update x 0 (x 0 + a)) =
      fun x i => g i (x i) := by
    funext x i
    by_cases hi : i = 0
    · subst hi; simp [g]
    · simp [g, hi]
  rw [hfun]
  have hmp : ∀ i : Fin (n + 1),
      MeasurePreserving (g i) AddCircle.haarAddCircle AddCircle.haarAddCircle := by
    intro i
    by_cases hi : i = 0
    · subst hi
      simpa [g] using measurePreserving_add_right AddCircle.haarAddCircle a
    · have hgi : g i = id := by funext y; simp [g, hi]
      rw [hgi]
      exact MeasurePreserving.id AddCircle.haarAddCircle
  refine ⟨measurable_pi_lambda _ fun i => (hmp i).measurable.comp (measurable_pi_apply i), ?_⟩
  unfold phases
  rw [Measure.pi_map_pi (fun i => (hmp i).measurable.aemeasurable)]
  congr 1
  funext i
  exact (hmp i).map_eq

private lemma measurableSet_nearBoth (n : ℕ) (σ ε : ℝ) :
    MeasurableSet (nearBoth (n := n) σ ε) := by
  have hcont_dir : Continuous direction := continuous_subtype_val.comp AddCircle.continuous_toCircle
  have hcont_end : ∀ s : ℝ, Continuous (endpoint (n := n) s) := fun s =>
    continuous_finsetSum _ fun i _ => by
      fun_prop
  exact (isOpen_lt (hcont_end σ).norm continuous_const).measurableSet.inter
    (isOpen_lt (hcont_end (1 - σ)).norm continuous_const).measurableSet

private lemma packing_bound (n : ℕ) (σ ε : ℝ) (S : Finset Phase)
    (hS : (↑S : Set Phase).Pairwise (fun a b => 2 * ε ≤ ‖direction a - direction b‖)) :
    (S.card : ℝ≥0∞) * phases (n + 1) (nearBoth σ ε) ≤ 1 := by
  let T : Phase → (Fin (n + 1) → Phase) → (Fin (n + 1) → Phase) :=
    fun a x => Function.update x 0 (x 0 + a)
  let A : Phase → Set (Fin (n + 1) → Phase) := fun a => T a ⁻¹' nearBoth σ ε
  have hA_meas : ∀ a, MeasurableSet (A a) := fun a =>
    (measurableSet_nearBoth (n + 1) σ ε).preimage (measurePreserving_shift n a).measurable
  have hA_vol : ∀ a, phases (n + 1) (A a) = phases (n + 1) (nearBoth σ ε) := fun a =>
    (measurePreserving_shift n a).measure_preimage (measurableSet_nearBoth (n + 1) σ ε).nullMeasurableSet
  have hA_disj : (↑S : Set Phase).PairwiseDisjoint A := by
    intro a ha b hb hab
    change Disjoint (A a) (A b)
    rw [Set.disjoint_left]
    intro x hxa hxb
    have hxa' : ‖endpoint σ (T a x)‖ < ε := hxa.1
    have hxb' : ‖endpoint σ (T b x)‖ < ε := hxb.1
    have hdiff : endpoint σ (T a x) - endpoint σ (T b x) =
        direction (x 0) * (direction a - direction b) := by
      unfold endpoint
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ i : Fin (n + 1), i ≠ 0 →
          (((i.val + 1 : ℕ) : ℝ) ^ (-σ) : ℝ) • direction (T a x i) -
          (((i.val + 1 : ℕ) : ℝ) ^ (-σ) : ℝ) • direction (T b x i) = 0 := by
        intro i hi
        simp [T, hi]
      rw [Finset.sum_eq_single (0 : Fin (n + 1)) (fun i _ hi => hterm i hi)
        (fun h => absurd (Finset.mem_univ _) h)]
      simp [T, direction_add, mul_sub]
    have hnorm_diff : ‖endpoint σ (T a x) - endpoint σ (T b x)‖ = ‖direction a - direction b‖ := by
      rw [hdiff, norm_mul, norm_direction, one_mul]
    have htri : ‖endpoint σ (T a x) - endpoint σ (T b x)‖ ≤
        ‖endpoint σ (T a x)‖ + ‖endpoint σ (T b x)‖ := norm_sub_le _ _
    have hsep := hS ha hb hab
    linarith
  have hsum : ∑ a ∈ S, phases (n + 1) (A a) = phases (n + 1) (⋃ a ∈ S, A a) :=
    (measure_biUnion_finset hA_disj (fun a _ => hA_meas a)).symm
  have hcard : (S.card : ℝ≥0∞) * phases (n + 1) (nearBoth σ ε) = ∑ a ∈ S, phases (n + 1) (A a) := by
    simp [hA_vol]
  rw [hcard, hsum]
  calc phases (n + 1) (⋃ a ∈ S, A a) ≤ phases (n + 1) Set.univ := measure_mono (Set.subset_univ _)
    _ = 1 := by unfold phases; exact measure_univ

theorem solution :
    (∀ (n : ℕ) (σ ε : ℝ) (S : Finset Phase),
      (↑S : Set Phase).Pairwise (fun a b => 2 * ε ≤ ‖direction a - direction b‖) →
      (S.card : ℝ≥0∞) * phases (n + 1) (nearBoth σ ε) ≤ 1) ∧
    (∀ (n : ℕ) (σ ε : ℝ), ε ≤ 1 →
      phases (n + 1) (nearBoth σ ε) ≤ 1 / 2) := by
  refine ⟨packing_bound, ?_⟩
  intro n σ ε hε
  let p0 : Phase := (0 : ℝ)
  let p1 : Phase := (1 / 2 : ℝ)
  have hd0 : direction p0 = 1 := by
    simp [direction, p0]
  have hd1 : direction p1 = -1 := by
    unfold direction p1
    rw [AddCircle.toCircle_apply_mk]
    simp only [Circle.coe_exp, div_one, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.ofReal_div, Complex.ofReal_one]
    rw [show (2 : ℂ) * (Real.pi : ℂ) * (1 / 2) * Complex.I = Real.pi * Complex.I by ring,
      Complex.exp_pi_mul_I]
  have hne : p0 ≠ p1 := by
    intro h
    have := congrArg direction h
    rw [hd0, hd1] at this
    norm_num at this
  let S : Finset Phase := {p0, p1}
  have hcard : S.card = 2 := Finset.card_pair hne
  have hpair : (↑S : Set Phase).Pairwise (fun a b => 2 * ε ≤ ‖direction a - direction b‖) := by
    intro a ha b hb hab
    simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · rw [hd0, hd1]; norm_num; linarith
    · rw [hd0, hd1]; norm_num; linarith
    · exact absurd rfl hab
  have hbound := packing_bound n σ ε S hpair
  rw [hcard] at hbound
  have h2 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have h2top : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  calc phases (n + 1) (nearBoth σ ε)
      = (2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞) * phases (n + 1) (nearBoth σ ε)) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel h2 h2top, one_mul]
    _ ≤ (2 : ℝ≥0∞)⁻¹ * 1 := mul_le_mul_of_nonneg_left hbound zero_le
    _ = 1 / 2 := by rw [mul_one, one_div]

end OMA.P_mo_459313

theorem OMA.solution : type_of% @OMA.S_mo_459313.main := OMA.P_mo_459313.solution
