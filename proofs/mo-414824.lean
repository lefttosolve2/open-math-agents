import OMAStatements.S_mo_414824
import Mathlib

/-!
Kuratowski-type embedding: u x i := dist (f x) (a i). Since f takes values in the list a,
u is an isometry for the sup metric. Each coordinate is bounded and measurable, and since
distinct values of f are at distance at least δ, a constant g works in the Hajlasz bound.
The decoder v picks a preimage and is 1-Lipschitz by the isometry.
-/

theorem OMA.solution : type_of% @OMA.S_mo_414824.main := by
  intro X Y _ _ _ _ _ _ μ _ s δ f k a hs hδ hf hfa hsep
  obtain ⟨D, hD0, hDle⟩ : ∃ D : ℝ, 0 ≤ D ∧ ∀ i j, dist (a i) (a j) ≤ D :=
    ⟨∑ i, ∑ j, dist (a i) (a j),
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => dist_nonneg,
      fun i j => (Finset.single_le_sum (f := fun j => dist (a i) (a j))
        (fun j _ => dist_nonneg) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun i => ∑ j, dist (a i) (a j))
          (fun i _ => Finset.sum_nonneg fun j _ => dist_nonneg) (Finset.mem_univ i))⟩
  have hfD : ∀ x y, dist (f x) (f y) ≤ D := by
    intro x y
    obtain ⟨i, hi⟩ := hfa x
    obtain ⟨j, hj⟩ := hfa y
    rw [hi, hj]
    exact hDle i j
  let u : X → (Fin k → ℝ) := fun x i => dist (f x) (a i)
  have hiso : ∀ x y, dist (u x) (u y) = dist (f x) (f y) := by
    intro x y
    apply le_antisymm
    · rw [dist_pi_le_iff dist_nonneg]
      intro i
      show dist (dist (f x) (a i)) (dist (f y) (a i)) ≤ dist (f x) (f y)
      rw [Real.dist_eq]
      exact abs_dist_sub_le _ _ _
    · obtain ⟨i, hi⟩ := hfa y
      have h : dist (dist (f x) (a i)) (dist (f y) (a i)) ≤ dist (u x) (u y) :=
        dist_le_pi_dist (u x) (u y) i
      rw [Real.dist_eq, ← hi, dist_self, sub_zero, abs_of_nonneg dist_nonneg] at h
      exact h
  have hinj : ∀ x y, u x = u y → f x = f y := by
    intro x y h
    have h2 := hiso x y
    rw [h, dist_self] at h2
    exact dist_eq_zero.mp h2.symm
  have hmeas : ∀ i, Measurable fun x => u x i := fun i =>
    (continuous_id.dist continuous_const).measurable.comp hf
  refine ⟨u, fun p => f (Classical.choose (Set.mem_range.mp p.2)),
    measurable_pi_iff.mpr hmeas, ?_, hiso, ?_, ?_⟩
  · intro i
    refine ⟨?_, fun _ => D / δ ^ s, MeasureTheory.integrable_const _,
      fun _ => div_nonneg hD0 (Real.rpow_nonneg hδ.le s), ∅, MeasureTheory.measure_empty,
      fun x _ y _ => ?_⟩
    · refine MeasureTheory.Integrable.of_bound (hmeas i).aestronglyMeasurable D
        (Filter.Eventually.of_forall fun x => ?_)
      show ‖dist (f x) (a i)‖ ≤ D
      rw [Real.norm_eq_abs, abs_of_nonneg dist_nonneg]
      obtain ⟨j, hj⟩ := hfa x
      rw [hj]
      exact hDle j i
    · show dist (dist (f x) (a i)) (dist (f y) (a i)) ≤ (D / δ ^ s + D / δ ^ s) * dist x y ^ s
      have h1 : dist (dist (f x) (a i)) (dist (f y) (a i)) ≤ dist (f x) (f y) := by
        rw [Real.dist_eq]
        exact abs_dist_sub_le _ _ _
      have hq : 0 ≤ D / δ ^ s := div_nonneg hD0 (Real.rpow_nonneg hδ.le s)
      have ht : 0 ≤ dist x y ^ s := Real.rpow_nonneg (@dist_nonneg _ _ x y) s
      have hqt := mul_nonneg hq ht
      by_cases hxy : f x = f y
      · have h0 : dist (f x) (f y) = 0 := by rw [hxy, dist_self]
        nlinarith
      · have hd := hsep x y hxy
        have hpos : 0 < δ ^ s := Real.rpow_pos_of_pos hδ s
        have hle : δ ^ s ≤ dist x y ^ s := Real.rpow_le_rpow hδ.le hd hs.le
        calc dist (dist (f x) (a i)) (dist (f y) (a i)) ≤ dist (f x) (f y) := h1
          _ ≤ D := hfD x y
          _ = D / δ ^ s * δ ^ s := (div_mul_cancel₀ D hpos.ne').symm
          _ ≤ D / δ ^ s * dist x y ^ s := mul_le_mul_of_nonneg_left hle hq
          _ ≤ (D / δ ^ s + D / δ ^ s) * dist x y ^ s := by linarith
  · refine LipschitzWith.mk_one fun p q => ?_
    show dist (f (Classical.choose (Set.mem_range.mp p.2)))
      (f (Classical.choose (Set.mem_range.mp q.2))) ≤ dist p q
    rw [← hiso, Classical.choose_spec (Set.mem_range.mp p.2),
      Classical.choose_spec (Set.mem_range.mp q.2)]
    exact le_of_eq (Subtype.dist_eq p q).symm
  · intro x
    exact hinj _ _ (Classical.choose_spec (Set.mem_range.mp (Set.rangeFactorization u x).2))
