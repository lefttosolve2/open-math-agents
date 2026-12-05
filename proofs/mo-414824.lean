import OMAStatements.S_mo_414824
import Mathlib

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_414824.main := by
  classical
  intro X Y _ _ _ _ _ _ μ _ s δ f k a hs hδ hf hfa hsep
  obtain ⟨u, hu⟩ : ∃ u : X → Fin k → ℝ, ∀ x i, u x i = dist (f x) (a i) :=
    ⟨fun x i => dist (f x) (a i), fun _ _ => rfl⟩
  have hiso : ∀ x y, dist (u x) (u y) = dist (f x) (f y) := by
    intro x y
    apply le_antisymm
    · refine (dist_pi_le_iff dist_nonneg).2 fun i => ?_
      rw [hu, hu, Real.dist_eq]
      exact abs_dist_sub_le (f x) (f y) (a i)
    · obtain ⟨i, hi⟩ := hfa x
      have h := dist_le_pi_dist (u x) (u y) i
      have h2 : dist (u x i) (u y i) = dist (f x) (f y) := by
        rw [hu, hu, Real.dist_eq, hi, dist_self, zero_sub, abs_neg,
          abs_of_nonneg dist_nonneg, dist_comm]
      rw [← h2]
      exact h
  have hinj : ∀ x x', u x' = u x → f x' = f x := by
    intro x x' h
    apply eq_of_dist_eq_zero
    rw [← hiso, h, dist_self]
  have hmeas : ∀ i, Measurable fun x => u x i := by
    intro i
    have h1 : (fun x => u x i) = (fun y => dist y (a i)) ∘ f := by
      funext x
      simp [hu]
    rw [h1]
    exact (continuous_id.dist continuous_const).measurable.comp hf
  have hD0 : 0 ≤ ∑ j, ∑ l, dist (a j) (a l) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => dist_nonneg
  have hDle : ∀ j l, dist (a j) (a l) ≤ ∑ j, ∑ l, dist (a j) (a l) := by
    intro j l
    calc dist (a j) (a l) ≤ ∑ l, dist (a j) (a l) :=
          Finset.single_le_sum (f := fun l => dist (a j) (a l))
            (fun _ _ => dist_nonneg) (Finset.mem_univ l)
      _ ≤ ∑ j, ∑ l, dist (a j) (a l) :=
          Finset.single_le_sum (f := fun j => ∑ l, dist (a j) (a l))
            (fun _ _ => Finset.sum_nonneg fun _ _ => dist_nonneg) (Finset.mem_univ j)
  obtain ⟨D, hDdef⟩ : ∃ D : ℝ, D = ∑ j, ∑ l, dist (a j) (a l) := ⟨_, rfl⟩
  rw [← hDdef] at hD0 hDle
  have hδs : 0 < δ ^ s := Real.rpow_pos_of_pos hδ s
  have hbd : ∀ x y, dist (f x) (f y) ≤ D := by
    intro x y
    obtain ⟨j, hj⟩ := hfa x
    obtain ⟨l, hl⟩ := hfa y
    rw [hj, hl]
    exact hDle j l
  have hg0 : 0 ≤ D / (2 * δ ^ s) := div_nonneg hD0 (mul_pos two_pos hδs).le
  refine ⟨u, fun p => f (Classical.choose (Set.mem_range.1 p.2)),
    measurable_pi_iff.2 hmeas, ?_, hiso, ?_, ?_⟩
  · intro i
    unfold OMA.S_mo_414824.HajlaszW
    refine ⟨?_, fun _ => D / (2 * δ ^ s), integrable_const _, fun _ => hg0, ∅,
      measure_empty, ?_⟩
    · refine Integrable.of_bound (hmeas i).aestronglyMeasurable D
        (Filter.Eventually.of_forall fun x => ?_)
      rw [hu, Real.norm_eq_abs, abs_of_nonneg dist_nonneg]
      obtain ⟨j, hj⟩ := hfa x
      rw [hj]
      exact hDle j i
    · intro x _ y _
      show dist (u x i) (u y i) ≤ (D / (2 * δ ^ s) + D / (2 * δ ^ s)) * dist x y ^ s
      by_cases hfxy : f x = f y
      · rw [hu, hu, hfxy, dist_self]
        exact mul_nonneg (add_nonneg hg0 hg0) (Real.rpow_nonneg dist_nonneg s)
      · have h1 : δ ^ s ≤ dist x y ^ s := Real.rpow_le_rpow hδ.le (hsep x y hfxy) hs.le
        have h2 : dist (u x i) (u y i) ≤ D := by
          rw [hu, hu, Real.dist_eq]
          exact (abs_dist_sub_le (f x) (f y) (a i)).trans (hbd x y)
        have h3 : D / (2 * δ ^ s) + D / (2 * δ ^ s) = D / δ ^ s := by
          field_simp
          ring
        rw [h3]
        calc dist (u x i) (u y i) ≤ D := h2
          _ = D / δ ^ s * δ ^ s := by field_simp
          _ ≤ D / δ ^ s * dist x y ^ s :=
              mul_le_mul_of_nonneg_left h1 (div_nonneg hD0 hδs.le)
  · refine LipschitzWith.mk_one fun p q => ?_
    have hp : u (Classical.choose (Set.mem_range.1 p.2)) = p.1 :=
      Classical.choose_spec (Set.mem_range.1 p.2)
    have hq : u (Classical.choose (Set.mem_range.1 q.2)) = q.1 :=
      Classical.choose_spec (Set.mem_range.1 q.2)
    have h : dist (f (Classical.choose (Set.mem_range.1 p.2)))
        (f (Classical.choose (Set.mem_range.1 q.2))) = dist p.1 q.1 := by
      rw [← hiso, hp, hq]
    exact h.le
  · intro x
    exact hinj x _ (Classical.choose_spec (Set.mem_range.1 (Set.rangeFactorization u x).2))
