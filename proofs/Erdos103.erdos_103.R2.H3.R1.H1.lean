import OMAReductions.R_Erdos103_erdos_103_R2_H3_R1

open Erdos103 EuclideanGeometry Filter Finset
open scoped Topology

-- The square of a moving distance is a quadratic polynomial in time.
private def movePoint (v : ℝ² → ℝ²) (t : ℝ) (x : ℝ²) : ℝ² := x + t • v x

private theorem move_dist_sq (v : ℝ² → ℝ²) (t : ℝ) (x y : ℝ²) :
    dist (movePoint v t x) (movePoint v t y) ^ 2 =
      dist x y ^ 2 + 2 * t * inner ℝ (x-y) (v x-v y) + t ^ 2 * ‖v x-v y‖ ^ 2 := by
  simp only [movePoint, dist_eq_norm, add_sub_add_comm, ← smul_sub, norm_add_sq_real,
    real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

private theorem avoid_distance (v : ℝ² → ℝ²) (x y : ℝ²) (hne : v x ≠ v y) (r : ℝ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), dist (movePoint v t x) (movePoint v t y) ≠ r := by
  let P : Polynomial ℝ := Polynomial.monomial 2 (‖v x - v y‖ ^ 2) +
    Polynomial.monomial 1 (2 * inner ℝ (x-y) (v x-v y)) +
    Polynomial.monomial 0 (dist x y ^ 2 - r ^ 2)
  have hp : P ≠ 0 := by
    intro eqn
    have h := congrArg (fun p : Polynomial ℝ => p.coeff 2) eqn
    have z : ‖v x - v y‖ ^ 2 = 0 := by
      simpa only [P, Polynomial.coeff_add, Polynomial.coeff_zero, Polynomial.coeff_monomial,
        if_pos rfl, if_neg (by decide : (1 : ℕ) ≠ 2), if_neg (by decide : (0 : ℕ) ≠ 2),
        if_neg (by decide : (2 : ℕ) ≠ 1), if_neg (by decide : (2 : ℕ) ≠ 0),
        if_true, add_zero] using h
    exact (pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))) z
  have limit : 𝓝[>] (0 : ℝ) ≤ cofinite :=
    (nhdsWithin_mono _ (show Set.Ioi (0 : ℝ) ⊆ {0}ᶜ from fun _ ht => ne_of_gt ht)).trans
      (nhdsNE_le_cofinite _)
  have avoid : ∀ᶠ t in 𝓝[>] (0 : ℝ), ¬ P.IsRoot t :=
    limit (Polynomial.finite_setOfPred_isRoot hp).compl_mem_cofinite
  filter_upwards [avoid] with t ht
  intro eqn
  apply ht
  change P.eval t = 0
  simp only [P, Polynomial.eval_add, Polynomial.eval_monomial, pow_one, pow_zero, mul_one]
  have h := move_dist_sq v t x y
  rw [eqn] at h
  linarith only [h]

-- A sufficiently small positive motion keeps all constraints valid.
private theorem stable_moves (n : ℕ) (A : Finset ℝ²) (hA : IsMinimiser n A)
    (v : ℝ² → ℝ²)
    (unit : ∀ x ∈ A, ∀ y ∈ A, dist x y = 1 → 0 ≤ inner ℝ (x-y) (v x-v y))
    (diam : ∀ x ∈ A, ∀ y ∈ A, dist x y = Metric.diam (A : Set ℝ²) → v x = v y) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), IsMinimiser n (A.image (movePoint v t)) := by
  classical
  have tend (x y : ℝ²) :
      Tendsto (fun t : ℝ => dist (movePoint v t x) (movePoint v t y))
        (𝓝[>] 0) (𝓝 (dist x y)) := by
    have hc : Continuous (fun t : ℝ => dist (movePoint v t x) (movePoint v t y)) := by
      unfold movePoint
      fun_prop
    simpa [movePoint] using hc.continuousAt.continuousWithinAt.tendsto (x := (0 : ℝ))
  have pairs : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x ∈ A, ∀ y ∈ A,
      (x ≠ y → 1 ≤ dist (movePoint v t x) (movePoint v t y)) ∧
      dist (movePoint v t x) (movePoint v t y) ≤ Metric.diam (A : Set ℝ²) := by
    apply (eventually_all_finset A).mpr
    intro x hx
    apply (eventually_all_finset A).mpr
    intro y hy
    apply Filter.Eventually.and
    · by_cases he : x = y
      · exact Eventually.of_forall (fun _ h => (h he).elim)
      have hsep := hA.1.2 hx hy he
      have hxy : 1 ≤ dist x y := by
        simpa [edist_dist] using ENNReal.toReal_mono (edist_ne_top x y) hsep
      rcases hxy.eq_or_lt with h | h
      · have hinner := unit x hx y hy h.symm
        filter_upwards [self_mem_nhdsWithin] with t ht
        intro _
        have ht' : 0 < t := ht
        have e := move_dist_sq v t x y
        rw [← h] at e
        nlinarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) ht'.le) hinner,
          mul_nonneg (sq_nonneg t) (sq_nonneg ‖v x-v y‖),
          dist_nonneg (x := movePoint v t x) (y := movePoint v t y)]
      · filter_upwards [(tend x y).eventually (lt_mem_nhds h)] with t ht
        exact fun _ => ht.le
    · have upper := Metric.dist_le_diam_of_mem A.finite_toSet.isBounded hx hy
      rcases upper.eq_or_lt with h | h
      · have hv := diam x hx y hy h
        exact Eventually.of_forall fun t => by
          simpa [movePoint, hv, dist_add_right] using upper
      · filter_upwards [(tend x y).eventually (gt_mem_nhds h)] with t ht
        exact ht.le
  filter_upwards [pairs] with t hp
  have inj : Set.InjOn (movePoint v t) (A : Set ℝ²) := by
    intro x hx y hy he
    by_contra hne
    have h := (hp x hx y hy).1 hne
    simp [he] at h
    linarith
  have belongs : A.image (movePoint v t) ∈ separatedSets n := by
    refine ⟨(Finset.card_image_of_injOn inj).trans hA.1.1, ?_⟩
    intro x hx y hy hne
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    rw [edist_dist]
    simpa using ENNReal.ofReal_le_ofReal ((hp a ha b hb).1 (fun e => hne (congrArg _ e)))
  have smaller : Metric.diam (A.image (movePoint v t) : Set ℝ²) ≤ Metric.diam (A : Set ℝ²) := by
    apply Metric.diam_le_of_forall_dist_le Metric.diam_nonneg
    intro x hx y hy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    exact (hp a ha b hb).2
  exact ⟨belongs, fun _ hB => smaller.trans (hA.2 hB)⟩

-- A new distance outside all earlier distance lists gives a new congruence class.
private lemma reverse_congruence {A B : Finset ℝ²} (h : Congruent A B) : Congruent B A := by
  obtain ⟨f, image⟩ := h
  refine ⟨f.symm, ?_⟩
  rw [← image]
  ext z
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    simpa using hx
  · intro hz
    exact ⟨f z, ⟨z, hz, rfl⟩, f.symm_apply_apply z⟩

theorem OMA.solution : OMA.R_Erdos103_erdos_103_R2_H3_R1.H1 := by
  classical
  intro n A minA v unit diam diff
  obtain ⟨x, hx, y, hy, vxy⟩ := diff
  have make (m : ℕ) : ∃ S : Finset (Finset ℝ²), S.card = m ∧ (∀ B ∈ S, IsMinimiser n B) ∧
      (∀ B ∈ S, ∀ C ∈ S, B ≠ C → ¬Congruent B C) := by
    induction m with
    | zero => exact ⟨∅, by simp, by simp, by simp⟩
    | succ m ih =>
      obtain ⟨S, card, minim, incongr⟩ := ih
      have exclude : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ B ∈ S, ∀ u ∈ B, ∀ w ∈ B,
          dist (movePoint v t x) (movePoint v t y) ≠ dist u w := by
        apply (eventually_all_finset S).2
        intro B _
        apply (eventually_all_finset B).2
        intro u _
        exact (eventually_all_finset B).2 (fun w _ => avoid_distance v x y vxy (dist u w))
      obtain ⟨t, good, fresh⟩ := ((stable_moves n A minA v unit diam).and exclude).exists
      let C := A.image (movePoint v t)
      have noncong (B : Finset ℝ²) (hB : B ∈ S) : ¬ Congruent C B := by
        rintro ⟨f, eqn⟩
        have mem (z : ℝ²) (hz : z ∈ A) : f (movePoint v t z) ∈ B := by
          change f (movePoint v t z) ∈ (B : Set ℝ²)
          rw [← eqn]
          exact ⟨_, Finset.mem_image_of_mem _ hz, rfl⟩
        exact fresh B hB _ (mem x hx) _ (mem y hy) (f.dist_eq _ _).symm
      have outside : C ∉ S := by
        intro hc
        exact noncong C hc ⟨IsometryEquiv.refl _, Set.image_id _⟩
      refine ⟨insert C S, by rw [card_insert_of_notMem outside, card], ?_, ?_⟩
      · intro B hB
        rcases Finset.mem_insert.mp hB with rfl | hB
        · exact good
        · exact minim _ hB
      · intro D hD B hB dne
        rcases Finset.mem_insert.mp hD with rfl | hD <;>
          rcases Finset.mem_insert.mp hB with rfl | hB
        · exact (dne rfl).elim
        · exact noncong _ hB
        · exact fun con => noncong _ hD (reverse_congruence con)
        · exact incongr _ hD _ hB dne
  intro m
  obtain ⟨S, card, minim, pairs⟩ := make m
  exact le_iSup_of_le S (le_iSup_of_le ⟨minim, pairs⟩ (by rw [card]))
