import OMAStatements.S_mo_309455
import Mathlib

namespace OMA.MO309455

open MeasureTheory ENNReal

/-- The underlying set: countably many atoms `pt n` and one limit point `top`. -/
def X : Type := Option ℕ

instance : DecidableEq X := inferInstanceAs (DecidableEq (Option ℕ))
instance : Countable X := inferInstanceAs (Countable (Option ℕ))

/-- The n-th atom. -/
def pt (n : ℕ) : X := some n

/-- The limit point. -/
def top : X := none

theorem X_cases (x : X) : x = top ∨ ∃ n, x = pt n := by
  cases x with
  | none => exact Or.inl rfl
  | some n => exact Or.inr ⟨n, rfl⟩

theorem pt_inj {m n : ℕ} (h : pt m = pt n) : m = n := Option.some.inj h

theorem pt_ne_top (n : ℕ) : pt n ≠ top := Option.some_ne_none n

/-- The scale of the n-th atom: `exp (-2^n)`. -/
noncomputable def a (n : ℕ) : ℝ := Real.exp (-(2 : ℝ) ^ n)

theorem a_pos (n : ℕ) : 0 < a n := Real.exp_pos _

theorem a_anti {m n : ℕ} (h : m ≤ n) : a n ≤ a m :=
  Real.exp_le_exp.2 (neg_le_neg (pow_le_pow_right₀ one_le_two h))

theorem a_le_half (n : ℕ) : a n ≤ 1 / 2 := by
  have h1 : a n ≤ Real.exp (-1) :=
    Real.exp_le_exp.2 (neg_le_neg (one_le_pow₀ one_le_two))
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ); linarith
  have h3 : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) h2
  linarith

theorem a_succ_le (n : ℕ) : a (n + 1) ≤ a n / 2 := by
  have h : a (n + 1) = a n * a n := by
    unfold a; rw [← Real.exp_add]; congr 1; ring
  rw [h]
  have := a_le_half n
  have := a_pos n
  nlinarith

theorem two_a_le {n j : ℕ} (h : n < j) : 2 * a j ≤ a n := by
  have h1 : a j ≤ a (n + 1) := a_anti h
  have h2 := a_succ_le n
  linarith

theorem exists_a_lt (r : ℝ) (hr : 0 < r) : ∃ n, a n < r := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (-Real.log r) (one_lt_two (α := ℝ))
  refine ⟨n, ?_⟩
  have : a n < Real.exp (Real.log r) := Real.exp_lt_exp.2 (by linarith)
  rwa [Real.exp_log hr] at this

/-- Scale function on `X`: `0` at the limit point, `a n` at the n-th atom. -/
noncomputable def sz : X → ℝ := fun x => Option.elim x 0 a

theorem sz_pt (n : ℕ) : sz (pt n) = a n := rfl

theorem sz_top : sz top = 0 := rfl

theorem sz_nonneg (x : X) : 0 ≤ sz x := by
  rcases X_cases x with rfl | ⟨n, rfl⟩
  · exact le_rfl
  · exact (a_pos n).le

/-- The (ultra)metric: distinct points are at distance the larger of their scales. -/
noncomputable def dd (x y : X) : ℝ := if x = y then 0 else max (sz x) (sz y)

theorem dd_triangle (x y z : X) : dd x z ≤ dd x y + dd y z := by
  unfold dd
  have hx := sz_nonneg x
  have hy := sz_nonneg y
  have hz := sz_nonneg z
  by_cases h1 : x = z
  · rw [if_pos h1]
    have e1 : 0 ≤ (if x = y then 0 else max (sz x) (sz y)) := by
      split_ifs
      · exact le_rfl
      · exact le_max_of_le_left hx
    have e2 : 0 ≤ (if y = z then 0 else max (sz y) (sz z)) := by
      split_ifs
      · exact le_rfl
      · exact le_max_of_le_left hy
    linarith
  · rw [if_neg h1]
    by_cases h2 : x = y
    · subst h2; simp [if_neg h1]
    · by_cases h3 : y = z
      · subst h3; simp [if_neg h2]
      · rw [if_neg h2, if_neg h3]
        apply max_le
        · linarith [le_max_left (sz x) (sz y), le_max_right (sz y) (sz z)]
        · linarith [le_max_left (sz x) (sz y), le_max_right (sz y) (sz z)]

theorem dd_eq_zero (x y : X) (h : dd x y = 0) : x = y := by
  by_contra hne
  unfold dd at h
  rw [if_neg hne] at h
  have : 0 < max (sz x) (sz y) := by
    rcases X_cases x with rfl | ⟨n, rfl⟩
    · rcases X_cases y with rfl | ⟨n, rfl⟩
      · exact absurd rfl hne
      · exact lt_max_of_lt_right (a_pos n)
    · exact lt_max_of_lt_left (a_pos n)
  linarith

noncomputable instance : MetricSpace X where
  dist := dd
  dist_self x := by simp [dd]
  dist_comm x y := by
    unfold dd
    by_cases h : x = y
    · subst h; rfl
    · rw [if_neg h, if_neg (Ne.symm h), max_comm]
  dist_triangle := dd_triangle
  eq_of_dist_eq_zero := fun {x y} h => dd_eq_zero x y h

theorem dist_def (x y : X) : dist x y = if x = y then 0 else max (sz x) (sz y) := rfl

theorem ball_big {x : X} {r : ℝ} (hr : sz x < r) : Metric.ball x r = {y | sz y < r} := by
  ext y
  rw [Metric.mem_ball, dist_def]
  change (if y = x then 0 else max (sz y) (sz x)) < r ↔ sz y < r
  by_cases h : y = x
  · subst h
    rw [if_pos rfl]
    exact ⟨fun _ => hr, fun _ => lt_of_le_of_lt (sz_nonneg y) hr⟩
  · rw [if_neg h, max_lt_iff]
    exact ⟨fun h => h.1, fun h => ⟨h, hr⟩⟩

theorem ball_small {x : X} {r : ℝ} (hr0 : 0 < r) (hr : r ≤ sz x) : Metric.ball x r = {x} := by
  ext y
  rw [Metric.mem_ball, dist_def, Set.mem_singleton_iff]
  by_cases h : y = x
  · rw [if_pos h]; exact ⟨fun _ => h, fun _ => hr0⟩
  · rw [if_neg h]
    exact ⟨fun h' => absurd (lt_of_le_of_lt (le_max_right _ _) h') (not_lt.2 hr),
      fun h' => absurd h' h⟩

noncomputable instance : MeasurableSpace X := borel X

instance : BorelSpace X := ⟨rfl⟩

/-- The measure: mass `2^(-n)` at the n-th atom, no mass at the limit point. -/
noncomputable def μ : Measure X :=
  Measure.sum (fun n : ℕ => ((2 : ℝ≥0∞)⁻¹) ^ n • Measure.dirac (pt n))

theorem meas (S : Set X) : MeasurableSet S := (Set.to_countable S).measurableSet

theorem μ_apply (S : Set X) :
    μ S = ∑' n : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ n * S.indicator 1 (pt n) := by
  rw [μ, Measure.sum_apply _ (meas S)]
  simp [Measure.dirac_apply]

theorem le_μ {S : Set X} {n : ℕ} (hn : pt n ∈ S) : ((2 : ℝ≥0∞)⁻¹) ^ n ≤ μ S := by
  rw [μ_apply]
  refine le_trans ?_ (ENNReal.le_tsum n)
  simp [Set.indicator_of_mem hn]

theorem μ_le_two (S : Set X) : μ S ≤ 2 := by
  rw [μ_apply]
  calc ∑' n : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ n * S.indicator 1 (pt n)
      ≤ ∑' n : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ n := by
        refine ENNReal.tsum_le_tsum (fun n => ?_)
        by_cases h : pt n ∈ S
        · simp [Set.indicator_of_mem h]
        · simp [Set.indicator_of_notMem h]
    _ = 2 := ENNReal.tsum_geometric_two

theorem two_mul_w (n : ℕ) : 2 * ((2 : ℝ≥0∞)⁻¹) ^ (n + 1) = ((2 : ℝ≥0∞)⁻¹) ^ n := by
  rw [pow_succ, mul_comm, mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ofNat_ne_top, mul_one]

theorem shift (r : ℝ) : μ {y : X | sz y < 2 * r} ≤ 2 * μ {y : X | sz y < r} := by
  rw [μ_apply, μ_apply]
  calc ∑' n : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ n * ({y : X | sz y < 2 * r}).indicator 1 (pt n)
      ≤ ∑' n : ℕ, 2 * (((2 : ℝ≥0∞)⁻¹) ^ (n + 1) *
          ({y : X | sz y < r}).indicator 1 (pt (n + 1))) := by
        refine ENNReal.tsum_le_tsum (fun n => ?_)
        by_cases h : pt n ∈ {y : X | sz y < 2 * r}
        · have h' : a n < 2 * r := h
          have h2 : pt (n + 1) ∈ {y : X | sz y < r} := by
            show a (n + 1) < r
            have := a_succ_le n
            linarith
          rw [Set.indicator_of_mem h, Set.indicator_of_mem h2, ← mul_assoc, two_mul_w]
          simp
        · rw [Set.indicator_of_notMem h]; simp
    _ = 2 * ∑' n : ℕ, (((2 : ℝ≥0∞)⁻¹) ^ (n + 1) *
          ({y : X | sz y < r}).indicator 1 (pt (n + 1))) := ENNReal.tsum_mul_left
    _ ≤ 2 * ∑' n : ℕ, (((2 : ℝ≥0∞)⁻¹) ^ n * ({y : X | sz y < r}).indicator 1 (pt n)) := by
        exact mul_le_mul' le_rfl (ENNReal.tsum_comp_le_tsum_of_injective (add_left_injective 1)
          (fun n => ((2 : ℝ≥0∞)⁻¹) ^ n * ({y : X | sz y < r}).indicator 1 (pt n)))

theorem tail (S : Set X) (j : ℕ) (hS : ∀ n, pt n ∈ S → j ≤ n) :
    μ S ≤ 2 * ((2 : ℝ≥0∞)⁻¹) ^ j := by
  rw [μ_apply]
  have h1 : ∑' n : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ n * S.indicator 1 (pt n)
      ≤ ∑' n : ℕ, (if j ≤ n then ((2 : ℝ≥0∞)⁻¹) ^ n else 0) := by
    refine ENNReal.tsum_le_tsum (fun n => ?_)
    by_cases h : pt n ∈ S
    · simp [Set.indicator_of_mem h, hS n h]
    · simp [Set.indicator_of_notMem h]
  have h2 : ∑' n : ℕ, (if j ≤ n then ((2 : ℝ≥0∞)⁻¹) ^ n else 0)
      = ∑' m : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ (m + j) := by
    have := (add_left_injective j).tsum_eq
      (f := fun n : ℕ => if j ≤ n then ((2 : ℝ≥0∞)⁻¹) ^ n else 0) (by
        intro n hn
        have hjn : j ≤ n := by
          by_contra hc
          simp [hc] at hn
        exact ⟨n - j, Nat.sub_add_cancel hjn⟩)
    rw [← this]
    simp
  have h3 : ∑' m : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ (m + j) = 2 * ((2 : ℝ≥0∞)⁻¹) ^ j := by
    simp only [pow_add]
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric_two]
  rw [h2, h3] at h1
  exact h1

theorem doubling (x : X) (r : ℝ) : μ (Metric.ball x (2 * r)) ≤ 2 * μ (Metric.ball x r) := by
  rcases le_or_gt r 0 with hr | hr
  · rw [Metric.ball_eq_empty.2 (by linarith)]; simp
  · rcases lt_or_ge (sz x) r with h | h
    · rw [ball_big h, ball_big (by linarith : sz x < 2 * r)]
      exact shift r
    · rcases X_cases x with rfl | ⟨j, rfl⟩
      · rw [sz_top] at h; exact absurd h (not_le.2 hr)
      · rw [ball_small hr h]
        have hj : ((2 : ℝ≥0∞)⁻¹) ^ j ≤ μ {pt j} := le_μ (Set.mem_singleton _)
        rcases lt_or_ge (sz (pt j)) (2 * r) with h2 | h2
        · rw [ball_big h2]
          calc μ {y : X | sz y < 2 * r} ≤ 2 * ((2 : ℝ≥0∞)⁻¹) ^ j := by
                refine tail _ j (fun n hn => ?_)
                by_contra hc
                have hn' : a n < 2 * r := hn
                have h' : r ≤ a j := h
                have := two_a_le (not_le.1 hc)
                linarith
            _ ≤ 2 * μ {pt j} := by gcongr
        · rw [ball_small (by linarith) h2]
          calc μ {pt j} = 1 * μ {pt j} := (one_mul _).symm
            _ ≤ 2 * μ {pt j} := by gcongr; norm_num

theorem ball_pos (x : X) (r : ℝ) (hr : 0 < r) : 0 < μ (Metric.ball x r) := by
  have hex : ∃ n, pt n ∈ Metric.ball x r := by
    rcases X_cases x with rfl | ⟨j, rfl⟩
    · obtain ⟨n, hn⟩ := exists_a_lt r hr
      refine ⟨n, ?_⟩
      rw [ball_big (show sz top < r from hr)]
      exact hn
    · exact ⟨j, Metric.mem_ball_self hr⟩
  obtain ⟨n, hn⟩ := hex
  exact lt_of_lt_of_le (ENNReal.pow_pos (ENNReal.inv_pos.2 ofNat_ne_top) n) (le_μ hn)

theorem compact_univ' : IsCompact (Set.univ : Set X) := by
  have ht : Filter.Tendsto pt Filter.atTop (nhds top) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_a_lt ε hε
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_def, if_neg (pt_ne_top n)]
    exact max_lt (lt_of_le_of_lt (a_anti hn) hN) hε
  have e : (Set.univ : Set X) = insert top (Set.range pt) := by
    ext x
    rcases X_cases x with rfl | ⟨n, rfl⟩ <;> simp
  rw [e]
  exact ht.isCompact_insert_range

theorem lint (f : X → ℝ≥0∞) : ∫⁻ x, f x ∂μ = ∑' n : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ n * f (pt n) := by
  rw [μ, lintegral_sum_measure]
  simp [lintegral_smul_measure, lintegral_dirac]

theorem energy : ∫⁻ x in (Set.univ : Set X), ∫⁻ y in (Set.univ : Set X),
    ENNReal.ofReal (Real.log (dist x y) ^ 2) ∂μ ∂μ = ⊤ := by
  simp only [Measure.restrict_univ]
  rw [lint, eq_top_iff]
  calc (⊤ : ℝ≥0∞) = ∑' _ : ℕ, (2 : ℝ≥0∞)⁻¹ :=
        (ENNReal.tsum_const_eq_top_of_ne_zero (by simp)).symm
    _ ≤ ∑' m : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ m *
          ∫⁻ y, ENNReal.ofReal (Real.log (dist (pt m) y) ^ 2) ∂μ := by
        refine ENNReal.tsum_le_tsum (fun m => ?_)
        rw [lint]
        have hd : dist (pt m) (pt (m + 1)) = a m := by
          rw [dist_def, if_neg (fun h => by have := pt_inj h; omega)]
          exact max_eq_left (a_anti (Nat.le_succ m))
        have hl : Real.log (a m) = -(2 : ℝ) ^ m := Real.log_exp _
        have hsq : (-(2 : ℝ) ^ m) ^ 2 = ((2 : ℝ) ^ m) ^ 2 := by ring
        have hw : ((2 : ℝ≥0∞)⁻¹) ^ m * 2 ^ m = 1 := by
          rw [← mul_pow, ENNReal.inv_mul_cancel two_ne_zero ofNat_ne_top, one_pow]
        calc (2 : ℝ≥0∞)⁻¹
            = ((2 : ℝ≥0∞)⁻¹) ^ m * (((2 : ℝ≥0∞)⁻¹) ^ (m + 1) *
                ENNReal.ofReal (Real.log (dist (pt m) (pt (m + 1))) ^ 2)) := by
              rw [hd, hl, hsq, ENNReal.ofReal_pow (by positivity),
                ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
              calc (2 : ℝ≥0∞)⁻¹
                  = (((2 : ℝ≥0∞)⁻¹) ^ m * 2 ^ m) * (((2 : ℝ≥0∞)⁻¹) ^ m * 2 ^ m) * 2⁻¹ := by
                    rw [hw]; simp
                _ = _ := by ring
          _ ≤ _ := by
              gcongr
              exact ENNReal.le_tsum (f := fun n : ℕ => ((2 : ℝ≥0∞)⁻¹) ^ n *
                ENNReal.ofReal (Real.log (dist (pt m) (pt n)) ^ 2)) (m + 1)

end OMA.MO309455

open OMA.MO309455 in
theorem OMA.solution : type_of% @OMA.S_mo_309455.main := by
  refine ⟨X, inferInstance, inferInstance, inferInstance, μ, ?_, ⟨2, ?_⟩, Set.univ, ?_, energy⟩
  · intro x r hr
    exact ⟨ball_pos x r hr, lt_of_le_of_lt (μ_le_two _) (by simp)⟩
  · intro x r
    simpa using doubling x r
  · rw [closure_univ]
    exact compact_univ'
