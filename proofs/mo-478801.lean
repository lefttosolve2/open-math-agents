import OMAStatements.S_mo_478801
open OMA.S_mo_478801
open scoped BigOperators

lemma haar_zero_limit (g : SchwartzMap ℝ ℝ) :
    Filter.Tendsto (fun n : ℕ => (2 : ℝ)^n *
      ((∫ x in (0 : ℝ)..(1 / 2 : ℝ)^n, g x) -
       (∫ x in -(1 / 2 : ℝ)^n..(0 : ℝ), g x)))
      Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hclose⟩ :=
    Metric.continuousAt_iff.mp g.continuous.continuousAt (ε / 4) (by positivity)
  have hr : Filter.Tendsto (fun n : ℕ => (1 / 2 : ℝ)^n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  filter_upwards [Metric.tendsto_nhds.mp hr δ hδ] with n hn
  let r : ℝ := (1 / 2 : ℝ)^n
  have hrpos : 0 < r := by positivity
  have hrδ : r < δ := by simpa [r, Real.dist_eq, abs_of_nonneg (le_of_lt hrpos)] using hn
  have hscale : (2 : ℝ)^n * r = 1 := by rw [← mul_pow]; norm_num
  have hb (x : ℝ) (hx : x ∈ Set.Icc (-r) r) : ‖g x - g 0‖ ≤ ε / 4 := by
    have hd : dist x 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_lt]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    exact le_of_lt (by simpa [Real.dist_eq] using hclose hd)
  have hp : ‖∫ x in (0 : ℝ)..r, (g x - g 0)‖ ≤ r * (ε / 4) := by
    have hh : ‖∫ x in (0 : ℝ)..r, (g x - g 0)‖ ≤ (ε / 4) * |r - 0| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro x hx
      rw [Set.uIoc_of_le (le_of_lt hrpos)] at hx
      exact hb x ⟨by linarith [hx.1], hx.2⟩
    simpa [abs_of_pos hrpos, mul_comm] using hh
  have hm : ‖∫ x in -r..(0 : ℝ), (g x - g 0)‖ ≤ r * (ε / 4) := by
    have hneg : -r ≤ 0 := by linarith
    have hh : ‖∫ x in -r..(0 : ℝ), (g x - g 0)‖ ≤ (ε / 4) * |(0 : ℝ) - -r| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro x hx
      rw [Set.uIoc_of_le hneg] at hx
      exact hb x ⟨hx.1.le, by linarith [hx.2]⟩
    simpa [abs_of_pos hrpos, mul_comm] using hh
  have heq :
      (∫ x in (0 : ℝ)..r, g x) - (∫ x in -r..(0 : ℝ), g x) =
        (∫ x in (0 : ℝ)..r, (g x - g 0)) - (∫ x in -r..(0 : ℝ), (g x - g 0)) := by
    rw [intervalIntegral.integral_sub (g.continuous.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _),
      intervalIntegral.integral_sub (g.continuous.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _)]
    simp [intervalIntegral.integral_const]
  change dist ((2 : ℝ)^n * ((∫ x in (0 : ℝ)..r, g x) - ∫ x in -r..(0 : ℝ), g x)) 0 < ε
  rw [dist_zero_right, heq, norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ (2 : ℝ)^n)]
  calc
    _ ≤ (2 : ℝ)^n * (‖∫ x in (0 : ℝ)..r, (g x - g 0)‖ +
      ‖∫ x in -r..(0 : ℝ), (g x - g 0)‖) :=
      mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
    _ ≤ (2 : ℝ)^n * (r * (ε / 4) + r * (ε / 4)) :=
      mul_le_mul_of_nonneg_left (add_le_add hp hm) (by positivity)
    _ = ε / 2 := by linear_combination (ε / 2) * hscale
    _ < ε := by linarith

lemma haar_zero_step (g : SchwartzMap ℝ ℝ) (n : ℕ) :
    (2 : ℝ)^n *
      ((∫ x in (0 : ℝ)..(1 / 2 : ℝ)^n, g x) -
       (∫ x in -(1 / 2 : ℝ)^n..(0 : ℝ), g x)) +
     ((2 : ℝ)^n / Real.sqrt ((2 : ℝ)^n)) * haar n 0 g +
     ((2 : ℝ)^n / Real.sqrt ((2 : ℝ)^n)) * haar n (-1) g =
    (2 : ℝ)^(n+1) *
      ((∫ x in (0 : ℝ)..(1 / 2 : ℝ)^(n+1), g x) -
       (∫ x in -(1 / 2 : ℝ)^(n+1)..(0 : ℝ), g x)) := by
  have hs : Real.sqrt ((2 : ℝ)^n) ≠ 0 := by positivity
  have hcancel : (2 : ℝ)^n / Real.sqrt ((2 : ℝ)^n) * Real.sqrt ((2 : ℝ)^n) =
      (2 : ℝ)^n := div_mul_cancel₀ _ hs
  rw [pow_succ (1 / 2 : ℝ) n, pow_succ (2 : ℝ) n]
  let r : ℝ := (1 / 2 : ℝ)^n
  have h0 : (∫ x in (0 : ℝ)..r * (1 / 2), g x) +
      (∫ x in r * (1 / 2)..r, g x) = ∫ x in (0 : ℝ)..r, g x :=
    intervalIntegral.integral_add_adjacent_intervals
    (g.continuous.intervalIntegrable 0 (r * (1/2)))
    (g.continuous.intervalIntegrable (r * (1/2)) r)
  have h1 : (∫ x in -r..-(r * (1 / 2)), g x) +
      (∫ x in -(r * (1 / 2))..(0 : ℝ), g x) = ∫ x in -r..(0 : ℝ), g x :=
    intervalIntegral.integral_add_adjacent_intervals
    (g.continuous.intervalIntegrable (-r) (-(r * (1/2))))
    (g.continuous.intervalIntegrable (-(r * (1/2))) 0)
  unfold haar
  simp only [Int.cast_zero, Int.cast_neg, Int.cast_one, zero_mul, zero_add, one_mul,
    neg_one_mul, neg_add_cancel, intervalIntegral.integral_same]
  change _ = (2 : ℝ)^n * 2 * ((∫ x in (0 : ℝ)..r * (1 / 2), g x) -
      (∫ x in -(r * (1 / 2))..(0 : ℝ), g x))
  rw [show (1 / 2 : ℝ) * (1 / 2 : ℝ)^n = r * (1 / 2) by ring,
      show (-1 + 1 / 2 : ℝ) * (1 / 2 : ℝ)^n = -(r * (1 / 2)) by dsimp [r]; ring]
  simp only [← mul_assoc, hcancel]
  rw [← h0, ← h1]
  ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_478801.main) := by
  intro h
  let a : ℤ →₀ ℝ := Finsupp.single 0 1 + Finsupp.single (-1) (-1)
  let c : ℕ → ℤ →₀ ℝ := fun n =>
    Finsupp.single 0 ((2 : ℝ)^n / Real.sqrt ((2 : ℝ)^n)) +
    Finsupp.single (-1) ((2 : ℝ)^n / Real.sqrt ((2 : ℝ)^n))
  have ha (g : SchwartzMap ℝ ℝ) :
      a.sum (fun k b => b * (∫ x in (k : ℝ)..(k : ℝ) + 1, g x)) =
        (∫ x in (0 : ℝ)..1, g x) - (∫ x in (-1 : ℝ)..0, g x) := by
    dsimp [a]
    rw [Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
    rw [Finsupp.sum_single_index (zero_mul _), Finsupp.sum_single_index (zero_mul _)]
    norm_num [sub_eq_add_neg]
  have hcn (g : SchwartzMap ℝ ℝ) (n : ℕ) :
      (c n).sum (fun k b => b * haar n k g) =
        ((2 : ℝ)^n / Real.sqrt ((2 : ℝ)^n)) * haar n 0 g +
        ((2 : ℝ)^n / Real.sqrt ((2 : ℝ)^n)) * haar n (-1) g := by
    dsimp [c]
    rw [Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
    simp [Finsupp.sum_single_index]
  have heval (g : SchwartzMap ℝ ℝ) (n : ℕ) :
      a.sum (fun k b => b * (∫ x in (k : ℝ)..(k : ℝ) + 1, g x)) +
        ∑ j ∈ Finset.range n, (c j).sum (fun k b => b * haar j k g) =
      (2 : ℝ)^n * ((∫ x in (0 : ℝ)..(1 / 2 : ℝ)^n, g x) -
        (∫ x in -(1 / 2 : ℝ)^n..(0 : ℝ), g x)) := by
    induction n with
    | zero => simp [ha]
    | succ n ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ih, hcn, ← add_assoc, haar_zero_step]
  have hh := (h a c (fun g => by simpa only [heval] using haar_zero_limit g)).1
  have hz := congrArg (fun f : ℤ →₀ ℝ => f 0) hh
  norm_num [a, Finsupp.single_apply] at hz
