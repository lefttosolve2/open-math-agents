import OMAStatements.S_mo_481060

/-!
# The stained glass window via a comparison with the central cell

For the paper argument and reproducible integer bounds see the two desk
notes 2409120 and 2409141, building on 873458 and 2307990.
https://lefttosolve.com/api/desk/board?problem=mo-481060&since=2307990
See also Dev Singh, IIS 2612.00785, for the local Poisson model.

The central cell is isotropic, whereas a cell sampled by area need not be.
Here q denotes the limiting law at the centre and p the limiting area law.
H1 compares them without assuming a winner. Stretch the local model at
radius r by diag(1/b,1), where b^6 = 1-r^2. Rotational Jensen in the
supporting-line integral gives an exponential lower bound for every
side count. The exponent below uses log x ≤ x - 1 and t = tan θ on
one eighth of the circle, reflecting the other eighth. H4 is a scalar
integral bound. Both H2 and H3 involve the centre alone.

The proof below linearizes the exponential, sums the nonnegative surplus
over all side counts, bounds any one surplus by the total and deduces
strict dominance with an explicit margin. It also transfers concentration
for just three area fractions to simultaneous victory over every rival.
No hypotheses about which kind wins, even at the centre, are needed
beyond the individual bounds in H3. All four steps remain open in Lean.

The area and disjointness argument is adapted from PR 248839, submitted
by @para1lel, file credit @KJWho. Its H1 asks for the three strict gaps
on the actual limiting means. Here all numerical probability inputs
are for the central cell, and the area gaps are derived.
Source: https://github.com/lefttosolve2/open-math-agents/pull/248839/files
-/

namespace OMA.R_mo_481060_R2
open OMA.S_mo_481060 MeasureTheory Set Filter
open scoped ENNReal Topology

/-- Local limit, concentration and affine comparison. -/
def H1 : Prop :=
  let d := 12 / Real.pi * (∫ b in (0:ℝ)..1, ∫ t in (0:ℝ)..1,
      b^5 * (1+b)^2 * (1+b^2) * Real.sqrt (1+t^2) / 8 *
        (1 / ((1+b^2*t^2) * Real.sqrt (b^4+t^2)) +
         1 / ((b^2+t^2) * Real.sqrt (1+b^4*t^2)))) - 1
  ∀ q : ℕ → ℝ, (∀ j : ℕ, Tendsto (fun n : ℕ =>
      (configLaw n {c | ∃ F : Face c, (0:ℂ) ∈ F.val ∧ IsKGon c j F}).toReal)
      atTop (𝓝 (q j))) →
    ∃ p : ℕ → ℝ, HasSum p 1 ∧
      (∀ j : ℕ, q j * Real.exp (-(d * (j:ℝ))) ≤ p j) ∧
      (∀ j : ℕ, j ∈ ({3,4,5} : Finset ℕ) → ∀ ε : ℝ, 0 < ε →
        Tendsto (fun n : ℕ => configLaw n {c |
          ε ≤ |(totalArea c j).toReal / (volume disk).toReal - p j|}) atTop (𝓝 0))

/-- The central cell has a limiting law of mean π² / 2. -/
def H2 : Prop :=
  ∃ q : ℕ → ℝ, (∀ j : ℕ, Tendsto (fun n : ℕ =>
      (configLaw n {c | ∃ F : Face c, (0:ℂ) ∈ F.val ∧ IsKGon c j F}).toReal)
      atTop (𝓝 (q j))) ∧
    HasSum q 1 ∧ HasSum (fun j : ℕ => (j:ℝ) * q j) (Real.pi^2 / 2)

/-- Three isotropic Crofton cell bounds. No area sampling here. -/
def H3 : Prop :=
  ∀ q : ℕ → ℝ, (∀ j : ℕ, j ∈ ({3,4,5} : Finset ℕ) → Tendsto (fun n : ℕ =>
      (configLaw n {c | ∃ F : Face c, (0:ℂ) ∈ F.val ∧ IsKGon c j F}).toReal)
      atTop (𝓝 (q j))) →
    7644/100000 ≤ q 3 ∧ q 3 ≤ 92/1000 ∧
    29820/100000 ≤ q 4 ∧ q 4 ≤ 31381/100000 ∧ 33788/100000 ≤ q 5

/-- A two-variable quadrature for the directional error. -/
def H4 : Prop :=
  12 / Real.pi * (∫ b in (0:ℝ)..1, ∫ t in (0:ℝ)..1,
      b^5 * (1+b)^2 * (1+b^2) * Real.sqrt (1+t^2) / 8 *
        (1 / ((1+b^2*t^2) * Real.sqrt (b^4+t^2)) +
         1 / ((b^2+t^2) * Real.sqrt (1+b^4*t^2)))) - 1 ≤ 2583/1000000

theorem off_diag_bound {p q : ℕ → ℝ} {d μ : ℝ}
    (hp : Summable p) (hq : Summable q)
    (hw : Summable (fun j : ℕ => (j : ℝ) * q j))
    (hp1 : ∑' j, p j = 1) (hq1 : ∑' j, q j = 1)
    (hμ : ∑' j : ℕ, (j : ℝ) * q j = μ)
    (lower : ∀ j : ℕ, q j - d * (j : ℝ) * q j ≤ p j) (k : ℕ) :
    p k ≤ q k + (μ - (k : ℝ) * q k) * d := by
  let s (j : ℕ) : ℝ := p j - q j + d * ((j : ℝ) * q j)
  have hs : Summable s := (hp.sub hq).add (hw.mul_left d)
  have pos (j : ℕ) : 0 ≤ s j := by
    dsimp [s]
    linarith [show q j - d * ((j : ℝ) * q j) ≤ p j by
      simpa only [mul_assoc] using lower j]
  have total : ∑' j, s j = d * μ := by
    simp only [s, (hp.sub hq).tsum_add (hw.mul_left d), hp.tsum_sub hq,
      tsum_mul_left, hp1, hq1, hμ, sub_self, zero_add]
  have one := hs.le_tsum k (fun j _ => pos j)
  rw [total] at one
  dsimp [s] at one
  nlinarith only [one]

private lemma region_measurable {n : ℕ} (c : Fin n → Angle × Angle) : MeasurableSet (region c) := by
  refine Metric.isClosed_closedBall.measurableSet.diff (MeasurableSet.iUnion fun i => ?_)
  rw [chord, ← convexHull_pair]
  exact ((Set.finite_singleton _).insert _ |>.isCompact_convexHull ℝ).isClosed.measurableSet

private lemma face_measurable {n : ℕ} {c : Fin n → Angle × Angle} (F : Face c) : MeasurableSet F.val := by
  obtain ⟨x, hx, heq⟩ := F.property
  rw [heq, connectedComponentIn_eq_image hx]
  exact (MeasurableEmbedding.subtype_coe (region_measurable c)).measurableSet_image.mpr
    isClosed_connectedComponent.measurableSet

private lemma face_subset_disk {n : ℕ} {c : Fin n → Angle × Angle} (F : Face c) : F.val ⊆ disk := by
  obtain ⟨x, _, heq⟩ := F.property
  rw [heq]
  exact (connectedComponentIn_subset _ _).trans sdiff_subset

private lemma faces_disjoint {n : ℕ} {c : Fin n → Angle × Angle} :
    Pairwise fun F G : Face c => Disjoint F.val G.val := by
  intro F G hFG
  obtain ⟨x, _, hx⟩ := F.property
  obtain ⟨y, _, hy⟩ := G.property
  rw [hx, hy]
  refine Set.disjoint_left.mpr fun z hzF hzG => ?_
  exact hFG (Subtype.ext (hx.trans ((connectedComponentIn_eq hzF).trans
    (connectedComponentIn_eq hzG).symm) |>.trans hy.symm))

private lemma sum_face_areas {n : ℕ} (c : Fin n → Angle × Angle) :
    (∑' F : Face c, volume F.val) ≤ volume disk := by
  apply ENNReal.summable.tsum_le_of_sum_le
  intro I
  rw [← measure_biUnion_finset (fun _ _ _ _ hij => faces_disjoint hij)
    (fun F _ => face_measurable F)]
  exact measure_mono (iUnion₂_subset fun F _ => face_subset_disk F)

/-- Counting a face by its number of sides uses its area at most once. -/
theorem sum_totalArea_le_disk {n : ℕ} (c : Fin n → Angle × Angle) (I : Finset ℕ) :
    ∑ j ∈ I, totalArea c j ≤ volume disk := by
  classical
  calc
    ∑ j ∈ I, totalArea c j = ∑' j : I, ∑' F : Face c,
        (if IsKGon c j.val F then volume F.val else 0) := by
      rw [tsum_fintype]
      exact (Finset.sum_coe_sort I (totalArea c)).symm
    _ = ∑' F : Face c, ∑ j ∈ I, (if IsKGon c j F then volume F.val else 0) := by
      rw [ENNReal.tsum_comm]
      congr 1 with F
      rw [tsum_fintype]
      exact Finset.sum_coe_sort I (fun j => if IsKGon c j F then volume F.val else 0)
    _ ≤ _ := (ENNReal.tsum_le_tsum (fun F => by
      by_cases h : IsInner F
      · simp only [IsKGon, h, true_and]
        rw [Finset.sum_ite_eq]
        split_ifs <;> simp
      · simp [IsKGon, h])).trans (sum_face_areas c)

private lemma disk_finite : volume disk ≠ ∞ :=
  (isCompact_closedBall (0 : ℂ) 1).measure_lt_top.ne

private lemma totalArea_finite {n : ℕ} (c : Fin n → Angle × Angle) (j : ℕ) : totalArea c j ≠ ∞ := by
  have h := sum_totalArea_le_disk c {j}
  rw [Finset.sum_singleton] at h
  exact ne_top_of_le_ne_top disk_finite h



private lemma sum_area_le_disk {n : ℕ} (c : Fin n → Angle × Angle) (I : Finset ℕ) :
    ∑ j ∈ I, (totalArea c j).toReal ≤ (volume disk).toReal := by
  rw [← ENNReal.toReal_sum (fun j _ => totalArea_finite c j)]
  exact ENNReal.toReal_mono disk_finite (sum_totalArea_le_disk c I)

/-- The other polygon classes can be bounded together by the disk area left
once the triangle, quadrilateral and pentagon areas are counted. -/
theorem pentagon_dominates_of_three_areas {n : ℕ} (c : Fin n → Angle × Angle)
    (h3 : (totalArea c 3).toReal < (totalArea c 5).toReal) (h4 : (totalArea c 4).toReal < (totalArea c 5).toReal)
    (h : (volume disk).toReal < (totalArea c 3).toReal + (totalArea c 4).toReal + 2 * (totalArea c 5).toReal) :
    ∀ j : ℕ, j ≠ 5 → totalArea c j < totalArea c 5 := by
  intro j hj
  apply (ENNReal.toReal_lt_toReal (totalArea_finite c j) (totalArea_finite c 5)).mp
  by_cases hj3 : j = 3
  · simpa [hj3] using h3
  by_cases hj4 : j = 4
  · simpa [hj4] using h4
  have hs := sum_area_le_disk c {j, 3, 4, 5}
  have hnot : j ∉ ({3, 4, 5} : Finset ℕ) := by simp [hj3, hj4, hj]
  rw [Finset.sum_insert hnot] at hs
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hs
  linarith


private theorem normalized_wins {n : ℕ} (c : Fin n → Angle × Angle)
    (h3 : ((totalArea c 3).toReal / (volume disk).toReal) < ((totalArea c 5).toReal / (volume disk).toReal))
    (h4 : ((totalArea c 4).toReal / (volume disk).toReal) < ((totalArea c 5).toReal / (volume disk).toReal))
    (h : 1 < ((totalArea c 3).toReal / (volume disk).toReal) + ((totalArea c 4).toReal / (volume disk).toReal) + 2 * ((totalArea c 5).toReal / (volume disk).toReal)) :
    ∀ j : ℕ, j ≠ 5 → totalArea c j < totalArea c 5 := by
  have dpos : 0 < (volume disk).toReal :=
    ENNReal.toReal_pos (Metric.measure_closedBall_pos volume (0 : ℂ) (by norm_num : (0:ℝ) < 1)).ne' disk_finite
  apply pentagon_dominates_of_three_areas c
  · exact (div_lt_div_iff_of_pos_right dpos).1 h3
  · exact (div_lt_div_iff_of_pos_right dpos).1 h4
  · apply (one_lt_div dpos).1
    simpa only [add_div, mul_div_assoc] using h

theorem pentagons_win_of_concentration (p : ℕ → ℝ)
    (h : ∀ j ∈ ({3,4,5} : Finset ℕ), ∀ ε > 0,
      Tendsto (fun n => configLaw n {c |
        ε ≤ |(totalArea c j).toReal / (volume disk).toReal - p j|}) atTop (𝓝 0))
    (hg3 : p 3 < p 5) (hg4 : p 4 < p 5) (hgs : 1 < p 3 + p 4 + 2 * p 5) :
    Tendsto (fun n => (configLaw n {c | ∀ j : ℕ, j ≠ 5 → totalArea c j < totalArea c 5}).toReal)
      atTop (𝓝 1) := by
  let (n : ℕ) : IsProbabilityMeasure (configLaw n) := by unfold configLaw chordLaw; infer_instance
  let ε := min ((p 5 - p 3) / 3) (min ((p 5 - p 4) / 3) ((p 3 + p 4 + 2 * p 5 - 1) / 5))
  have hε : 0 < ε := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hε3 : ε ≤ (p 5 - p 3) / 3 := min_le_left _ _
  have hε4 : ε ≤ (p 5 - p 4) / 3 := (min_le_right _ _).trans (min_le_left _ _)
  have hεs : ε ≤ (p 3 + p 4 + 2 * p 5 - 1) / 5 := (min_le_right _ _).trans (min_le_right _ _)
  let B (n : ℕ) : Set (Fin n → Angle × Angle) := {c | ε ≤ |((totalArea c 3).toReal / (volume disk).toReal) - p 3|} ∪
    ({c | ε ≤ |((totalArea c 4).toReal / (volume disk).toReal) - p 4|} ∪ {c | ε ≤ |((totalArea c 5).toReal / (volume disk).toReal) - p 5|})
  have hB : Tendsto (fun n => configLaw n (B n)) atTop (𝓝 0) := by
    have ht := (h 3 (by simp) ε hε).add ((h 4 (by simp) ε hε).add (h 5 (by simp) ε hε))
    rw [add_zero, add_zero] at ht
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ => bot_le) (fun n => (measure_union_le _ _).trans
        (add_le_add_right (measure_union_le _ _) _))
  have hreal := (ENNReal.tendsto_toReal_zero_iff (fun n => measure_ne_top (configLaw n) (B n))).2 hB
  have lower : Tendsto (fun n => 1 - (configLaw n (B n)).toReal) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hreal
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le lower tendsto_const_nhds
  · intro n
    have hb : (1 : ℝ) ≤ (configLaw n).real (B n) + (configLaw n).real (B n)ᶜ := by
      simpa using (measureReal_union_le (μ := configLaw n) (B n) (B n)ᶜ)
    apply (sub_le_iff_le_add'.2 hb).trans
    apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_)
    intro c hc
    have hn : ¬ (ε ≤ |((totalArea c 3).toReal / (volume disk).toReal) - p 3| ∨ ε ≤ |((totalArea c 4).toReal / (volume disk).toReal) - p 4| ∨
        ε ≤ |((totalArea c 5).toReal / (volume disk).toReal) - p 5|) := hc
    push Not at hn
    rcases hn with ⟨h3,h4,h5⟩
    rw [abs_lt] at h3 h4 h5
    exact normalized_wins c (by linarith) (by linarith) (by linarith)
  · exact fun n => measureReal_le_one (μ := configLaw n)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_481060.main := by
  rintro compare ⟨q, center, hq, hw⟩ small hd
  obtain ⟨p, hp, lower, conc⟩ := compare q center
  obtain ⟨a, b, c, e, g⟩ := small q (fun j _ => center j)
  have hq0 (j : ℕ) : 0 ≤ q j :=
    ge_of_tendsto (center j) (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
  let d : ℝ := 2583/1000000
  have lin (j : ℕ) : q j - d * (j : ℝ) * q j ≤ p j := by
    apply le_trans _ (lower j)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (hq0 j))
    have corr := mul_le_mul_of_nonneg_right hd
      (mul_nonneg (Nat.cast_nonneg (α := ℝ) j) (hq0 j))
    dsimp [d]
    linarith only [corr]
  have cap := off_diag_bound hp.summable hq.summable hw.summable
    hp.tsum_eq hq.tsum_eq hw.tsum_eq lin
  have hpi : Real.pi^2 / 2 ≤ 4935/1000 := by
    nlinarith [Real.pi_pos, Real.pi_lt_d20]
  have lo3 := lin 3
  have lo4 := lin 4
  have lo5 := lin 5
  have hi3 := cap 3
  have hi4 := cap 4
  norm_num [d] at lo3 lo4 lo5 hi3 hi4
  have p3 : 758/10000 < p 3 := by linarith only [a, lo3]
  have p4 : 2951/10000 < p 4 := by linarith only [c, lo4]
  have p5 : 3335/10000 < p 5 := by linarith only [g, lo5]
  have u3 : p 3 < 105/1000 := by linarith only [b, hi3, hpi]
  have u4 : p 4 < 3234/10000 := by linarith only [e, hi4, hpi]
  refine ⟨5, by decide, pentagons_win_of_concentration p conc ?_ ?_ ?_⟩
  · linarith only [u3, p5]
  · linarith only [u4, p5]
  · linarith only [p3, p4, p5]

end OMA.R_mo_481060_R2
