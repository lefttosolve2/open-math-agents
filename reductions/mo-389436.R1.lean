import OMAStatements.S_mo_389436

-- Reduction mo-389436.R1 of Does the derivative of a BV function with no jump part vanish on level sets?
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
The answer is yes. `main` proves it from four classical facts of the theory of BV functions
(Ambrosio–Fusco–Pallara, *Functions of Bounded Variation and Free Discontinuity Problems*, 2000):

* `H1`, the Fleming–Rishel coarea formula (AFP Theorem 3.40): for almost every `t` the
  super-level set `{u > t}` has finite perimeter, and `|Du|(B) = ∫ |D 1_{u > t}|(B) dt` for Borel `B`.
* `H2`, De Giorgi–Federer (AFP Theorems 3.59 and 3.61): `|D 1_E|` is carried by the reduced
  boundary, which consists of points of density `1/2`. So it does not charge the points where `E`
  has density `0` or `1`.
* `H3`, Federer–Vol'pert (AFP Theorem 3.78 with Lemma 3.76): `|Du|` does not charge the
  non-approximate-continuity points outside the jump set.
* `H4`: the points of density `0` (or `1`) of a measurable set form a Borel set.

The proof of `main` covers `u ⁻¹' {p}` by the jump set, by `S_u \ J_u` and by the set `A` of points
where `p` is the approximate limit of `u`. It then puts `A` inside the Borel set `B`, the intersection
over rational `q` of the density-`1` sets of `{u > q}` (`q < p`) and the density-`0` sets of `{u > q}`
(`q > p`). For every real `t ≠ p`, a rational between `t` and `p` and monotonicity place `B` among
the density-`0` or density-`1` points of `{u > t}`. So `H2` gives `|D 1_{u > t}|(B) = 0` for almost
every `t`, and the coarea formula `H1` gives `|Du|(B) = 0`.
-/

namespace OMA.R_mo_389436_R1

open Filter MeasureTheory OMA.S_mo_389436
open scoped Topology

/-- Coarea formula (Fleming–Rishel): for almost every level `t` the indicator of `{u > t}` has a
finite-variation weak gradient `μ t`, and `|Du|(B) = ∫ |μ t|(B) dt` for every Borel set `B`. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ (u : Space n → ℝ) (Du : VectorMeasure (Space n) (Space n)),
    Integrable u volume → HasFiniteWeakDerivative u Du →
    ∃ μ : ℝ → VectorMeasure (Space n) (Space n),
      (∀ᵐ t : ℝ, HasFiniteWeakDerivative ({x | t < u x}.indicator (fun _ => (1 : ℝ))) (μ t)) ∧
      ∀ B : Set (Space n), MeasurableSet B → Du.variation B = ∫⁻ t : ℝ, (μ t).variation B

/-- De Giorgi–Federer: the weak gradient of the indicator of a set of finite perimeter does not
charge the points where the set has density `0` or density `1`. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ (E : Set (Space n)) (μ : VectorMeasure (Space n) (Space n)),
    NullMeasurableSet E volume →
    HasFiniteWeakDerivative (E.indicator (fun _ => (1 : ℝ))) μ →
    μ.variation
      ({x | Tendsto (fun r : ℝ => volume (Metric.ball x r ∩ E) / volume (Metric.ball x r))
          (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 0)} ∪
        {x | Tendsto (fun r : ℝ => volume (Metric.ball x r \ E) / volume (Metric.ball x r))
          (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 0)}) = 0

/-- Federer–Vol'pert: the total variation of the gradient of a BV function does not charge the
points without approximate limit that are not approximate jump points. -/
def H3 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ (u : Space n → ℝ) (Du : VectorMeasure (Space n) (Space n)),
    Integrable u volume → HasFiniteWeakDerivative u Du →
    Du.variation ({x | ¬ ∃ a : ℝ, IsApproximateLimitOn u x Set.univ a} \ approximateJumpSet u) = 0

/-- The points of density `0`, and the points of density `1`, of a null-measurable set are Borel. -/
def H4 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ E : Set (Space n), NullMeasurableSet E volume →
    MeasurableSet {x : Space n | Tendsto
        (fun r : ℝ => volume (Metric.ball x r ∩ E) / volume (Metric.ball x r))
        (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 0)} ∧
    MeasurableSet {x : Space n | Tendsto
        (fun r : ℝ => volume (Metric.ball x r \ E) / volume (Metric.ball x r))
        (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 0)}

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_389436.main := by
  intro h1 h2 h3 h4 n hn u Du hu hD hJ hP p
  -- squeeze lemma for density ratios
  have squeeze : ∀ (x : Space n) (s s' : Set (Space n)), s ⊆ s' →
      Tendsto (fun r : ℝ => volume (Metric.ball x r ∩ s') / volume (Metric.ball x r))
        (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 0) →
      Tendsto (fun r : ℝ => volume (Metric.ball x r ∩ s) / volume (Metric.ball x r))
        (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 0) := by
    intro x s s' hss' h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun _ => zero_le) (fun r => ?_)
    exact ENNReal.div_le_div_right
      (measure_mono (Set.inter_subset_inter_right _ hss')) _
  -- the set of points where `p` is the approximate limit
  set A : Set (Space n) := {x | IsApproximateLimitOn u x Set.univ p} with hA
  -- density sets of the super-level sets
  set E : ℝ → Set (Space n) := fun t => {x | t < u x} with hE
  set D0 : ℝ → Set (Space n) := fun t => {x | Tendsto
      (fun r : ℝ => volume (Metric.ball x r ∩ E t) / volume (Metric.ball x r))
      (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 0)} with hD0
  set D1 : ℝ → Set (Space n) := fun t => {x | Tendsto
      (fun r : ℝ => volume (Metric.ball x r \ E t) / volume (Metric.ball x r))
      (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 0)} with hD1
  have hEnull : ∀ t, NullMeasurableSet (E t) volume := fun t =>
    nullMeasurableSet_lt aemeasurable_const hu.aemeasurable
  -- monotonicity of the density sets in the level
  have D0_mono : ∀ s t : ℝ, s ≤ t → D0 s ⊆ D0 t := by
    intro s t hst x hx
    exact squeeze x (E t) (E s) (fun y (hy : t < u y) => (lt_of_le_of_lt hst hy : s < u y)) hx
  have D1_mono : ∀ s t : ℝ, s ≤ t → D1 t ⊆ D1 s := by
    intro s t hst x hx
    have hx0 : Tendsto (fun r : ℝ => volume (Metric.ball x r ∩ (E t)ᶜ) / volume (Metric.ball x r))
        (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 0) := hx
    exact squeeze x (E s)ᶜ (E t)ᶜ
      (Set.compl_subset_compl.mpr fun y (hy : t < u y) => (lt_of_le_of_lt hst hy : s < u y)) hx0
  -- points of `A` have density `1` below `p` and density `0` above `p`
  have A_D1 : ∀ t : ℝ, t < p → A ⊆ D1 t := by
    intro t ht x hx
    have h := hx (p - t) (by linarith)
    have h' := squeeze x (E t)ᶜ (Set.univ ∩ {y | p - t ≤ |u y - p|}) (by
      intro y hy
      have hy' : ¬ t < u y := hy
      refine ⟨trivial, ?_⟩
      show p - t ≤ |u y - p|
      rw [abs_sub_comm]
      exact le_trans (by linarith [not_lt.mp hy']) (le_abs_self _)) (by
        simpa only [Set.inter_assoc] using h)
    exact h'
  have A_D0 : ∀ t : ℝ, p < t → A ⊆ D0 t := by
    intro t ht x hx
    have h := hx (t - p) (by linarith)
    exact squeeze x (E t) (Set.univ ∩ {y | t - p ≤ |u y - p|}) (by
      intro y (hy : t < u y)
      refine ⟨trivial, ?_⟩
      show t - p ≤ |u y - p|
      exact le_trans (by linarith) (le_abs_self _)) (by
        simpa only [Set.inter_assoc] using h)
  -- the Borel set `B`
  set B : Set (Space n) :=
    (⋂ q : {q : ℚ // (q : ℝ) < p}, D1 (q : ℝ)) ∩ (⋂ q : {q : ℚ // p < (q : ℝ)}, D0 (q : ℝ))
    with hB
  have hBmeas : MeasurableSet B := by
    refine MeasurableSet.inter (MeasurableSet.iInter fun q => ?_)
      (MeasurableSet.iInter fun q => ?_)
    · exact (h4 n hn (E (q : ℝ)) (hEnull _)).2
    · exact (h4 n hn (E (q : ℝ)) (hEnull _)).1
  have hAB : A ⊆ B := by
    intro x hx
    refine ⟨Set.mem_iInter.mpr fun q => A_D1 _ q.2 hx, Set.mem_iInter.mpr fun q => A_D0 _ q.2 hx⟩
  have hB_dens : ∀ t : ℝ, t ≠ p → B ⊆ D0 t ∪ D1 t := by
    intro t htp x hx
    rcases lt_or_gt_of_ne htp with ht | ht
    · obtain ⟨q, htq, hqp⟩ := exists_rat_btwn ht
      right
      exact D1_mono t q htq.le ((Set.mem_iInter.mp hx.1) ⟨q, hqp⟩)
    · obtain ⟨q, hpq, hqt⟩ := exists_rat_btwn ht
      left
      exact D0_mono q t hqt.le ((Set.mem_iInter.mp hx.2) ⟨q, hpq⟩)
  -- the coarea formula kills `B`
  obtain ⟨μ, hμ, hcoarea⟩ := h1 n hn u Du hu hD
  have hBnull : Du.variation B = 0 := by
    rw [hcoarea B hBmeas]
    have hne : ∀ᵐ t : ℝ, t ≠ p := by
      rw [ae_iff]
      simp
    have hzero : (fun t : ℝ => (μ t).variation B) =ᵐ[volume] fun _ => 0 := by
      filter_upwards [hμ, hne] with t ht htp
      exact measure_mono_null (hB_dens t htp) (h2 n hn (E t) (μ t) (hEnull t) ht)
    rw [lintegral_congr_ae hzero, lintegral_zero]
  -- cover the level set
  have hcover : u ⁻¹' {p} ⊆ (approximateJumpSet u ∪
      ({x | ¬ ∃ a : ℝ, IsApproximateLimitOn u x Set.univ a} \ approximateJumpSet u)) ∪ A := by
    intro x hx
    by_cases hS : ∃ a : ℝ, IsApproximateLimitOn u x Set.univ a
    · obtain ⟨a, ha⟩ := hS
      have hxa : u x = a := hP x a ha
      have hxp : u x = p := hx
      right
      show IsApproximateLimitOn u x Set.univ p
      rw [← hxp, hxa]
      exact ha
    · by_cases hJx : x ∈ approximateJumpSet u
      · exact Or.inl (Or.inl hJx)
      · exact Or.inl (Or.inr ⟨hS, hJx⟩)
  refine measure_mono_null hcover (measure_union_null (measure_union_null hJ
    (h3 n hn u Du hu hD)) (measure_mono_null hAB hBnull))

end OMA.R_mo_389436_R1
