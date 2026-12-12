import OMAReductions.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R7_H1_R1_H2_R1_H2_R1

/-! Combine a pointwise curvature lower bound and a slab volume lower bound
on disjoint dyadic annuli. -/

namespace OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R7_H1_R1_H2_R1_H2_R1_H2_R1

open Arxiv.«2607.27197» MeasureTheory Set
open scoped BigOperators

/-- On each sufficiently small annulus, curvature is bounded below by a
positive constant divided by the radius. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ (q : Fin n → ℝ) (a : Fin n → EuclideanSpace ℝ (Fin 3)),
    Function.Injective a → (∀ j, q j ≠ 0) → (∑ j, q j) ≠ 0 →
    (∀ x ∈ equilibria q a, HasNondegenerateHessianAt (potential q a) x) →
    Set.InjOn (potential q a) (equilibria q a) →
    let D (y : EuclideanSpace ℝ (Fin 3)) :=
      ENNReal.ofReal (∑ j : Fin 3, deriv (deriv (fun t : ℝ =>
        ‖fderiv ℝ (potential q a) (y + t • EuclideanSpace.single j (1 : ℝ))‖)) 0)
    ∀ x ∈ equilibria q a, ∃ k r₀ : ℝ, 0 < k ∧ 0 < r₀ ∧
      ∀ R : ℝ, 0 < R → R < r₀ →
        ∀ y ∈ Metric.ball x (2 * R) \ Metric.ball x R,
          ENNReal.ofReal (k / R) ≤ D y

/-- For levels sufficiently close to the critical value from the right, the
slab meets each sufficiently small annulus in volume proportional to the
radius times the slab width. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ (q : Fin n → ℝ) (a : Fin n → EuclideanSpace ℝ (Fin 3)),
    Function.Injective a → (∀ j, q j ≠ 0) → (∑ j, q j) ≠ 0 →
    (∀ x ∈ equilibria q a, HasNondegenerateHessianAt (potential q a) x) →
    Set.InjOn (potential q a) (equilibria q a) →
    ∀ x ∈ equilibria q a, ∃ e r₀ : ℝ, 0 < e ∧ 0 < r₀ ∧
      ∀ R : ℝ, 0 < R → R < r₀ → ∃ b : ℝ, potential q a x < b ∧
        ∀ u v : ℝ, potential q a x < u → u < v → v < b →
          ENNReal.ofReal (e * R * (v - u)) ≤
            volume ((Metric.ball x (2 * R) \ Metric.ball x R) ∩
              {y | u < potential q a y ∧ potential q a y ≤ v})

theorem main : H1 → H2 →
    OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R7_H1_R1_H2_R1_H2_R1.H2 := by
  classical
  intro hDensity hVolume n hn q a ha hq htotal hmorse hdistinct
  let D (y : EuclideanSpace ℝ (Fin 3)) :=
    ENNReal.ofReal (∑ j : Fin 3, deriv (deriv (fun t : ℝ =>
      ‖fderiv ℝ (potential q a) (y + t • EuclideanSpace.single j (1 : ℝ))‖)) 0)
  dsimp only
  intro x hx ρ hρ
  obtain ⟨k, rD, hk, hrD, hD⟩ := hDensity n hn q a ha hq htotal hmorse hdistinct x hx
  obtain ⟨e, rV, he, hrV, hV⟩ := hVolume n hn q a ha hq htotal hmorse hdistinct x hx
  refine ⟨k * e, mul_pos hk he, ?_⟩
  intro m
  let r := min ρ (min rD rV)
  have hr : 0 < r := lt_min hρ (lt_min hrD hrV)
  let R (j : Fin m) := r * (1 / 2 : ℝ) ^ (j.val + 1)
  have hR (j : Fin m) : 0 < R j := mul_pos hr (pow_pos (by norm_num) _)
  have hscale (j : Fin m) : 2 * R j = r * (1 / 2 : ℝ) ^ j.val := by
    dsimp [R]
    rw [pow_succ]
    ring
  have hlarge (j : Fin m) : 2 * R j ≤ r := by
    rw [hscale]
    exact mul_le_of_le_one_right hr.le (pow_le_one₀ (by norm_num) (by norm_num))
  have hRD (j : Fin m) : R j < rD :=
    (by linarith [hlarge j, hR j] : R j < r).trans_le
      ((min_le_right _ _).trans (min_le_left _ _))
  have hRV (j : Fin m) : R j < rV :=
    (by linarith [hlarge j, hR j] : R j < r).trans_le
      ((min_le_right _ _).trans (min_le_right _ _))
  let A (j : Fin m) := Metric.ball x (2 * R j) \ Metric.ball x (R j)
  have hAmeas (j : Fin m) : MeasurableSet (A j) := measurableSet_ball.diff measurableSet_ball
  have hAsub (j : Fin m) : A j ⊆ Metric.ball x ρ := by
    intro y hy
    exact hy.1.trans_le ((hlarge j).trans (min_le_left _ _))
  have hordered (i j : Fin m) (hij : i < j) : Disjoint (A i) (A j) := by
    have hp : 2 * R j ≤ R i := by
      rw [hscale]
      exact mul_le_mul_of_nonneg_left
        ((pow_le_pow_iff_right_of_lt_one₀ (by norm_num) (by norm_num)).2
          (show i.val + 1 ≤ j.val from hij)) hr.le
    exact Set.disjoint_left.mpr fun y hyi hyj => hyi.2 (hyj.1.trans_le hp)
  have hAdisj : Pairwise (fun i j => Disjoint (A i) (A j)) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hordered i j h
    · exact (hordered j i h).symm
  have hex (j : Fin m) := hV (R j) (hR j) (hRV j)
  choose b hb hslab using hex
  let c := potential q a x
  let bounds := insert (c + 1) (Finset.univ.image b)
  have hBounds : bounds.Nonempty := ⟨c + 1, Finset.mem_insert_self _ _⟩
  let B := bounds.min' hBounds
  have hB : c < B := by
    rcases Finset.mem_insert.mp (Finset.min'_mem bounds hBounds) with h | h
    · linarith
    · obtain ⟨j, _, h⟩ := Finset.mem_image.mp h
      change b j = B at h
      rw [← h]
      exact hb j
  have hBle (j : Fin m) : B ≤ b j :=
    Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩))
  refine ⟨B, A, hB, hAmeas, hAdisj, hAsub, ?_⟩
  intro u v hu huv hv j
  let slab : Set (EuclideanSpace ℝ (Fin 3)) := {y | u < potential q a y ∧ potential q a y ≤ v}
  have hU : Measurable (potential q a) := by unfold potential; fun_prop
  have hSlab : MeasurableSet slab :=
    (measurableSet_lt measurable_const hU).inter (measurableSet_le hU measurable_const)
  have hMeasure : ENNReal.ofReal (e * R j * (v - u)) ≤ volume (A j ∩ slab) :=
    hslab j u v hu huv (hv.trans_le (hBle j))
  have hnonneg : 0 ≤ k / R j := (div_pos hk (hR j)).le
  change ENNReal.ofReal (k * e * (v - u)) ≤ ∫⁻ y in A j ∩ slab, D y
  calc
    _ = ENNReal.ofReal (k / R j) * ENNReal.ofReal (e * R j * (v - u)) := by
      rw [← ENNReal.ofReal_mul hnonneg]
      congr 1
      field_simp [(hR j).ne']
    _ ≤ ENNReal.ofReal (k / R j) * volume (A j ∩ slab) := mul_le_mul_right hMeasure _
    _ = ∫⁻ _ in A j ∩ slab, ENNReal.ofReal (k / R j) := by
      rw [lintegral_const, Measure.restrict_apply_univ]
    _ ≤ _ := setLIntegral_mono' ((hAmeas j).inter hSlab)
      (fun y hy => hD (R j) (hR j) (hRD j) y hy.1)

end OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R7_H1_R1_H2_R1_H2_R1_H2_R1
