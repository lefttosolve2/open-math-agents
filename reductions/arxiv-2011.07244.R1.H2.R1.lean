import OMAReductions.R_arxiv_2011_07244_R1

open Set Metric Filter MeasureTheory OMA.S_arxiv_2011_07244
open scoped Topology ContDiff RealInnerProductSpace

namespace OMA.R_arxiv_2011_07244_R1_H2_R1

/-- The six radial spindles lie in the caps, have their limiting Reuleaux
value at the smallest radius, and have continuous first eigenvalue. -/
def H1 : Prop :=
  let K (a : Fin 3 → Plane) (r : ℝ) := {x : Plane | ∃ i j : Fin 3, i ≠ j ∧
    x ∈ convexHull ℝ (insert 0 {y : Plane | ∀ c : Plane, (1-r) • a i ∈ closedBall c 1 →
      (-r) • a j ∈ closedBall c 1 → y ∈ closedBall c 1})}
  ∀ a : Fin 3 → Plane, ((∀ i, ‖a i‖ = 1) ∧ (∀ i j, i ≠ j → dist (a i) (a j) = Real.sqrt 3)) →
    ∀ p : ℝ, 1 < p → let F := fun r => firstEigenvalue (K a r) p
      ContinuousOn F (Icc (1-1/Real.sqrt 3) (1/2)) ∧
      (∀ r ∈ Icc (1-1/Real.sqrt 3) (1/2 : ℝ), firstEigenvalue
        (⋃ i : Fin 3, {x : Plane | ∀ c : Plane, closedBall 0 r ⊆ closedBall c 1 →
          (1-r) • a i ∈ closedBall c 1 → x ∈ closedBall c 1}) p ≤ F r) ∧
      ∀ v : Fin 3 → Plane, (∀ i j, i ≠ j → dist (v i) (v j) = 1) →
        F (1-1/Real.sqrt 3) ≤ firstEigenvalue (reuleaux v) p

/-- A bounded, normalized ground state simultaneously dominates its
bisector reflection on the inner half of each of the six side patches. -/
def H2 : Prop :=
  let K (a : Fin 3 → Plane) (r : ℝ) := {x : Plane | ∃ i j : Fin 3, i ≠ j ∧
    x ∈ convexHull ℝ (insert 0 {y : Plane | ∀ c : Plane, (1-r) • a i ∈ closedBall c 1 →
      (-r) • a j ∈ closedBall c 1 → y ∈ closedBall c 1})}
  ∀ a : Fin 3 → Plane, ((∀ i, ‖a i‖ = 1) ∧ (∀ i j, i ≠ j → dist (a i) (a j) = Real.sqrt 3)) →
    ∀ p : ℝ, 1 < p → ∀ r ∈ Ioo (1-1/Real.sqrt 3) (1/2 : ℝ),
    ∃ (f : Plane → ℝ) (G : Plane → Plane →L[ℝ] ℝ) (M : ℝ), let q := ENNReal.ofReal p
      Measurable f ∧ Measurable G ∧ (∀ᵐ x, f x ∈ Icc 0 M) ∧
      (MemLp f q volume ∧ MemLp G q volume ∧
        ∃ w : ℕ → Plane → ℝ, (∀ n, ContDiff ℝ ∞ (w n) ∧ tsupport (w n) ⊆ interior (K a r)) ∧
          Tendsto (fun n => lpNorm (w n-f) q volume) atTop (𝓝 0) ∧
          Tendsto (fun n => lpNorm (fderiv ℝ (w n)-G) q volume) atTop (𝓝 0)) ∧
      (∫ x, |f x|^p) = 1 ∧ (∫ x, ‖G x‖^p) = firstEigenvalue (K a r) p ∧
      ∀ i j : Fin 3, i ≠ j →
        let A := (1-r) • a i
        let B := (-r) • a j
        let E := fun x : Plane => (ℝ ∙ (B-A))ᗮ.reflection (x-A) + B
        let W := interior {x : Plane | ∃ l n : ℝ, 0 ≤ l ∧ 0 ≤ n ∧ x = l • A + n • B}
        ∀ᵐ x, x ∈ W ∩ E ⁻¹' W → dist x B ≤ dist x A → f (E x) ≤ f x

/-- For a ground state ordered under all six reflections, the right
spectral slope at its radius lies below every positive threshold along
arbitrarily short increments. -/
def H3 : Prop :=
  let K (a : Fin 3 → Plane) (r : ℝ) := {x : Plane | ∃ i j : Fin 3, i ≠ j ∧
    x ∈ convexHull ℝ (insert 0 {y : Plane | ∀ c : Plane, (1-r) • a i ∈ closedBall c 1 →
      (-r) • a j ∈ closedBall c 1 → y ∈ closedBall c 1})}
  ∀ a : Fin 3 → Plane, ((∀ i, ‖a i‖ = 1) ∧ (∀ i j, i ≠ j → dist (a i) (a j) = Real.sqrt 3)) →
    ∀ p : ℝ, 1 < p → ∀ r ∈ Ioo (1-1/Real.sqrt 3) (1/2 : ℝ),
    ∀ (f : Plane → ℝ) (G : Plane → Plane →L[ℝ] ℝ) (M : ℝ), (let q := ENNReal.ofReal p
      Measurable f ∧ Measurable G ∧ (∀ᵐ x, f x ∈ Icc 0 M) ∧
      (MemLp f q volume ∧ MemLp G q volume ∧
        ∃ w : ℕ → Plane → ℝ, (∀ n, ContDiff ℝ ∞ (w n) ∧ tsupport (w n) ⊆ interior (K a r)) ∧
          Tendsto (fun n => lpNorm (w n-f) q volume) atTop (𝓝 0) ∧
          Tendsto (fun n => lpNorm (fderiv ℝ (w n)-G) q volume) atTop (𝓝 0)) ∧
      (∫ x, |f x|^p) = 1 ∧ (∫ x, ‖G x‖^p) = firstEigenvalue (K a r) p ∧
      ∀ i j : Fin 3, i ≠ j →
        let A := (1-r) • a i
        let B := (-r) • a j
        let E := fun x : Plane => (ℝ ∙ (B-A))ᗮ.reflection (x-A) + B
        let W := interior {x : Plane | ∃ l n : ℝ, 0 ≤ l ∧ 0 ≤ n ∧ x = l • A + n • B}
        ∀ᵐ x, x ∈ W ∩ E ⁻¹' W → dist x B ≤ dist x A → f (E x) ≤ f x) →
      ∀ ε : ℝ, 0 < ε → ∃ᶠ z in 𝓝[>] r, slope (fun t => firstEigenvalue (K a t) p) r z < ε


theorem main : H1 → H2 → H3 → OMA.R_arxiv_2011_07244_R1.H2 := by
  intro geometry existence variation r hlow hhigh a ha hc v hv p hp
  let lo := 1-1/Real.sqrt 3
  let K (t : ℝ) := {x : Plane | ∃ i j : Fin 3, i ≠ j ∧
    x ∈ convexHull ℝ (insert 0 {y : Plane | ∀ c : Plane, (1-t) • a i ∈ closedBall c 1 →
      (-t) • a j ∈ closedBall c 1 → y ∈ closedBall c 1})}
  let F (t : ℝ) := firstEigenvalue (K t) p
  have hg := geometry a ⟨ha,hc⟩ p hp
  apply (hg.2.1 r ⟨hlow,hhigh⟩).trans
  apply le_trans _ (hg.2.2 v hv)
  change F r ≤ F lo
  rcases hlow.eq_or_lt with h|hr
  · rw [← h]
  have hl : ContinuousWithinAt F (Ioo lo r) lo := (hg.1 lo ⟨le_rfl,hlow.trans hhigh⟩).mono
    (fun x hx => ⟨hx.1.le,hx.2.le.trans hhigh⟩)
  have : (𝓝[Ioo lo r] lo).NeBot := by rw [nhdsWithin_Ioo_eq_nhdsGT hr]; infer_instance
  apply ge_of_tendsto hl.tendsto
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hF : ContinuousOn F (Icc y r) := hg.1.mono fun t ht => ⟨hy.1.le.trans ht.1,ht.2.trans hhigh⟩
  apply image_le_of_liminf_slope_right_le_deriv_boundary (f := F) (B := fun _ => F y)
    (B' := fun _ => 0) hF le_rfl continuousOn_const (fun _ _ => hasDerivWithinAt_const ..) _ ⟨hy.2.le,le_rfl⟩
  intro t ht
  have ht' : t ∈ Ioo lo (1/2 : ℝ) := ⟨hy.1.trans_le ht.1,ht.2.trans_le hhigh⟩
  obtain ⟨f,G,M,h⟩ := existence a ⟨ha,hc⟩ p hp t ht'
  exact variation a ⟨ha,hc⟩ p hp t ht' f G M h

end OMA.R_arxiv_2011_07244_R1_H2_R1
