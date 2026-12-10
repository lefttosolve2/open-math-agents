import OMAReductions.R_mo_223506_R1

/-!
A bounded shell is a strict sign condition on three real-analytic functions.
The local finiteness statement for analytic sign conditions follows from the
local finiteness theorem for semianalytic sets (Bierstone–Milman,
*Semianalytic and subanalytic sets*, Corollary 2.7). The finite-cover argument
below turns the local statement into the desired global finiteness.
-/

namespace OMA.R_mo_223506_R1_H2_R1

open Set
open scoped Topology

private abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

private def components {X : Type*} [TopologicalSpace X] (s : Set X) : Set (Set X) :=
  connectedComponentIn s '' s

private theorem finite_of_finite_cover {X I : Type*} [TopologicalSpace X] {s : Set X}
    {U : I → Set X} (t : Finset I) (hcover : s ⊆ ⋃ i ∈ t, U i)
    (hfinite : ∀ i ∈ t, (components (s ∩ U i)).Finite) : (components s).Finite := by
  classical
  let liftComponent (D : Set X) : Set X :=
    if h : D.Nonempty then connectedComponentIn s h.choose else ∅
  have hfin : (⋃ i ∈ t, liftComponent '' components (s ∩ U i)).Finite :=
    t.finite_toSet.biUnion (fun i hi => (hfinite i hi).image liftComponent)
  refine hfin.subset ?_
  rintro C ⟨x, hx, rfl⟩
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover hx)
  obtain ⟨hit, hix⟩ := mem_iUnion.mp hi
  let D := connectedComponentIn (s ∩ U i) x
  have hx' : x ∈ s ∩ U i := ⟨hx, hix⟩
  have hd : D.Nonempty := ⟨x, mem_connectedComponentIn hx'⟩
  refine mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hit, D, ⟨x, hx', rfl⟩, ?_⟩⟩
  dsimp only [liftComponent]
  rw [dif_pos hd]
  exact (connectedComponentIn_eq ((connectedComponentIn_mono x inter_subset_left) hd.choose_spec)).symm

private theorem finite_components_of_local {X : Type*} [TopologicalSpace X] {s K : Set X}
    (hK : IsCompact K) (hsub : s ⊆ K)
    (hlocal : ∀ x ∈ K, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ (components (s ∩ U)).Finite) :
    (components s).Finite := by
  classical
  choose U hopen hmem hfinite using (fun x : K => hlocal x x.property)
  have hcover : K ⊆ ⋃ x : K, U x := fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hmem ⟨x, hx⟩⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover U hopen hcover
  exact finite_of_finite_cover t (hsub.trans ht) (fun x _ => hfinite x)

private theorem analyticAt_sqNorm {d : ℕ} (x : Space d) :
    AnalyticAt ℝ (fun y : Space d => ‖y‖ ^ 2) x := by
  have h (y : Space d) : ‖y‖ ^ 2 = ∑ i : Fin d, (y i) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl (fun i _ => by simp [Real.norm_eq_abs, sq_abs])
  simp_rw [h]
  apply Finset.analyticAt_fun_sum
  intro i _
  exact ((EuclideanSpace.proj (𝕜 := ℝ) i).analyticAt x).pow 2

private def signSet {d : ℕ} (f : Fin 3 → Space d → ℝ) : Set (Space d) :=
  {x | ∀ i, 0 < f i x}

/-- Harmonic functions on finite-dimensional Euclidean space are real analytic. -/
def H1 : Prop := ∀ d : ℕ, 1 ≤ d → ∀ u : Space d → ℝ,
  (∀ x, InnerProductSpace.HarmonicAt u x) → ∀ x, AnalyticAt ℝ u x

/-- Local finiteness for the simultaneous positive set of three real-analytic functions. -/
def H2 : Prop := ∀ (d : ℕ) (f : Fin 3 → Space d → ℝ) (x : Space d),
  (∀ i, AnalyticAt ℝ (f i) x) → ∃ r : ℝ, 0 < r ∧
    (components (signSet f ∩ Metric.ball x r)).Finite

theorem main : H1 → H2 → OMA.R_mo_223506_R1.H2 := by
  intro hanalytic hsign d hd u hu M R hM hR
  let f : Fin 3 → Space d → ℝ :=
    ![fun x => (u x) ^ 2 - M ^ 2, fun x => ‖x‖ ^ 2 - R ^ 2,
      fun x => (R + 1) ^ 2 - ‖x‖ ^ 2]
  have hf (x : Space d) (i : Fin 3) : AnalyticAt ℝ (f i) x := by
    fin_cases i
    · exact ((hanalytic d hd u hu x).pow 2).sub analyticAt_const
    · exact (analyticAt_sqNorm x).sub analyticAt_const
    · exact analyticAt_const.sub (analyticAt_sqNorm x)
  have hsign_eq : signSet f = {x | M < |u x| ∧ R < ‖x‖ ∧ ‖x‖ < R + 1} := by
    ext x
    change (∀ i, 0 < f i x) ↔ _
    rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ]
    simp only [Fin.forall_fin_zero, and_true]
    change (0 < (u x) ^ 2 - M ^ 2 ∧ 0 < ‖x‖ ^ 2 - R ^ 2 ∧
      0 < (R + 1) ^ 2 - ‖x‖ ^ 2) ↔ _
    simp only [Set.mem_ofPred_eq, sub_pos, ← sq_abs (u x)]
    rw [sq_lt_sq₀ hM.le (abs_nonneg _), sq_lt_sq₀ hR.le (norm_nonneg _),
      sq_lt_sq₀ (norm_nonneg _) (by positivity : 0 ≤ R + 1)]
  change (components {x | M < |u x| ∧ R < ‖x‖ ∧ ‖x‖ < R + 1}).Finite
  rw [← hsign_eq]
  apply finite_components_of_local (K := Metric.closedBall 0 (R + 1)) (isCompact_closedBall _ _)
  · intro x hx
    rw [hsign_eq] at hx
    simpa only [Metric.mem_closedBall, dist_zero_right] using hx.2.2.le
  · intro x _
    obtain ⟨r, hr, hfin⟩ := hsign d f x (hf x)
    exact ⟨Metric.ball x r, Metric.isOpen_ball, Metric.mem_ball_self hr, hfin⟩

end OMA.R_mo_223506_R1_H2_R1
