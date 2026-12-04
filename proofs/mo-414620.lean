import OMAStatements.S_mo_414620
import Mathlib

/-!
For k = 0 every affine map of the zero-dimensional space is the identity.
For k > 0, μ itself lies in the family (C = 1, x = 0), and μ has only countably many atoms
while the space is uncountable, so some point b has μ {b} = 0. The constant map onto b sends μ
to the Dirac mass at b, which is not absolutely continuous with respect to μ, hence not in the family.
-/

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_414620.main := by
  intro k n μ _ φ _ U _ _ hU
  constructor
  · intro H
    by_contra hk
    have hμ : OMA.S_mo_414620.InFamily μ φ U μ := by
      refine ⟨inferInstance, 1, one_pos, 0, hU, ?_⟩
      unfold OMA.S_mo_414620.exponentialTilt
      simp
    have hcount : Set.Countable {b : Fin k → ℝ | 0 < μ {b}} :=
      Measure.countable_meas_pos_of_disjoint_iUnion (As := fun b : Fin k → ℝ => ({b} : Set _))
        (fun b => measurableSet_singleton b)
        (fun _ _ hab => Set.disjoint_singleton.mpr hab)
    obtain ⟨b, hb⟩ : ∃ b : Fin k → ℝ, μ {b} = 0 := by
      by_contra h
      have hpos : ∀ b : Fin k → ℝ, 0 < μ {b} :=
        fun b => pos_iff_ne_zero.mpr (fun h0 => h ⟨b, h0⟩)
      have huniv : (Set.univ : Set (Fin k → ℝ)).Countable :=
        hcount.mono (fun b _ => hpos b)
      have : Countable (Fin k → ℝ) := Set.countable_univ_iff.mp huniv
      have hinj : Function.Injective (fun t : ℝ => fun _ : Fin k => t) := by
        intro s t hst
        exact congrFun hst ⟨0, Nat.pos_of_ne_zero hk⟩
      exact not_countable hinj.countable
    obtain ⟨_, C, _, x, _, hx⟩ := H μ hμ 0 b
    have hmap : μ.map (fun x => (0 : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ)) x + b)
        = Measure.dirac b := by
      simp [Measure.map_const]
    rw [hmap] at hx
    have h1 : (Measure.dirac b) {b} = 1 := Measure.dirac_apply_of_mem rfl
    have h0 : (OMA.S_mo_414620.exponentialTilt μ φ C x) {b} = 0 :=
      withDensity_absolutelyContinuous μ _ hb
    rw [hx, h0] at h1
    exact zero_ne_one h1
  · rintro rfl ν hν A b
    have hid : (fun x : Fin 0 → ℝ => A x + b) = id := funext fun _ => Subsingleton.elim _ _
    rw [hid, Measure.map_id]
    exact hν
