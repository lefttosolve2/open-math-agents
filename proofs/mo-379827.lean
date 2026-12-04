import OMAStatements.S_mo_379827
import Mathlib

/-!
The derivation is determined at x by its values on the coordinates: applying D to the first-order
jet decomposition gives (D f)(x) = sum_i slope f x i * (D coord_i)(x). The slopes are bounded on K
by the Cauchy estimate on the compact set L = K + closed unit ball, and the values of D coord_i are
bounded on K by continuity.
-/

open OMA.S_mo_379827 in
open Pointwise in
theorem OMA.solution : type_of% @OMA.S_mo_379827.main := by
  intro n A coord _ hdiff hdec D K hK
  have key : ∀ (f : A) (x : V n),
      (D f).val x = ∑ i, slope f x i * (D (coord i)).val x := by
    intro f x
    obtain ⟨k, u, v, huv, hrem⟩ := hdec f x
    have hu : ∀ j, (u j).val x = 0 := fun j => (huv j).1
    have hv : ∀ j, (v j).val x = 0 := fun j => (huv j).2
    have h1 : D (remainder coord f x) = D f - ∑ i, slope f x i • D (coord i) := by
      have e1 : D (remainder coord f x) = D (f - algebraMap ℂ A (f.val x))
          - D (∑ i, slope f x i • (coord i - algebraMap ℂ A (x i))) := by
        rw [remainder]
        exact map_sub D _ _
      have e2 : D (f - algebraMap ℂ A (f.val x)) = D f - D (algebraMap ℂ A (f.val x)) :=
        map_sub D _ _
      have z : ∀ c : ℂ, D (algebraMap ℂ A c) = 0 := fun c => D.map_algebraMap c
      have e3 : D (∑ i, slope f x i • (coord i - algebraMap ℂ A (x i)))
          = ∑ i, D (slope f x i • (coord i - algebraMap ℂ A (x i))) := map_sum D _ _
      have e4 : ∀ i, D (slope f x i • (coord i - algebraMap ℂ A (x i)))
          = slope f x i • D (coord i) := by
        intro i
        have e5 : D (slope f x i • (coord i - algebraMap ℂ A (x i)))
            = slope f x i • D (coord i - algebraMap ℂ A (x i)) := D.map_smul _ _
        have e6 : D (coord i - algebraMap ℂ A (x i)) = D (coord i) - D (algebraMap ℂ A (x i)) :=
          map_sub D _ _
        rw [e5, e6, z]
        exact congrArg _ (sub_zero (D (coord i)))
      rw [e1, e2, z, e3, Finset.sum_congr rfl (fun i _ => e4 i)]
      exact congrArg (fun t : A => t - ∑ i, slope f x i • D (coord i)) (sub_zero (D f))
    have h2 : (D (∑ j, u j * v j)).val x = 0 := by
      rw [map_sum]
      simp [Derivation.leibniz, hu, hv]
    rw [← hrem, h1] at h2
    have h3 : (∑ i, slope f x i • D (coord i)).val x
        = ∑ i, slope f x i * (D (coord i)).val x := by
      simp
    have h4 : (D f - ∑ i, slope f x i • D (coord i)).val x
        = (D f).val x - (∑ i, slope f x i • D (coord i)).val x := rfl
    rw [h4, h3, sub_eq_zero] at h2
    exact h2
  have hL : IsCompact (K + Metric.closedBall (0 : V n) 1) := hK.add (isCompact_closedBall 0 1)
  have cauchy : ∀ (f : A) (M : ℝ), (∀ y ∈ K + Metric.closedBall (0 : V n) 1, ‖f.val y‖ ≤ M) →
      ∀ x ∈ K, ∀ i, ‖slope f x i‖ ≤ M := by
    intro f M hM x hx i
    have hg : Differentiable ℂ (fun z : ℂ => f.val (x + z • Pi.single i (1 : ℂ))) :=
      (hdiff f).comp ((differentiable_const x).add (differentiable_id.smul_const _))
    have hb := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := 0) (C := M)
      zero_lt_one hg.diffContOnCl ?_
    · rw [div_one] at hb
      exact hb
    · intro z hz
      apply hM
      refine Set.add_mem_add hx ?_
      rw [mem_sphere_zero_iff_norm] at hz
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, hz, one_mul, Pi.norm_single, norm_one]
  have hb : ∀ i, ∃ C : ℝ, ∀ x ∈ K, ‖(D (coord i)).val x‖ ≤ C := fun i =>
    hK.exists_bound_of_continuousOn (D (coord i)).val.continuous.continuousOn
  choose Cc hCc using hb
  refine ⟨K + Metric.closedBall 0 1, hL, ∑ i, |Cc i|,
    Finset.sum_nonneg (fun i _ => abs_nonneg _), ?_⟩
  intro f M _ hM x hx
  rw [key f x]
  calc ‖∑ i, slope f x i * (D (coord i)).val x‖
      ≤ ∑ i, ‖slope f x i * (D (coord i)).val x‖ := norm_sum_le _ _
    _ ≤ ∑ i, |Cc i| * M := by
        apply Finset.sum_le_sum
        intro i _
        rw [norm_mul, mul_comm]
        exact mul_le_mul ((hCc i x hx).trans (le_abs_self _)) (cauchy f M hM x hx i)
          (norm_nonneg _) (abs_nonneg _)
    _ = (∑ i, |Cc i|) * M := (Finset.sum_mul _ _ _).symm
