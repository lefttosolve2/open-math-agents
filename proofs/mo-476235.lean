import OMAStatements.S_mo_476235
import Mathlib

namespace OMA.X_mo_476235
open scoped InnerProductSpace
open Filter Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem core {β : Type} {L : SummationFilter β} (b : GeneralSchauderBasis β ℂ H L)
    (C : ℝ) (hC : ∀ᶠ A in L.filter, ‖b.proj A‖ ≤ C) (T : H →L[ℂ] H) (x y : ℕ → H)
    (hs : Summable (fun k => ‖x k‖ * ‖y k‖))
    (hT : ∀ v, HasSum (fun k => ⟪y k, v⟫_ℂ • x k) (T v)) :
    Tendsto (fun A : Finset β => ∑ n ∈ A, b.coord n (T (b n))) L.filter
      (𝓝 (∑' k, ⟪y k, x k⟫_ℂ)) := by
  have key : ∀ A : Finset β, ∑ n ∈ A, b.coord n (T (b n)) =
      ∑' k, ⟪y k, b.proj A (x k)⟫_ℂ := by
    intro A
    have h1 : ∀ n, HasSum (fun k => ⟪y k, b n⟫_ℂ * b.coord n (x k)) (b.coord n (T (b n))) := by
      intro n
      have := (hT (b n)).mapL (b.coord n)
      simpa [map_smul, smul_eq_mul] using this
    have h2 : HasSum (fun k => ∑ n ∈ A, ⟪y k, b n⟫_ℂ * b.coord n (x k))
        (∑ n ∈ A, b.coord n (T (b n))) := hasSum_sum (fun n _ => h1 n)
    rw [h2.tsum_eq.symm]
    congr 1; funext k
    rw [b.proj_apply, inner_sum]
    congr 1; funext n
    rw [inner_smul_right, mul_comm]
  simp_rw [key]
  apply tendsto_tsum_of_dominated_convergence (bound := fun k => C * (‖x k‖ * ‖y k‖))
    (hs.mul_left C)
  · intro k
    have hc : Continuous (fun z : H => ⟪y k, z⟫_ℂ) := continuous_const.inner continuous_id
    exact (hc.tendsto _).comp (b.tendsto_proj (x k))
  · refine hC.mono (fun A hA k => ?_)
    calc ‖⟪y k, b.proj A (x k)⟫_ℂ‖ ≤ ‖y k‖ * ‖b.proj A (x k)‖ := norm_inner_le_norm _ _
      _ ≤ ‖y k‖ * (C * ‖x k‖) := by
          gcongr; exact (b.proj A).le_of_opNorm_le hA _
      _ = C * (‖x k‖ * ‖y k‖) := by ring

noncomputable def hb (e : HilbertBasis ℕ ℂ H) : UnconditionalSchauderBasis ℕ ℂ H where
  basis := e
  coord n := innerSL ℂ (e n)
  ortho i j := by
    rw [innerSL_apply_apply, orthonormal_iff_ite.mp e.orthonormal i j]
    by_cases h : i = j <;> simp [h]
  expansion x := by
    simpa [HilbertBasis.repr_apply_apply] using e.hasSum_repr x

end OMA.X_mo_476235

open OMA.X_mo_476235 OMA.S_mo_476235 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_476235.main := by
  intro H _ _ _ e T ⟨x, y, hs, hT⟩
  have htr : hilbertTrace e T = ∑' k, inner ℂ (y k) (x k) := by
    obtain ⟨C, hC⟩ := UnconditionalSchauderBasis.exists_norm_proj_le (hb e)
    have := core (hb e) C (Eventually.of_forall hC) T x y hs hT
    have hs2 : HasSum (fun n => inner ℂ (e n) (T (e n))) (∑' k, inner ℂ (y k) (x k)) := this
    exact hs2.tsum_eq
  rw [htr]
  refine ⟨fun b => ?_, fun b => ?_⟩
  · obtain ⟨C, hC⟩ := SchauderBasis.exists_norm_proj_le b
    have hC' : ∀ᶠ A in (SummationFilter.conditional ℕ).filter,
        ‖GeneralSchauderBasis.proj b A‖ ≤ C := by
      rw [SummationFilter.conditional_filter_eq_map_range]
      exact Filter.eventually_map.mpr (Eventually.of_forall fun n => hC n)
    have := core b C hC' T x y hs hT
    rw [SummationFilter.conditional_filter_eq_map_range] at this
    exact this
  · obtain ⟨C, hC⟩ := UnconditionalSchauderBasis.exists_norm_proj_le b
    exact core b C (Eventually.of_forall hC) T x y hs hT
