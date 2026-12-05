import OMAStatements.S_mo_476235

namespace P476235

open OMA.S_mo_476235
open scoped InnerProductSpace
open Filter Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem lemD {α : Type} {l : Filter α} (x y : ℕ → H) (hs : Summable fun k => ‖x k‖ * ‖y k‖)
    (P : α → H →L[ℂ] H) (K : ℝ) (hK : ∀ a, ‖P a‖ ≤ K)
    (hP : ∀ z, Tendsto (fun a => P a z) l (𝓝 z)) :
    Tendsto (fun a => ∑' k, ⟪y k, P a (x k)⟫_ℂ) l (𝓝 (∑' k, ⟪y k, x k⟫_ℂ)) := by
  refine tendsto_tsum_of_dominated_convergence (bound := fun k => K * (‖x k‖ * ‖y k‖))
    (hs.mul_left K) (fun k => ?_) (Eventually.of_forall fun a k => ?_)
  · exact ((continuous_const.inner continuous_id).tendsto _).comp (hP (x k))
  · calc ‖⟪y k, P a (x k)⟫_ℂ‖ ≤ ‖y k‖ * ‖P a (x k)‖ := norm_inner_le_norm _ _
      _ ≤ ‖y k‖ * (K * ‖x k‖) := by
          gcongr
          exact (P a).le_of_opNorm_le (hK a) _
      _ = K * (‖x k‖ * ‖y k‖) := by ring

theorem lemE (T : H →L[ℂ] H) (x y : ℕ → H)
    (hT : ∀ v : H, HasSum (fun k => ⟪y k, v⟫_ℂ • x k) (T v))
    (c : ℕ → StrongDual ℂ H) (v : ℕ → H) (s : Finset ℕ) :
    HasSum (fun k => ⟪y k, ∑ n ∈ s, c n (x k) • v n⟫_ℂ) (∑ n ∈ s, c n (T (v n))) := by
  have h1 : ∀ n ∈ s, HasSum (fun k => ⟪y k, v n⟫_ℂ * c n (x k)) (c n (T (v n))) := by
    intro n _
    have := (hT (v n)).mapL (c n)
    simpa [map_smul, smul_eq_mul] using this
  have h2 := hasSum_sum h1
  convert h2 using 1
  funext k
  rw [inner_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [inner_smul_right, mul_comm]

theorem lemF [CompleteSpace H] (c : ℕ → StrongDual ℂ H) (v : ℕ → H)
    (hexp : ∀ z : H, HasSum (fun n => c n z • v n) z) :
    ∃ K, ∀ s : Finset ℕ, ‖∑ n ∈ s, (c n).smulRight (v n)‖ ≤ K := by
  apply banach_steinhaus
  intro z
  have ht : Tendsto (fun s : Finset ℕ => ∑ n ∈ s, c n z • v n) atTop (𝓝 z) := hexp z
  obtain ⟨s0, hs0⟩ := Metric.tendsto_atTop.mp ht 1 one_pos
  refine ⟨‖z‖ + 1 + ∑ n ∈ s0, ‖c n z • v n‖, fun s => ?_⟩
  have happly : ∀ t : Finset ℕ, (∑ n ∈ t, (c n).smulRight (v n)) z = ∑ n ∈ t, c n z • v n := by
    intro t; simp [ContinuousLinearMap.sum_apply]
  rw [happly]
  have hsplit : ∑ n ∈ s, c n z • v n =
      ∑ n ∈ s ∪ s0, c n z • v n - ∑ n ∈ s0 \ s, c n z • v n := by
    rw [eq_sub_iff_add_eq, ← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_self_eq_union]
  rw [hsplit]
  have hA : ‖∑ n ∈ s ∪ s0, c n z • v n‖ ≤ ‖z‖ + 1 := by
    have := hs0 (s ∪ s0) Finset.subset_union_right
    rw [dist_eq_norm] at this
    calc ‖∑ n ∈ s ∪ s0, c n z • v n‖ = ‖(∑ n ∈ s ∪ s0, c n z • v n - z) + z‖ := by
          rw [sub_add_cancel]
      _ ≤ ‖∑ n ∈ s ∪ s0, c n z • v n - z‖ + ‖z‖ := norm_add_le _ _
      _ ≤ ‖z‖ + 1 := by linarith
  have hB : ‖∑ n ∈ s0 \ s, c n z • v n‖ ≤ ∑ n ∈ s0, ‖c n z • v n‖ :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
      (fun _ _ _ => norm_nonneg _))
  calc _ ≤ ‖∑ n ∈ s ∪ s0, c n z • v n‖ + ‖∑ n ∈ s0 \ s, c n z • v n‖ := norm_sub_le _ _
    _ ≤ _ := by linarith

theorem lemU [CompleteSpace H] (T : H →L[ℂ] H) (x y : ℕ → H)
    (hs : Summable fun k => ‖x k‖ * ‖y k‖)
    (hT : ∀ v : H, HasSum (fun k => ⟪y k, v⟫_ℂ • x k) (T v))
    (c : ℕ → StrongDual ℂ H) (v : ℕ → H)
    (hexp : ∀ z : H, HasSum (fun n => c n z • v n) z) :
    HasSum (fun n => c n (T (v n))) (∑' k, ⟪y k, x k⟫_ℂ) := by
  obtain ⟨K, hK⟩ := lemF c v hexp
  have hD := lemD x y hs (fun s : Finset ℕ => ∑ n ∈ s, (c n).smulRight (v n)) K hK
    (fun z => by
      have := hexp z
      simpa [HasSum, ContinuousLinearMap.sum_apply] using this)
  unfold HasSum
  refine hD.congr fun s => ?_
  rw [← (lemE T x y hT c v s).tsum_eq]
  congr 1
  funext k
  simp [ContinuousLinearMap.sum_apply]

theorem mainProof :
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (e : HilbertBasis ℕ ℂ H) (T : H →L[ℂ] H), IsTraceClass T →
      (∀ b : SchauderBasis ℂ H,
        Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, b.coord n (T (b n))) atTop
          (𝓝 (hilbertTrace e T))) ∧
      (∀ b : UnconditionalSchauderBasis ℕ ℂ H,
        HasSum (fun n : ℕ => b.coord n (T (b n))) (hilbertTrace e T)) := by
  intro H _ _ _ e T hTC
  obtain ⟨x, y, hs, hT⟩ := hTC
  have htr : hilbertTrace e T = ∑' k, ⟪y k, x k⟫_ℂ := by
    have := lemU T x y hs hT (fun n => innerSL ℂ (e n)) (fun n => e n) (fun z => by
      have h := e.hasSum_repr z
      simpa [HilbertBasis.repr_apply_apply] using h)
    simpa [hilbertTrace] using this.tsum_eq
  rw [htr]
  refine ⟨fun b => ?_, fun b => ?_⟩
  · obtain ⟨K, hK⟩ := SchauderBasis.exists_norm_proj_le b
    have hD := lemD x y hs (fun N => b.proj N) K hK (fun z => b.tendsto_proj z)
    refine hD.congr fun N => ?_
    rw [← (lemE T x y hT (fun n => b.coord n) (fun n => b n) (Finset.range N)).tsum_eq]
    congr 1
    funext k
    rw [SchauderBasis.proj_apply]
  · exact lemU T x y hs hT (fun n => b.coord n) (fun n => b n) b.expansion

end P476235


theorem OMA.solution : type_of% @OMA.S_mo_476235.main := by
  exact P476235.mainProof
