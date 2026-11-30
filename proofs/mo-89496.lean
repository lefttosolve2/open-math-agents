import OMAStatements.S_mo_89496
import Mathlib

open scoped lp InnerProductSpace
open Set Filter Submodule

namespace OMA.P89496

open OMA.S_mo_89496

private theorem basisIndependent (E ι : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (T : E →L[ℝ] E) (b : HilbertBasis ι ℝ E) (a : ι → ℝ)
    (hT : IsSelfAdjoint T) (hb : ∀ i, T (b i) = a i • b i) :
    (Submodule.span ℝ (b '' {i | 0 < a i})).topologicalClosure = positiveSpace T := by
  let S := Submodule.span ℝ (b '' {i | 0 < a i})
  let K (r : {x : ℝ // 0 < x}) :=
    LinearMap.ker (T.toLinearMap - (r : ℝ) • LinearMap.id)
  change S.topologicalClosure = (⨆ r, K r).topologicalClosure
  apply le_antisymm
  · apply topologicalClosure_mono
    apply span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    apply le_iSup K ⟨a i, hi⟩
    simp [K, hb i]
  · apply topologicalClosure_minimal _ _ S.isClosed_topologicalClosure
    apply iSup_le
    intro r v hv
    have hTv : T v = r.1 • v := by
      simpa [K, sub_eq_zero] using hv
    have hs := (b.hasSum_repr v)
    apply mem_closure_of_tendsto hs
    apply Eventually.of_forall
    intro fs
    change ∑ i ∈ fs, b.repr v i • b i ∈ S
    apply Submodule.sum_mem
    intro i _
    by_cases hi : 0 < a i
    · exact smul_mem _ _ (subset_span ⟨i, hi, rfl⟩)
    · have hh := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hT) (b i) v
      change ⟪T (b i), v⟫_ℝ = ⟪b i, T v⟫_ℝ at hh
      rw [hb i, hTv, real_inner_smul_left, real_inner_smul_right] at hh
      have hzero : ⟪b i, v⟫_ℝ = 0 := by
        have hne : a i - r.1 ≠ 0 := sub_ne_zero.mpr (ne_of_lt (lt_of_le_of_lt (le_of_not_gt hi) r.2))
        exact (mul_eq_zero.mp (show (a i - r.1) * ⟪b i, v⟫_ℝ = 0 by linarith)).resolve_left hne
      simp [b.repr_apply_apply, hzero]

private theorem algebraicDependence :
    ∃ (ι κ : Type) (b : HilbertBasis ι ℝ ℓ²(ℕ, ℝ)) (b' : HilbertBasis κ ℝ ℓ²(ℕ, ℝ)),
      Submodule.span ℝ (Set.range b) ≠ Submodule.span ℝ (Set.range b') := by
  let V := ℓ²(ℕ, ℝ)
  let b : HilbertBasis ℕ ℝ V := .ofRepr (LinearIsometryEquiv.refl ℝ V)
  have hb (i : ℕ) : b i = lp.single 2 i (1 : ℝ) := by
    symm
    exact b.repr_symm_single i
  let v : V := ⟨fun n : ℕ => (1 / 2 : ℝ) ^ n, by
    apply memℓp_gen
    have hr := summable_geometric_of_lt_one (r := (1 / 2 : ℝ) ^ 2) (by norm_num) (by norm_num)
    simpa [Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ← pow_mul, Nat.mul_comm] using hr⟩
  have hv (i : ℕ) : v i ≠ 0 := pow_ne_zero _ (by norm_num)
  have hv0 : v ≠ 0 := fun h => hv 0 (by rw [h]; rfl)
  let u : V := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by
    have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    simp [u, norm_smul, inv_mul_cancel₀ hn.ne']
  have hus : Orthonormal ℝ ((↑) : ({u} : Set V) → V) := by
    rw [orthonormal_subsingleton_iff]
    intro y
    have hy : y.1 = u := y.2
    simpa [hy] using hu
  obtain ⟨w, b', hw, hb'⟩ := hus.exists_hilbertBasis_extension
  refine ⟨ℕ, w, b, b', fun heq => ?_⟩
  have hm : u ∈ Submodule.span ℝ (Set.range b') :=
    subset_span ⟨⟨u, hw (mem_singleton _)⟩, congrFun hb' _⟩
  have hz (x : V) (hx : x ∈ Submodule.span ℝ (Set.range b)) :
      ∀ᶠ n : ℕ in atTop, x n = 0 := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      filter_upwards [eventually_gt_atTop i] with n hn
      simp [hb, lp.single_apply, ne_of_lt hn]
    | zero => exact Eventually.of_forall (fun _ => rfl)
    | add x y _ _ hx hy =>
      filter_upwards [hx, hy] with n hxn hyn
      change x n + y n = 0
      simp [hxn, hyn]
    | smul c x _ hx =>
      filter_upwards [hx] with n hxn
      change c * x n = 0
      simp [hxn]
  obtain ⟨i, hi⟩ := (hz u (heq.symm ▸ hm)).exists
  exact (mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hv0)) (hv i)) hi

end OMA.P89496

open OMA.P89496 in
theorem OMA.solution : type_of% @OMA.S_mo_89496.main :=
  ⟨basisIndependent, algebraicDependence⟩
