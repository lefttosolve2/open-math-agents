import OMAStatements.S_mo_74007

open OMA.S_mo_74007
open Filter Topology InnerProductSpace

namespace OMA.P_mo_74007

universe u
variable {Γ : Type u}

noncomputable def r (x y : HilbertL2 Γ) : injectiveTensor Γ :=
  ⟨rankOne ℝ x y, (Submodule.le_topologicalClosure _) (Submodule.subset_span ⟨(y,x), rfl⟩)⟩

noncomputable def b (Γ : Type u) : HilbertBasis Γ ℝ (HilbertL2 Γ) :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ _)

noncomputable def m (p : Γ × Γ) : injectiveTensor Γ := r (b Γ p.1) (b Γ p.2)

lemma product_bound (s : Finset (Γ × Γ)) (x y : HilbertL2 Γ) :
    (∑ p ∈ s, (inner ℝ (b Γ p.2) x * inner ℝ (b Γ p.1) y)^2) ≤ ‖x‖^2 * ‖y‖^2 := by
  classical
  calc
    _ ≤ ∑ p ∈ (s.image Prod.fst ×ˢ s.image Prod.snd),
        (inner ℝ (b Γ p.2) x * inner ℝ (b Γ p.1) y)^2 :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_product (fun _ _ _ => sq_nonneg _)
    _ = (∑ i ∈ s.image Prod.fst, (inner ℝ (b Γ i) y)^2) *
        (∑ j ∈ s.image Prod.snd, (inner ℝ (b Γ j) x)^2) := by
      rw [Finset.sum_product, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ ≤ ‖y‖^2 * ‖x‖^2 := by
      apply mul_le_mul
      · simpa only [Real.norm_eq_abs, sq_abs] using
          (b Γ).orthonormal.sum_inner_products_le (s := s.image Prod.fst) y
      · simpa only [Real.norm_eq_abs, sq_abs] using
          (b Γ).orthonormal.sum_inner_products_le (s := s.image Prod.snd) x
      · positivity
      · positivity
    _ = _ := mul_comm _ _

lemma norm_bound (s : Finset (Γ × Γ)) (c : Γ × Γ → ℝ) :
    ‖∑ p ∈ s, c p • m p‖ ≤ Real.sqrt (∑ p ∈ s, (c p)^2) := by
  let T : HilbertL2 Γ →L[ℝ] HilbertL2 Γ := ↑(∑ p ∈ s, c p • m p)
  change ‖T‖ ≤ _
  apply T.opNorm_le_bound (Real.sqrt_nonneg _)
  intro x
  by_cases hx : T x = 0
  · rw [hx, norm_zero]
    positivity
  have hi : inner ℝ (T x) (T x) ≤ Real.sqrt (∑ p ∈ s, (c p)^2) * (‖x‖ * ‖T x‖) := by
    have he (y : HilbertL2 Γ) :
        inner ℝ (T x) y = ∑ p ∈ s, c p *
          (inner ℝ (b Γ p.2) x * inner ℝ (b Γ p.1) y) := by
      dsimp only [T]
      simp only [Submodule.coe_sum, Submodule.coe_smul, m, r, ContinuousLinearMap.sum_apply,
        ContinuousLinearMap.smul_apply, rankOne_apply, sum_inner, real_inner_smul_left, smul_eq_mul]
    rw [he]
    refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    refine (Real.sqrt_le_sqrt (product_bound s x (T x))).trans_eq ?_
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  rw [real_inner_self_eq_norm_sq] at hi
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hx)
  calc
    ‖T x‖ * ‖T x‖ = ‖T x‖^2 := by ring
    _ ≤ _ := by simpa only [mul_assoc] using hi

lemma weak_null {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (v : ι → V) (hv : ∀ (s : Finset ι) (c : ι → ℝ),
      ‖∑ p ∈ s, c p • v p‖ ≤ Real.sqrt (∑ p ∈ s, (c p)^2))
    (f : V →L[ℝ] ℝ) :
    Tendsto (fun p : ι => f (v p)) cofinite (𝓝 0) := by
  obtain ⟨C, hC, hf⟩ := f.bound
  have hsum : Summable (fun p : ι => (f (v p))^2) := by
    apply summable_of_sum_le (c := C^2) (fun _ => sq_nonneg _)
    intro s
    let A := ∑ p ∈ s, f (v p) • v p
    let S := ∑ p ∈ s, (f (v p))^2
    have hS : 0 ≤ S := by dsimp [S]; positivity
    have hA : f A = S := by simp [A, S, pow_two]
    have hn : ‖A‖ ≤ Real.sqrt S := hv s (fun p => f (v p))
    have h : S ≤ C * Real.sqrt S := calc
      S = ‖f A‖ := by rw [hA, Real.norm_eq_abs, abs_of_nonneg hS]
      _ ≤ C * ‖A‖ := hf A
      _ ≤ _ := mul_le_mul_of_nonneg_left hn hC.le
    change S ≤ C^2
    by_cases hz : S = 0
    · rw [hz]; positivity
    have hp : 0 < Real.sqrt S := Real.sqrt_pos.2 (lt_of_le_of_ne hS (Ne.symm hz))
    have hle : Real.sqrt S ≤ C := by
      apply le_of_mul_le_mul_right _ hp
      nlinarith only [h, Real.sq_sqrt hS]
    nlinarith only [Real.sq_sqrt hS, sq_nonneg (C - Real.sqrt S),
      mul_nonneg (sub_nonneg.mpr hle) (show 0 ≤ C + Real.sqrt S by positivity)]
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have h := Real.continuous_sqrt.continuousAt.tendsto.comp hsum.tendsto_cofinite_zero
  simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq_eq_abs, Real.norm_eq_abs] using h

lemma compact_of_bound {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (v : ι → V) (hv : ∀ (s : Finset ι) (c : ι → ℝ),
      ‖∑ p ∈ s, c p • v p‖ ≤ Real.sqrt (∑ p ∈ s, (c p)^2)) :
    IsCompact (toWeakSpace ℝ V '' insert 0 (Set.range v)) := by
  have h : Tendsto (fun p : ι => toWeakSpace ℝ V (v p)) cofinite (𝓝 0) := by
    have hB : Function.Injective (topDualPairing ℝ V).flip := by
      intro x y hxy
      apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr
      intro f
      exact LinearMap.congr_fun hxy f
    apply (WeakBilin.tendsto_iff_forall_eval_tendsto _ hB).2
    intro f
    change Tendsto (fun p : ι => f (v p)) cofinite (𝓝 (f 0))
    simpa only [map_zero] using weak_null v hv f
  simpa [Set.image_insert_eq, Set.range_comp'] using h.isCompact_insert_range_of_cofinite

lemma extend_basis {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (S : Submodule ℝ V) (hs : IsClosed (S : Set V))
    (F : HilbertL2 Γ →L[ℝ] V) (h : ∀ i, F (b Γ i) ∈ S) (x : HilbertL2 Γ) :
    F x ∈ S := by
  have hd := (b Γ).hasSum_repr x
  apply hs.mem_of_tendsto (F.hasSum hd)
  apply Eventually.of_forall
  intro s
  exact S.sum_mem (fun i hi => by simpa only [map_smul] using S.smul_mem ((b Γ).repr x i) (h i))

end OMA.P_mo_74007

open OMA.P_mo_74007

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_74007.main := by
  intro Γ _
  classical
  let K : Set (injectiveTensor Γ) := insert 0 (Set.range m)
  refine ⟨K, ?_, ?_⟩
  · letI : NormedAddCommGroup (injectiveTensor Γ) := Submodule.normedAddCommGroup _
    letI : NormedSpace ℝ (injectiveTensor Γ) := Submodule.normedSpace _
    exact compact_of_bound (V := injectiveTensor Γ) (ι := Γ × Γ) m (fun s c => norm_bound s c)
  · rw [Submodule.dense_iff_topologicalClosure_eq_top]
    let S := (Submodule.span ℝ K).topologicalClosure
    let U := S.map (injectiveTensor Γ).subtype
    have hclosed : IsClosed (U : Set (HilbertL2 Γ →L[ℝ] HilbertL2 Γ)) :=
      ((injectiveTensor Γ).isClosedEmbedding_subtype (Submodule.isClosed_topologicalClosure _)).isClosedMap _
        (Submodule.isClosed_topologicalClosure _)
    have hm (i j : Γ) : rankOne ℝ (b Γ i) (b Γ j) ∈ U := by
      exact ⟨m (i,j), Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_insert_of_mem _ ⟨(i,j), rfl⟩)), rfl⟩
    have hall (x y : HilbertL2 Γ) : rankOne ℝ x y ∈ U := by
      have h₁ (i : Γ) : rankOne ℝ (b Γ i) y ∈ U :=
        extend_basis U hclosed (rankOne ℝ (b Γ i)) (hm i) y
      let R : HilbertL2 Γ →L[ℝ] HilbertL2 Γ →L[ℝ] (HilbertL2 Γ →L[ℝ] HilbertL2 Γ) := rankOne ℝ
      exact extend_basis U hclosed (R.flip y) h₁ x
    have hle : injectiveTensor Γ ≤ U :=
      Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr (by rintro _ ⟨⟨x,y⟩, rfl⟩; exact hall y x)) hclosed
    apply top_unique
    intro z _
    obtain ⟨z', hz', he⟩ := hle z.property
    exact (Subtype.ext he : z' = z) ▸ hz'
