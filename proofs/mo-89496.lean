import OMAStatements.S_mo_89496
import Mathlib

namespace OMA.X_mo_89496

open OMA.S_mo_89496
open scoped lp InnerProductSpace

lemma positive_span {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (T : E →L[ℝ] E) (b : HilbertBasis ι ℝ E) (a : ι → ℝ)
    (hT : IsSelfAdjoint T) (ha : ∀ i, T (b i) = a i • b i) :
    (Submodule.span ℝ (b '' {i | 0 < a i})).topologicalClosure = positiveSpace T := by
  let P := Submodule.span ℝ (b '' {i | 0 < a i})
  let Q := ⨆ x : {x : ℝ // 0 < x},
    LinearMap.ker (T.toLinearMap - (x : ℝ) • LinearMap.id)
  change P.topologicalClosure = Q.topologicalClosure
  apply le_antisymm
  · apply Submodule.topologicalClosure_mono
    apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    exact (le_iSup (fun x : {x : ℝ // 0 < x} =>
      LinearMap.ker (T.toLinearMap - (x : ℝ) • LinearMap.id)) ⟨a i, hi⟩)
      (LinearMap.mem_ker.mpr (sub_eq_zero.mpr (ha i)))
  · change closure (Q : Set E) ⊆ (P.topologicalClosure : Set E)
    apply closure_minimal
    · change Q ≤ P.topologicalClosure
      apply iSup_le
      intro r x hx
      have he : T x = (r : ℝ) • x := sub_eq_zero.mp (LinearMap.mem_ker.mp hx)
      have hs (i : ι) (hi : ¬ 0 < a i) : b.repr x i = 0 := by
        rw [b.repr_apply_apply]
        have hd := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hT) (b i) x
        rw [show T.toLinearMap (b i) = a i • b i from ha i,
          show T.toLinearMap x = (r : ℝ) • x from he, real_inner_smul_left, real_inner_smul_right] at hd
        have hn : a i - (r : ℝ) ≠ 0 := sub_ne_zero.mpr (ne_of_lt (lt_of_le_of_lt (le_of_not_gt hi) r.property))
        exact (mul_eq_zero.mp (show (a i - (r : ℝ)) * ⟪b i, x⟫_ℝ = 0 by linarith)).resolve_left hn
      change x ∈ closure (P : Set E)
      apply mem_closure_of_tendsto (b.hasSum_repr x)
      apply Filter.Eventually.of_forall
      intro s
      apply P.sum_mem
      intro i _
      by_cases hi : 0 < a i
      · exact P.smul_mem _ (Submodule.subset_span ⟨i, hi, rfl⟩)
      · simp [hs i hi]
    · exact P.isClosed_topologicalClosure

lemma coordinate_span {x : ℓ²(ℕ, ℝ)}
    (hx : x ∈ Submodule.span ℝ (Set.range fun n : ℕ => lp.single 2 n (1 : ℝ))) :
    ∃ s : Finset ℕ, ∀ i ∉ s, x i = 0 := by
  classical
  induction hx using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨n, rfl⟩ := hv
    exact ⟨{n}, fun i hi => lp.single_apply_ne _ _ _ (by simpa using hi)⟩
  | zero => exact ⟨∅, fun _ _ => rfl⟩
  | add v w _ _ ihv ihw =>
    obtain ⟨s, hs⟩ := ihv
    obtain ⟨t, ht⟩ := ihw
    refine ⟨s ∪ t, fun i hi => ?_⟩
    change v i + w i = 0
    rw [hs i (fun hi' => hi (Finset.mem_union_left _ hi')),
      ht i (fun hi' => hi (Finset.mem_union_right _ hi')), add_zero]
  | smul a v _ ih =>
    obtain ⟨s, hs⟩ := ih
    exact ⟨s, fun i hi => show a • v i = 0 by rw [hs i hi, smul_zero]⟩

lemma different_spans :
    ∃ (ι κ : Type) (b : HilbertBasis ι ℝ ℓ²(ℕ, ℝ)) (b' : HilbertBasis κ ℝ ℓ²(ℕ, ℝ)),
      Submodule.span ℝ (Set.range b) ≠ Submodule.span ℝ (Set.range b') := by
  classical
  let b : HilbertBasis ℕ ℝ ℓ²(ℕ, ℝ) := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ _)
  have hb (n : ℕ) : b n = lp.single 2 n (1 : ℝ) := by
    rw [← b.repr_symm_single]
    rfl
  have hmem : Memℓp (fun n : ℕ => (1 / 2 : ℝ) ^ n) 2 := by
    apply memℓp_gen
    have hsum := summable_geometric_of_norm_lt_one (x := (1 / 2 : ℝ) ^ 2) (by norm_num)
    refine hsum.congr fun n => ?_
    change ((1 / 2 : ℝ) ^ 2) ^ n = ‖(1 / 2 : ℝ) ^ n‖ ^ (2 : ℝ)
    simp only [Real.rpow_two, norm_pow, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    rw [← pow_mul, Nat.mul_comm 2 n, pow_mul]
  let x : ℓ²(ℕ, ℝ) := ⟨_, hmem⟩
  have hx (n : ℕ) : x n ≠ 0 := pow_ne_zero _ (by norm_num)
  have hx0 : x ≠ 0 := fun h => hx 0 (by rw [h]; rfl)
  let v : ℓ²(ℕ, ℝ) := (‖x‖⁻¹ : ℝ) • x
  have hv (n : ℕ) : v n ≠ 0 := mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hx0)) (hx n)
  have hn : ‖v‖ = 1 := norm_smul_inv_norm hx0
  have ho : Orthonormal ℝ ((↑) : ({v} : Set ℓ²(ℕ, ℝ)) → ℓ²(ℕ, ℝ)) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hi : (i : ℓ²(ℕ, ℝ)) = v := i.property
    have hj : (j : ℓ²(ℕ, ℝ)) = v := j.property
    rw [hi, hj, if_pos (Subtype.ext (hi.trans hj.symm)), real_inner_self_eq_norm_sq, hn, one_pow]
  obtain ⟨s, b', hs, hb'⟩ := ho.exists_hilbertBasis_extension
  refine ⟨ℕ, s, b, b', fun he => ?_⟩
  have hv' : v ∈ Submodule.span ℝ (Set.range b') := Submodule.subset_span
    ⟨⟨v, hs (Set.mem_singleton v)⟩, congrFun hb' _⟩
  have hq : v ∈ Submodule.span ℝ (Set.range fun n : ℕ => lp.single 2 n (1 : ℝ)) := by
    rw [← funext hb, he]
    exact hv'
  obtain ⟨t, ht⟩ := coordinate_span hq
  obtain ⟨i, hi⟩ := Infinite.exists_notMem_finset t
  exact hv i (ht i hi)

end OMA.X_mo_89496

open OMA.X_mo_89496

theorem OMA.solution : type_of% @OMA.S_mo_89496.main := by
  exact ⟨fun _ _ _ _ _ => positive_span, different_spans⟩
