import OMAStatements.S_mo_446865

open OMA.S_mo_446865
open Set Filter Topology Function
open scoped symmDiff InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_446865.main := by
  classical
  intro H X _ _ _ _ _ _ A Γ T μ hΓ hclosed hμ M hM hdis
  choose K hK hm hval using fun n => hμ (M n) (hM n)
  obtain ⟨U, hU, hmU, hvalU⟩ := hμ (⋃ n, M n) (MeasurableSet.iUnion hM)
  let D := ((Γ T ⁻¹' (⋃ n, M n)) ∆ U) ∪ ⋃ n, (Γ T ⁻¹' M n) ∆ K n
  have hd : Dense Dᶜ := dense_of_mem_residual (hmU.union (isMeagre_iUnion hm))
  have agree {B C : Set X} {x : X} (h : x ∉ B ∆ C) : x ∈ B ↔ x ∈ C := by
    simp only [Set.mem_symmDiff] at h
    tauto
  have ei {x : X} (hx : x ∈ Dᶜ) (n : ℕ) : Γ T x ∈ M n ↔ x ∈ K n :=
    agree fun h => hx (Or.inr (mem_iUnion.mpr ⟨n, h⟩))
  have eu {x : X} (hx : x ∈ Dᶜ) : Γ T x ∈ (⋃ n, M n) ↔ x ∈ U :=
    agree fun h => hx (Or.inl h)
  have subU (n : ℕ) : K n ⊆ U := by
    intro x hx
    by_contra h
    obtain ⟨y, ⟨hy, hyU⟩, hyD⟩ :=
      hd.inter_open_nonempty (K n ∩ Uᶜ) ((hK n).2.inter hU.1.isOpen_compl) ⟨x, hx, h⟩
    exact hyU ((eu hyD).mp (mem_iUnion.mpr ⟨n, (ei hyD n).mpr hy⟩))
  have cover : U ⊆ closure (⋃ n, K n) := by
    intro x hx
    by_contra h
    obtain ⟨y, ⟨hy, hyK⟩, hyD⟩ := hd.inter_open_nonempty (U ∩ (closure (⋃ n, K n))ᶜ)
      (hU.2.inter isClosed_closure.isOpen_compl) ⟨x, hx, h⟩
    obtain ⟨n, hn⟩ := mem_iUnion.mp ((eu hyD).mpr hy)
    exact hyK (subset_closure (mem_iUnion.mpr ⟨n, (ei hyD n).mp hn⟩))
  have disK {i j : ℕ} (hij : i ≠ j) : Disjoint (K i) (K j) := by
    refine Set.disjoint_left.mpr fun x hi hj => ?_
    obtain ⟨y, ⟨yi, yj⟩, hy⟩ :=
      hd.inter_open_nonempty (K i ∩ K j) ((hK i).2.inter (hK j).2) ⟨x, hi, hj⟩
    exact Set.disjoint_left.mp (hdis hij) ((ei hy i).mpr yi) ((ei hy j).mpr yj)
  let P (n : ℕ) := μ (M n)
  let W := μ (⋃ n, M n)
  have vp (n) (x) : Γ (P n) x = (K n).indicator (fun _ => (1 : ℂ)) x := hval n x
  have vw (x) : Γ W x = U.indicator (fun _ => (1 : ℂ)) x := hvalU x
  have proj (n) : IsStarProjection (P n) := by
    refine isStarProjection_iff'.mpr ⟨hΓ ?_, hΓ ?_⟩ <;> ext x <;>
      simp only [map_mul, map_star, ContinuousMap.mul_apply, ContinuousMap.star_apply, vp] <;>
      by_cases hx : x ∈ K n <;> simp [Set.indicator, hx]
  have prod0 {i j : ℕ} (hij : i ≠ j) : P i * P j = 0 := by
    apply hΓ
    ext x
    simp only [map_mul, ContinuousMap.mul_apply, vp, map_zero, ContinuousMap.zero_apply]
    by_cases hi : x ∈ K i
    · simp [Set.indicator, hi, Set.disjoint_left.mp (disK hij) hi]
    · simp [Set.indicator, hi]
  have prodW (n) : P n * W = P n := by
    apply hΓ
    ext x
    simp only [map_mul, ContinuousMap.mul_apply, vp, vw]
    by_cases hx : x ∈ K n
    · simp [Set.indicator, hx, subU n hx]
    · simp [Set.indicator, hx]
  let B (s : Finset ℕ) := ∑ n ∈ s, P n
  have bproj (s) : IsStarProjection (B s) := by
    induction s using Finset.induction_on with
    | empty => simp [B]
    | insert n s hn ih =>
      rw [show B (insert n s) = P n + B s by simp [B, hn]]
      refine (proj n).add ih ?_
      simp only [B, Finset.mul_sum]
      exact Finset.sum_eq_zero fun j hj => prod0 (fun h => hn (h ▸ hj))
  have bnorm (s) : ‖A.subtype (B s)‖ ≤ 1 := ((bproj s).map A.subtype).norm_le
  have bs (s) (v : H) : A.subtype (B s) v = ∑ i ∈ s, A.subtype (P i) v := by
    simp [B, map_sum, sum_apply]
  let R (n : ℕ) := LinearMap.range (A.subtype (P n)).toLinearMap
  have ortho : OrthogonalFamily ℂ (fun n => R n) (fun n => (R n).subtypeₗᵢ) := by
    intro i j hij a b
    obtain ⟨u, hu⟩ := a.property
    obtain ⟨v, hv⟩ := b.property
    change inner ℂ (a : H) (b : H) = 0
    rw [← hu, ← hv]
    change inner ℂ (A.subtype (P i) u) (A.subtype (P j) v) = 0
    have hstar : star (A.subtype (P i)) = A.subtype (P i) :=
      ((proj i).map A.subtype).isSelfAdjoint.star_eq
    rw [← hstar, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
    change inner ℂ u (A.subtype (P i * P j) v) = 0
    simp [prod0 hij]
  have hs (v : H) : Summable (fun n => A.subtype (P n) v) := by
    let w (n : ℕ) : R n := ⟨A.subtype (P n) v, ⟨v, rfl⟩⟩
    refine (ortho.summable_iff_norm_sq_summable w).mpr ?_
    refine summable_of_sum_le (c := ‖v‖ ^ 2) (fun n => sq_nonneg _) fun s => ?_
    rw [← ortho.norm_sum w s]
    change ‖∑ i ∈ s, A.subtype (P i) v‖ ^ 2 ≤ ‖v‖ ^ 2
    rw [← bs]
    exact pow_le_pow_left₀ (norm_nonneg _) ((A.subtype (B s)).le_of_opNorm_le (bnorm s) v |>.trans (by simp)) _
  let f (v : H) := ∑' n, A.subtype (P n) v
  let S (k : ℕ) := B (Finset.range k)
  have ht (v : H) : Tendsto (fun k => A.subtype (S k) v) atTop (𝓝 (f v)) := by
    simpa only [S, bs] using (hs v).hasSum.tendsto_sum_nat
  let Q₀ := ContinuousLinearMap.ofTendstoOfBoundedRange f (fun k => A.subtype (S k))
    (tendsto_pi_nhds.mpr ht) (isBounded_iff_forall_norm_le.mpr ⟨1, by
      rintro _ ⟨k, rfl⟩
      exact bnorm _⟩)
  let Q : A := ⟨Q₀, hclosed S Q₀ ht⟩
  have qW : Q * W = Q := by
    apply Subtype.ext
    ext v
    change f (A.subtype W v) = f v
    apply tendsto_nhds_unique (ht (A.subtype W v))
    convert ht v using 1
    ext k
    have h : S k * W = S k := by simp [S, B, Finset.sum_mul, prodW]
    exact congrArg (fun a : A => A.subtype a v) h
  have qP (n) : Q * P n = P n := by
    apply Subtype.ext
    ext v
    change f (A.subtype (P n) v) = A.subtype (P n) v
    apply tendsto_nhds_unique (ht (A.subtype (P n) v))
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop n] with k hk
    have h : S k * P n = P n := by
      rw [show S k = ∑ i ∈ Finset.range k, P i from rfl, Finset.sum_mul,
        Finset.sum_eq_single_of_mem n (Finset.mem_range.mpr hk) (fun i _ hi => prod0 hi)]
      exact (proj n).isIdempotentElem
    exact (congrArg (fun a : A => A.subtype a v) h).symm
  have hQ : Q = W := by
    apply hΓ
    ext x
    by_cases hx : x ∈ U
    · have hc : closure (⋃ n, K n) ⊆ {y | Γ Q y = 1} := by
        refine closure_minimal ?_ (isClosed_eq (Γ Q).continuous continuous_const)
        intro y hy
        obtain ⟨n, hn⟩ := mem_iUnion.mp hy
        have h := congrArg (fun a : A => Γ a y) (qP n)
        simpa [map_mul, vp, Set.indicator, hn] using h
      simpa [vw, Set.indicator, hx] using hc (cover hx)
    · have h := congrArg (fun a : A => Γ a x) qW
      simpa [map_mul, vw, Set.indicator, hx] using h.symm
  have hv (v : H) : HasSum (fun n => A.subtype (P n) v) (A.subtype W v) := by
    rw [← hQ]
    exact (hs v).hasSum
  refine ⟨hv, ?_, ?_⟩
  · intro L hL
    ext v
    exact tendsto_nhds_unique (hL v) (hv v).tendsto_sum_nat
  · intro L hL
    have heq : L = W := by
      apply Subtype.ext
      ext v
      exact tendsto_nhds_unique (hL v) (hv v).tendsto_sum_nat
    exact ⟨U, hU, hmU, heq.symm ▸ hvalU⟩
