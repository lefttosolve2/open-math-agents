import OMAStatements.S_mo_398376

namespace OMA.Mo398376

open OMA.S_mo_398376 Filter Topology
open scoped ENNReal

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨one_le_two⟩

/-! ### Part 1: Left regular representation and groupoid C*-algebra generators -/

private lemma lp_norm_sq_eq_tsum {H : Type} (ξ : l2 H) :
    ‖ξ‖ ^ 2 = ∑' g : H, ‖ξ g‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) ξ
  simpa [ENNReal.toReal_ofNat, Real.rpow_two] using h

private lemma summable_norm_sq_lp {H : Type} (ξ : l2 H) :
    Summable (fun g : H => ‖ξ g‖ ^ 2) := by
  have hmem := lp.memℓp ξ
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)] at hmem
  simpa [ENNReal.toReal_ofNat, Real.rpow_two] using hmem

private lemma memℓp_comp_mulLeft {H : Type} [Group H] (h : H) (ξ : l2 H) :
    Memℓp (fun g : H => ξ (h⁻¹ * g)) 2 := by
  have hmem : Memℓp (fun g : H => ξ g) 2 := lp.memℓp ξ
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)] at hmem ⊢
  exact (Equiv.summable_iff (Equiv.mulLeft h⁻¹)).mpr hmem

private noncomputable def leftRegFun {H : Type} [Group H] (h : H) (ξ : l2 H) : l2 H :=
  ⟨fun g => ξ (h⁻¹ * g), memℓp_comp_mulLeft h ξ⟩

private lemma leftRegFun_apply {H : Type} [Group H] (h : H) (ξ : l2 H) (g : H) :
    leftRegFun h ξ g = ξ (h⁻¹ * g) := rfl

private lemma leftRegFun_norm {H : Type} [Group H] (h : H) (ξ : l2 H) :
    ‖leftRegFun h ξ‖ = ‖ξ‖ := by
  have hsq : ‖leftRegFun h ξ‖ ^ 2 = ‖ξ‖ ^ 2 := by
    rw [lp_norm_sq_eq_tsum (leftRegFun h ξ), lp_norm_sq_eq_tsum ξ]
    exact Equiv.tsum_eq (Equiv.mulLeft h⁻¹) (fun g => ‖ξ g‖ ^ 2)
  nlinarith [norm_nonneg (leftRegFun h ξ), norm_nonneg ξ]

private noncomputable def leftReg {H : Type} [Group H] (h : H) : l2 H →L[ℂ] l2 H :=
  ({ toFun := leftRegFun h
     map_add' := fun ξ η => by ext g; rfl
     map_smul' := fun c ξ => by ext g; rfl
     norm_map' := leftRegFun_norm h } : l2 H →ₗᵢ[ℂ] l2 H).toContinuousLinearMap

private lemma leftReg_apply {H : Type} [Group H] (h : H) (ξ : l2 H) (g : H) :
    leftReg h ξ g = ξ (h⁻¹ * g) := rfl

private lemma leftReg_norm_apply {H : Type} [Group H] (h : H) (ξ : l2 H) :
    ‖leftReg h ξ‖ = ‖ξ‖ :=
  leftRegFun_norm h ξ

private lemma leftReg_one {H : Type} [Group H] : leftReg (1 : H) = 1 := by
  ext ξ g
  simp [leftReg_apply]

private lemma leftReg_mul {H : Type} [Group H] (h₁ h₂ : H) :
    leftReg (h₁ * h₂) = leftReg h₁ * leftReg h₂ := by
  ext ξ g
  simp [leftReg_apply, mul_assoc]

private lemma leftReg_star {H : Type} [Group H] (h : H) :
    star (leftReg h) = leftReg h⁻¹ := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro ξ η
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  simp only [leftReg_apply, inv_inv]
  have h1 := Equiv.tsum_eq (Equiv.mulLeft h⁻¹) (fun g => inner ℂ (ξ (h * g)) (η g))
  simpa [mul_assoc] using h1.symm

private lemma leftReg_norm {H : Type} [Group H] (h : H) : ‖leftReg h‖ = 1 := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ => ?_
    rw [one_mul, leftReg_norm_apply]
  · classical
    let e : l2 H := lp.single 2 (1 : H) (1 : ℂ)
    have he : ‖e‖ = 1 := by simp [e, lp.norm_single]
    have hle := ContinuousLinearMap.le_opNorm (leftReg h) e
    rw [leftReg_norm_apply, he, mul_one] at hle
    exact hle

private def bisection {H : Type} (h : H) (N : ℕ) : Set (H ⊕ ℕ) :=
  {Sum.inl h} ∪ {x | ∃ k : ℕ, N ≤ k ∧ x = Sum.inr k}

private lemma isOpen_bisection {H : Type} (h : H) (N : ℕ) :
    @IsOpen (H ⊕ ℕ) (groupoidTopology H) (bisection h N) :=
  TopologicalSpace.isOpen_generateFrom_of_mem (Or.inl ⟨h, N, rfl⟩)

private lemma isOpen_singleton_inr {H : Type} (k : ℕ) :
    @IsOpen (H ⊕ ℕ) (groupoidTopology H) {Sum.inr k} :=
  TopologicalSpace.isOpen_generateFrom_of_mem (Or.inr ⟨k, rfl⟩)

private lemma mem_bisection_of_isOpen {H : Type} (h : H) {W : Set (H ⊕ ℕ)}
    (hW : @IsOpen (H ⊕ ℕ) (groupoidTopology H) W) (hmem : Sum.inl h ∈ W) :
    ∃ N : ℕ, bisection h N ⊆ W := by
  let _ : TopologicalSpace (H ⊕ ℕ) := groupoidTopology H
  induction hW with
  | basic U hU =>
    rcases hU with ⟨h', N, rfl⟩ | ⟨k, rfl⟩
    · rcases hmem with hEq | ⟨k, _, hEq⟩
      · have hh : h = h' := Sum.inl.inj hEq
        subst hh
        exact ⟨N, Set.Subset.rfl⟩
      · cases hEq
    · cases hmem
  | univ => exact ⟨0, Set.subset_univ _⟩
  | inter U V _ _ ihU ihV =>
    rcases ihU hmem.1 with ⟨N₁, hN₁⟩
    rcases ihV hmem.2 with ⟨N₂, hN₂⟩
    refine ⟨max N₁ N₂, fun x hx => ⟨hN₁ ?_, hN₂ ?_⟩⟩
    · rcases hx with rfl | ⟨k, hk, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨k, le_trans (le_max_left _ _) hk, rfl⟩
    · rcases hx with rfl | ⟨k, hk, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨k, le_trans (le_max_right _ _) hk, rfl⟩
  | sUnion S _ ihS =>
    rcases hmem with ⟨U, hUS, hUmem⟩
    rcases ihS U hUS hUmem with ⟨N, hN⟩
    exact ⟨N, Set.Subset.trans hN (Set.subset_sUnion_of_mem hUS)⟩

private lemma bisection_t2 {H : Type} (h : H) :
    letI : TopologicalSpace (H ⊕ ℕ) := groupoidTopology H
    T2Space (bisection h 0) := by
  let _ : TopologicalSpace (H ⊕ ℕ) := groupoidTopology H
  refine ⟨fun x y hxy => ?_⟩
  rcases x with ⟨x, hx⟩
  rcases y with ⟨y, hy⟩
  have hxy' : x ≠ y := fun heq => hxy (Subtype.ext heq)
  rcases hx with rfl | ⟨kx, _, rfl⟩ <;> rcases hy with rfl | ⟨ky, _, rfl⟩
  · exact (hxy' rfl).elim
  · refine ⟨Subtype.val ⁻¹' bisection h (ky + 1), Subtype.val ⁻¹' {Sum.inr ky},
      (isOpen_bisection h (ky + 1)).preimage continuous_subtype_val,
      (isOpen_singleton_inr ky).preimage continuous_subtype_val,
      Or.inl rfl, rfl, ?_⟩
    rw [Set.disjoint_iff]
    rintro ⟨z, _⟩ ⟨hz1, hz2⟩
    have hzk : z = Sum.inr ky := hz2
    subst hzk
    rcases hz1 with hEq | ⟨m, hm, hEq⟩
    · cases hEq
    · have : ky = m := Sum.inr.inj hEq
      omega
  · refine ⟨Subtype.val ⁻¹' {Sum.inr kx}, Subtype.val ⁻¹' bisection h (kx + 1),
      (isOpen_singleton_inr kx).preimage continuous_subtype_val,
      (isOpen_bisection h (kx + 1)).preimage continuous_subtype_val,
      rfl, Or.inl rfl, ?_⟩
    rw [Set.disjoint_iff]
    rintro ⟨z, _⟩ ⟨hz1, hz2⟩
    have hzk : z = Sum.inr kx := hz1
    subst hzk
    rcases hz2 with hEq | ⟨m, hm, hEq⟩
    · cases hEq
    · have : kx = m := Sum.inr.inj hEq
      omega
  · have hkne : kx ≠ ky := fun heq => hxy' (congrArg Sum.inr heq)
    refine ⟨Subtype.val ⁻¹' {Sum.inr kx}, Subtype.val ⁻¹' {Sum.inr ky},
      (isOpen_singleton_inr kx).preimage continuous_subtype_val,
      (isOpen_singleton_inr ky).preimage continuous_subtype_val,
      rfl, rfl, ?_⟩
    rw [Set.disjoint_iff]
    rintro ⟨z, _⟩ ⟨hz1, hz2⟩
    have h1 : z = Sum.inr kx := hz1
    have h2 : z = Sum.inr ky := hz2
    exact hkne (Sum.inr.inj (h1.symm.trans h2))

private lemma bisection_compact {H : Type} (h : H) :
    letI : TopologicalSpace (H ⊕ ℕ) := groupoidTopology H
    CompactSpace (bisection h 0) := by
  let _ : TopologicalSpace (H ⊕ ℕ) := groupoidTopology H
  rw [← isCompact_univ_iff, isCompact_iff_finite_subcover]
  intro ι U hU hcov
  have hmem0 : (⟨Sum.inl h, Or.inl rfl⟩ : bisection h 0) ∈ ⋃ i, U i :=
    hcov (Set.mem_univ _)
  rcases Set.mem_iUnion.mp hmem0 with ⟨i₀, hi₀⟩
  rcases isOpen_induced_iff.mp (hU i₀) with ⟨W, hWopen, hWeq⟩
  have hWmem : Sum.inl h ∈ W := by
    have : (⟨Sum.inl h, Or.inl rfl⟩ : bisection h 0) ∈ Subtype.val ⁻¹' W := by
      rwa [hWeq]
    exact this
  rcases mem_bisection_of_isOpen h hWopen hWmem with ⟨N, hN⟩
  have hpick : ∀ k : Fin N, ∃ i : ι, (⟨Sum.inr k.1, Or.inr ⟨k.1, Nat.zero_le _, rfl⟩⟩ :
      bisection h 0) ∈ U i := fun k => Set.mem_iUnion.mp (hcov (Set.mem_univ _))
  classical
  choose f hf using hpick
  refine ⟨insert i₀ (Finset.univ.image f), fun x _ => ?_⟩
  rcases x with ⟨x, hx⟩
  rcases hx with rfl | ⟨k, _, rfl⟩
  · exact Set.mem_biUnion (Finset.mem_insert_self _ _) hi₀
  · by_cases hk : N ≤ k
    · refine Set.mem_biUnion (Finset.mem_insert_self _ _) ?_
      rw [← hWeq]
      exact hN (Or.inr ⟨k, hk, rfl⟩)
    · have hklt : k < N := Nat.lt_of_not_ge hk
      refine Set.mem_biUnion
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem f (Finset.mem_univ ⟨k, hklt⟩))) ?_
      exact hf ⟨k, hklt⟩

private lemma isClosed_reducedGroupoidCStar {H : Type} [Group H] :
    IsClosed (ReducedGroupoidCStar H :
      Set ((l2 H →L[ℂ] l2 H) × BoundedContinuousFunction ℕ ℂ)) :=
  StarSubalgebra.isClosed_topologicalClosure _

private lemma mem_reducedGroupoidCStar_gen {H : Type} [Group H] (h : H) :
    ((leftReg h, (1 : BoundedContinuousFunction ℕ ℂ)) :
      (l2 H →L[ℂ] l2 H) × BoundedContinuousFunction ℕ ℂ) ∈ ReducedGroupoidCStar H := by
  classical
  let _ : TopologicalSpace (H ⊕ ℕ) := groupoidTopology H
  let U : Set (H ⊕ ℕ) := bisection h 0
  let f : H ⊕ ℕ → ℂ := fun x => if x ∈ U then 1 else 0
  have hgen : IsConnesGenerator H f := by
    refine ⟨U, isOpen_bisection h 0, bisection_t2 h, ?_, ?_, ?_⟩
    · have hconst : (fun x : U => f x.1) = fun _ => (1 : ℂ) := by
        ext x; simp [f, x.2]
      rw [hconst]
      exact continuous_const
    · have : CompactSpace U := bisection_compact h
      exact HasCompactSupport.of_compactSpace _
    · intro x hx
      simp [f, hx]
  have hrep : IsGroupoidRegRep f (leftReg h, (1 : BoundedContinuousFunction ℕ ℂ)) := by
    refine ⟨fun ξ g => ?_, fun k => ?_⟩
    · have hEq : (fun a : H => f (Sum.inl a) * ξ (a⁻¹ * g)) =
          fun a : H => if a = h then ξ (h⁻¹ * g) else 0 := by
        ext a
        by_cases ha : a = h
        · subst ha
          have : Sum.inl a ∈ U := Or.inl rfl
          simp [f, this]
        · have : Sum.inl a ∉ U := by
            rintro (h1 | ⟨k, _, h1⟩)
            · exact ha (Sum.inl.inj h1)
            · cases h1
          simp [f, this, ha]
      rw [hEq, tsum_ite_eq]
      rfl
    · have hk : Sum.inr k ∈ U := Or.inr ⟨k, Nat.zero_le _, rfl⟩
      simp [f, hk]
  exact StarSubalgebra.le_topologicalClosure _
    (StarAlgebra.subset_adjoin ℂ _ ⟨f, hgen, hrep⟩)

/-! ### Part 2: Reiter's P2 condition implies amenability -/

private def HasReiterP2 (H : Type) [Group H] : Prop :=
  ∀ (F : Finset H) (ε : ℝ), 0 < ε →
    ∃ ξ : l2 H, ‖ξ‖ = 1 ∧ ∀ h ∈ F, ‖leftReg h ξ - ξ‖ < ε

private lemma summable_mul_bounded {H : Type} (ξ : l2 H) (f : H → ℝ)
    (hf : BddAbove (Set.range (fun x => |f x|))) :
    Summable (fun g : H => ‖ξ g‖ ^ 2 * f g) := by
  rcases hf with ⟨C, hC⟩
  refine Summable.of_norm_bounded (g := fun g => max C 0 * ‖ξ g‖ ^ 2)
    ((summable_norm_sq_lp ξ).mul_left (max C 0)) fun g => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), mul_comm]
  exact mul_le_mul_of_nonneg_right (le_trans (hC ⟨g, rfl⟩) (le_max_left _ _)) (sq_nonneg _)

private lemma tsum_abs_sub_sq_le {H : Type} [Group H] (h : H) (ξ : l2 H) :
    ∑' g : H, |‖ξ (h⁻¹ * g)‖ ^ 2 - ‖ξ g‖ ^ 2| ≤
      2 * ‖ξ‖ * ‖leftReg h ξ - ξ‖ := by
  have hS1 : Summable (fun g : H => ‖ξ (h⁻¹ * g)‖ ^ 2) :=
    summable_norm_sq_lp (leftReg h ξ)
  have hS2 : Summable (fun g : H => ‖ξ g‖ ^ 2) := summable_norm_sq_lp ξ
  have hSd : Summable (fun g : H => ‖ξ (h⁻¹ * g) - ξ g‖ ^ 2) :=
    summable_norm_sq_lp (leftReg h ξ - ξ)
  have hpoint : ∀ g : H,
      |‖ξ (h⁻¹ * g)‖ ^ 2 - ‖ξ g‖ ^ 2| ≤
        ‖ξ (h⁻¹ * g) - ξ g‖ * (‖ξ (h⁻¹ * g)‖ + ‖ξ g‖) := by
    intro g
    have hfac : ‖ξ (h⁻¹ * g)‖ ^ 2 - ‖ξ g‖ ^ 2 =
        (‖ξ (h⁻¹ * g)‖ - ‖ξ g‖) * (‖ξ (h⁻¹ * g)‖ + ‖ξ g‖) := by ring
    rw [hfac, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le _ _)
      (add_nonneg (norm_nonneg _) (norm_nonneg _))
  have hcs_fin : ∀ s : Finset H,
      ∑ g ∈ s, |‖ξ (h⁻¹ * g)‖ ^ 2 - ‖ξ g‖ ^ 2| ≤
        2 * ‖ξ‖ * ‖leftReg h ξ - ξ‖ := by
    intro s
    have h1 : ∑ g ∈ s, |‖ξ (h⁻¹ * g)‖ ^ 2 - ‖ξ g‖ ^ 2| ≤
        ∑ g ∈ s, ‖ξ (h⁻¹ * g) - ξ g‖ * (‖ξ (h⁻¹ * g)‖ + ‖ξ g‖) :=
      Finset.sum_le_sum fun g _ => hpoint g
    have h2 : (∑ g ∈ s, ‖ξ (h⁻¹ * g) - ξ g‖ * (‖ξ (h⁻¹ * g)‖ + ‖ξ g‖)) ^ 2 ≤
        (∑ g ∈ s, ‖ξ (h⁻¹ * g) - ξ g‖ ^ 2) *
          (∑ g ∈ s, (‖ξ (h⁻¹ * g)‖ + ‖ξ g‖) ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq s _ _
    have h3 : ∑ g ∈ s, ‖ξ (h⁻¹ * g) - ξ g‖ ^ 2 ≤ ‖leftReg h ξ - ξ‖ ^ 2 := by
      rw [lp_norm_sq_eq_tsum (leftReg h ξ - ξ)]
      exact hSd.sum_le_tsum s (fun g _ => sq_nonneg _)
    have h4 : ∑ g ∈ s, (‖ξ (h⁻¹ * g)‖ + ‖ξ g‖) ^ 2 ≤ (2 * ‖ξ‖) ^ 2 := by
      have h4a : ∑ g ∈ s, (‖ξ (h⁻¹ * g)‖ + ‖ξ g‖) ^ 2 ≤
          2 * (∑ g ∈ s, ‖ξ (h⁻¹ * g)‖ ^ 2) + 2 * (∑ g ∈ s, ‖ξ g‖ ^ 2) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun g _ => ?_
        nlinarith [sq_nonneg (‖ξ (h⁻¹ * g)‖ - ‖ξ g‖)]
      have h4b : ∑ g ∈ s, ‖ξ (h⁻¹ * g)‖ ^ 2 ≤ ‖ξ‖ ^ 2 := by
        rw [← leftReg_norm_apply h ξ, lp_norm_sq_eq_tsum (leftReg h ξ)]
        exact hS1.sum_le_tsum s (fun g _ => sq_nonneg _)
      have h4c : ∑ g ∈ s, ‖ξ g‖ ^ 2 ≤ ‖ξ‖ ^ 2 := by
        rw [lp_norm_sq_eq_tsum ξ]
        exact hS2.sum_le_tsum s (fun g _ => sq_nonneg _)
      nlinarith
    have h5 : (∑ g ∈ s, ‖ξ (h⁻¹ * g) - ξ g‖ * (‖ξ (h⁻¹ * g)‖ + ‖ξ g‖)) ^ 2 ≤
        (2 * ‖ξ‖ * ‖leftReg h ξ - ξ‖) ^ 2 := by
      have hm := mul_le_mul h3 h4
        (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
      nlinarith
    have h6 : ∑ g ∈ s, ‖ξ (h⁻¹ * g) - ξ g‖ * (‖ξ (h⁻¹ * g)‖ + ‖ξ g‖) ≤
        2 * ‖ξ‖ * ‖leftReg h ξ - ξ‖ := by
      nlinarith [Finset.sum_nonneg (s := s) (f := fun g =>
        ‖ξ (h⁻¹ * g) - ξ g‖ * (‖ξ (h⁻¹ * g)‖ + ‖ξ g‖))
        (fun _ _ => mul_nonneg (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))),
        mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (norm_nonneg ξ))
          (norm_nonneg (leftReg h ξ - ξ))]
    exact le_trans h1 h6
  have hSabs : Summable (fun g : H => |‖ξ (h⁻¹ * g)‖ ^ 2 - ‖ξ g‖ ^ 2|) :=
    summable_of_sum_le (fun _ => abs_nonneg _) hcs_fin
  exact hSabs.tsum_le_of_sum_le hcs_fin

private lemma isAmenable_of_hasReiterP2 {H : Type} [Group H] (hP2 : HasReiterP2 H) :
    IsAmenable H := by
  classical
  let ι := {p : Finset H × ℝ // 0 < p.2}
  have hι_ne : Nonempty ι := ⟨⟨(∅, 1), zero_lt_one⟩⟩
  let ℱ : Filter ι := ⨅ p₀ : ι, 𝓟 {p : ι | p₀.1.1 ⊆ p.1.1 ∧ p.1.2 ≤ p₀.1.2}
  have hℱ_neBot : ℱ.NeBot := by
    refine Filter.iInf_neBot_of_directed' ?_ (fun p₀ => Filter.principal_neBot_iff.mpr
      ⟨p₀, Set.Subset.rfl, le_rfl⟩)
    intro p₁ p₂
    let q : ι := ⟨(p₁.1.1 ∪ p₂.1.1, min p₁.1.2 p₂.1.2), lt_min p₁.2 p₂.2⟩
    refine ⟨q, ?_, ?_⟩
    · change 𝓟 {p : ι | q.1.1 ⊆ p.1.1 ∧ p.1.2 ≤ q.1.2} ≤
        𝓟 {p : ι | p₁.1.1 ⊆ p.1.1 ∧ p.1.2 ≤ p₁.1.2}
      rw [Filter.principal_mono]
      intro r hr
      exact ⟨Set.Subset.trans Finset.subset_union_left hr.1, le_trans hr.2 (min_le_left _ _)⟩
    · change 𝓟 {p : ι | q.1.1 ⊆ p.1.1 ∧ p.1.2 ≤ q.1.2} ≤
        𝓟 {p : ι | p₂.1.1 ⊆ p.1.1 ∧ p.1.2 ≤ p₂.1.2}
      rw [Filter.principal_mono]
      intro r hr
      exact ⟨Set.Subset.trans Finset.subset_union_right hr.1, le_trans hr.2 (min_le_right _ _)⟩
  rcases Ultrafilter.exists_le ℱ with ⟨𝒰, h𝒰⟩
  choose ξ hξ_norm hξ_inv using fun p : ι => hP2 p.1.1 p.1.2 p.2
  let μ : ι → (H → ℝ) → ℝ := fun p f => ∑' g : H, ‖ξ p g‖ ^ 2 * f g
  have hμ_bdd : ∀ (f : H → ℝ) (C : ℝ), (∀ x, |f x| ≤ C) → ∀ p : ι, μ p f ∈ Set.Icc (-C) C := by
    intro f C hC p
    have hS : Summable (fun g : H => ‖ξ p g‖ ^ 2 * f g) :=
      summable_mul_bounded (ξ p) f ⟨C, by rintro _ ⟨x, rfl⟩; exact hC x⟩
    have hS1 : Summable (fun g : H => ‖ξ p g‖ ^ 2) := summable_norm_sq_lp (ξ p)
    have hsum1 : ∑' g : H, ‖ξ p g‖ ^ 2 = 1 := by
      rw [← lp_norm_sq_eq_tsum (ξ p), hξ_norm p, one_pow]
    constructor
    · have hle : ∑' g : H, (-C) * ‖ξ p g‖ ^ 2 ≤ μ p f :=
        (hS1.mul_left (-C)).tsum_le_tsum (fun g => by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left (neg_le_of_abs_le (hC g)) (sq_nonneg _)) hS
      rwa [tsum_mul_left, hsum1, mul_one] at hle
    · have hle : μ p f ≤ ∑' g : H, C * ‖ξ p g‖ ^ 2 :=
        hS.tsum_le_tsum (fun g => by
          rw [mul_comm (‖ξ p g‖ ^ 2) (f g)]
          exact mul_le_mul_of_nonneg_right (le_of_abs_le (hC g)) (sq_nonneg _)) (hS1.mul_left C)
      rwa [tsum_mul_left, hsum1, mul_one] at hle
  have htendsto : ∀ f : H → ℝ, BddAbove (Set.range (fun x => |f x|)) →
      ∃ L : ℝ, Tendsto (fun p => μ p f) 𝒰 (𝓝 L) := by
    intro f ⟨C, hC⟩
    have hC' : ∀ x, |f x| ≤ C := fun x => hC ⟨x, rfl⟩
    have hmem : Set.Icc (-C) C ∈ 𝒰.map (fun p => μ p f) := by
      rw [Ultrafilter.mem_map]
      exact Filter.mem_of_superset Filter.univ_mem fun p _ => hμ_bdd f C hC' p
    rcases isCompact_Icc.ultrafilter_le_nhds (𝒰.map (fun p => μ p f))
        (Filter.le_principal_iff.mpr hmem) with ⟨L, _, hL⟩
    exact ⟨L, hL⟩
  let m : (H → ℝ) → ℝ := fun f => limUnder (𝒰 : Filter ι) (fun p => μ p f)
  have hm_tendsto : ∀ f : H → ℝ, BddAbove (Set.range (fun x => |f x|)) →
      Tendsto (fun p => μ p f) (𝒰 : Filter ι) (𝓝 (m f)) := by
    intro f hf
    rcases htendsto f hf with ⟨L, hL⟩
    have : m f = L := hL.limUnder_eq
    rwa [this]
  refine ⟨m, ?_, ?_, ?_, ?_, ?_⟩
  · intro f g hf hg
    have hfg : BddAbove (Set.range (fun x => |(f + g) x|)) := by
      rcases hf with ⟨Cf, hCf⟩
      rcases hg with ⟨Cg, hCg⟩
      refine ⟨Cf + Cg, ?_⟩
      rintro _ ⟨x, rfl⟩
      exact le_trans (abs_add_le (f x) (g x)) (add_le_add (hCf ⟨x, rfl⟩) (hCg ⟨x, rfl⟩))
    have hEq : (fun p => μ p (f + g)) = fun p => μ p f + μ p g := by
      ext p
      simp only [μ, Pi.add_apply, mul_add]
      exact (summable_mul_bounded (ξ p) f hf).tsum_add (summable_mul_bounded (ξ p) g hg)
    have h1 := hm_tendsto (f + g) hfg
    rw [hEq] at h1
    exact tendsto_nhds_unique h1 ((hm_tendsto f hf).add (hm_tendsto g hg))
  · intro c f hf
    have hcf : BddAbove (Set.range (fun x => |c * f x|)) := by
      rcases hf with ⟨C, hC⟩
      refine ⟨|c| * max C 0, ?_⟩
      rintro _ ⟨x, rfl⟩
      dsimp only
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (le_trans (hC ⟨x, rfl⟩) (le_max_left _ _)) (abs_nonneg _)
    have hEq : (fun p => μ p (fun x => c * f x)) = fun p => c * μ p f := by
      ext p
      simp only [μ, ← tsum_mul_left]
      congr 1; ext g; ring
    have h1 := hm_tendsto (fun x => c * f x) hcf
    rw [hEq] at h1
    exact tendsto_nhds_unique h1 ((hm_tendsto f hf).const_mul c)
  · have h1 : (fun p => μ p (fun _ => 1)) = fun _ => (1 : ℝ) := by
      ext p
      simp only [μ, mul_one, ← lp_norm_sq_eq_tsum (ξ p), hξ_norm p, one_pow]
    have ht : Tendsto (fun p => μ p (fun _ => 1)) (𝒰 : Filter ι) (𝓝 (1 : ℝ)) := by
      rw [h1]; exact tendsto_const_nhds
    exact ht.limUnder_eq
  · intro f hf hnn
    have h1 := hm_tendsto f hf
    exact ge_of_tendsto h1 (Filter.Eventually.of_forall fun p =>
      tsum_nonneg fun g => mul_nonneg (sq_nonneg _) (hnn g))
  · intro h f hf
    rcases hf with ⟨C, hC⟩
    have hf' : BddAbove (Set.range (fun x => |f x|)) := ⟨C, hC⟩
    have hC' : ∀ x, |f x| ≤ max C 0 := fun x => le_trans (hC ⟨x, rfl⟩) (le_max_left _ _)
    have hC0 : 0 ≤ max C 0 := le_max_right _ _
    have hfh : BddAbove (Set.range (fun x => |f (h⁻¹ * x)|)) :=
      ⟨max C 0, by rintro _ ⟨x, rfl⟩; exact hC' (h⁻¹ * x)⟩
    have hdiff_le : ∀ ε : ℝ, 0 < ε → |m (fun x => f (h⁻¹ * x)) - m f| ≤ 2 * max C 0 * ε := by
      intro ε hε
      let p₀ : ι := ⟨({h}, ε), hε⟩
      have hev : ∀ᶠ p in (𝒰 : Filter ι),
          |μ p (fun x => f (h⁻¹ * x)) - μ p f| ≤ 2 * max C 0 * ε := by
        have hmem : {p : ι | p₀.1.1 ⊆ p.1.1 ∧ p.1.2 ≤ p₀.1.2} ∈ (𝒰 : Filter ι) :=
          h𝒰 (Filter.mem_iInf_of_mem p₀ (Filter.mem_principal_self _))
        filter_upwards [hmem] with p hp
        have hμ_shift : μ p (fun x => f (h⁻¹ * x)) =
            ∑' g : H, ‖ξ p (h * g)‖ ^ 2 * f g := by
          simp only [μ]
          have := Equiv.tsum_eq (Equiv.mulLeft h)
            (fun g => ‖ξ p g‖ ^ 2 * f (h⁻¹ * g))
          simpa [mul_assoc] using this.symm
        have hS1 : Summable (fun g : H => ‖ξ p (h * g)‖ ^ 2 * f g) := by
          simpa [leftReg_apply] using summable_mul_bounded (leftReg h⁻¹ (ξ p)) f hf'
        have hS2 : Summable (fun g : H => ‖ξ p g‖ ^ 2 * f g) :=
          summable_mul_bounded (ξ p) f hf'
        rw [hμ_shift, ← hS1.tsum_sub hS2]
        have hnorm_sub : ‖leftReg h⁻¹ (ξ p) - ξ p‖ = ‖leftReg h (ξ p) - ξ p‖ := by
          have := leftReg_norm_apply h (leftReg h⁻¹ (ξ p) - ξ p)
          have hmul : leftReg h (leftReg h⁻¹ (ξ p)) = ξ p := by
            change (leftReg h * leftReg h⁻¹) (ξ p) = ξ p
            rw [← leftReg_mul, mul_inv_cancel, leftReg_one]
            rfl
          rw [map_sub, hmul, norm_sub_rev] at this
          exact this.symm
        have hbound_g : ∀ g : H,
            ‖‖ξ p (h * g)‖ ^ 2 * f g - ‖ξ p g‖ ^ 2 * f g‖ ≤
              max C 0 * |‖ξ p (h * g)‖ ^ 2 - ‖ξ p g‖ ^ 2| := by
          intro g
          rw [← sub_mul, Real.norm_eq_abs, abs_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right (hC' g) (abs_nonneg _)
        have hSabs : Summable (fun g : H =>
            |‖ξ p (h * g)‖ ^ 2 - ‖ξ p g‖ ^ 2|) := by
          have hS1' : Summable (fun g : H => ‖ξ p (h * g)‖ ^ 2) := by
            simpa [leftReg_apply] using summable_norm_sq_lp (leftReg h⁻¹ (ξ p))
          have hS2' := summable_norm_sq_lp (ξ p)
          exact (hS1'.sub hS2').abs
        have hle1 : |∑' g : H, (‖ξ p (h * g)‖ ^ 2 * f g - ‖ξ p g‖ ^ 2 * f g)| ≤
            ∑' g : H, max C 0 * |‖ξ p (h * g)‖ ^ 2 - ‖ξ p g‖ ^ 2| :=
          le_trans (norm_tsum_le_tsum_norm (hS1.sub hS2).norm)
            ((hS1.sub hS2).norm.tsum_le_tsum hbound_g (hSabs.mul_left (max C 0)))
        rw [tsum_mul_left] at hle1
        have hle2 := tsum_abs_sub_sq_le h⁻¹ (ξ p)
        simp only [inv_inv] at hle2
        rw [hξ_norm p, mul_one, hnorm_sub] at hle2
        have hlt : ‖leftReg h (ξ p) - ξ p‖ < p.1.2 :=
          hξ_inv p h (hp.1 (Finset.mem_singleton_self h))
        calc
          |∑' g : H, (‖ξ p (h * g)‖ ^ 2 * f g - ‖ξ p g‖ ^ 2 * f g)|
            ≤ max C 0 * (2 * ‖leftReg h (ξ p) - ξ p‖) :=
              le_trans hle1 (mul_le_mul_of_nonneg_left hle2 hC0)
          _ ≤ max C 0 * (2 * ε) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                (le_trans (le_of_lt hlt) hp.2) (by norm_num)) hC0
          _ = 2 * max C 0 * ε := by ring
      have ht := ((hm_tendsto _ hfh).sub (hm_tendsto f hf')).abs
      exact le_of_tendsto ht hev
    have hzero : |m (fun x => f (h⁻¹ * x)) - m f| = 0 := by
      apply le_antisymm _ (abs_nonneg _)
      by_contra hpos
      push Not at hpos
      by_cases hCzero : max C 0 = 0
      · have := hdiff_le 1 zero_lt_one
        rw [hCzero] at this
        linarith
      · have hCpos : 0 < max C 0 := lt_of_le_of_ne hC0 (Ne.symm hCzero)
        let ε := |m (fun x => f (h⁻¹ * x)) - m f| / (4 * max C 0)
        have hε : 0 < ε := div_pos hpos (by positivity)
        have hle := hdiff_le ε hε
        have hcalc : 2 * max C 0 * ε = |m (fun x => f (h⁻¹ * x)) - m f| / 2 := by
          dsimp [ε]
          field_simp [ne_of_gt hCpos]
          ring
        linarith
    exact sub_eq_zero.mp (abs_eq_zero.mp hzero)

/-! ### Part 3: Non-amenability embeds C_r*(H) × {0} into ReducedGroupoidCStar H -/

private noncomputable def ReducedGroupCStar (H : Type) [Group H] :
    StarSubalgebra ℂ (l2 H →L[ℂ] l2 H) :=
  (StarAlgebra.adjoin ℂ (Set.range (leftReg (H := H)))).topologicalClosure

private lemma selfAdjoint_pos_norm_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (T : E →L[ℂ] E)
    (hsa : IsSelfAdjoint T) (c : ℝ) (hc : 0 ≤ c)
    (hpos : ∀ x : E, 0 ≤ (inner ℂ x (T x)).re)
    (hle : ∀ x : E, (inner ℂ x (T x)).re ≤ c * ‖x‖ ^ 2) :
    ‖T‖ ≤ c := by
  have hsym : T.toLinearMap.IsSymmetric :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hsa
  have hcs : ∀ x y : E,
      ‖inner ℂ x (T y)‖ ^ 2 ≤ (inner ℂ x (T x)).re * (inner ℂ y (T y)).re := by
    intro x y
    by_cases hxy : inner ℂ x (T y) = 0
    · simp [hxy, mul_nonneg (hpos x) (hpos y)]
    · have hnp : 0 < ‖inner ℂ x (T y)‖ := norm_pos_iff.mpr hxy
      let u : ℂ := inner ℂ x (T y) / (‖inner ℂ x (T y)‖ : ℂ)
      have hu_norm : ‖u‖ = 1 := by
        simp [u, div_self (ne_of_gt hnp)]
      have hne : (‖inner ℂ x (T y)‖ : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (ne_of_gt hnp)
      have hu_mul : star u * inner ℂ x (T y) = (‖inner ℂ x (T y)‖ : ℂ) := by
        have hmul : inner ℂ x (T y) * star (inner ℂ x (T y)) = (‖inner ℂ x (T y)‖ : ℂ) ^ 2 := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          norm_cast
        dsimp [u]
        rw [map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div,
          mul_comm _ (inner ℂ x (T y)), ← Complex.star_def, hmul, sq,
          mul_div_cancel_right₀ _ hne]
      have hquad : ∀ t : ℝ,
          0 ≤ (inner ℂ x (T x)).re - 2 * t * ‖inner ℂ x (T y)‖ +
            t ^ 2 * (inner ℂ y (T y)).re := by
        intro t
        have h0 := hpos (x - (t : ℂ) • (star u • y))
        have hst : star (t : ℂ) = (t : ℂ) := by
          rw [Complex.star_def, Complex.conj_ofReal]
        have hexp : inner ℂ (x - (t : ℂ) • (star u • y))
            (T (x - (t : ℂ) • (star u • y))) =
            inner ℂ x (T x) - (t : ℂ) * star u * inner ℂ x (T y) -
              (t : ℂ) * u * inner ℂ y (T x) +
              (t : ℂ) ^ 2 * (u * star u) * inner ℂ y (T y) := by
          simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_smul_left,
            inner_smul_right, starRingEnd_apply, star_star, hst]
          ring
        have hsym_yx : inner ℂ y (T x) = star (inner ℂ x (T y)) := by
          rw [← inner_conj_symm]
          have h1 : inner ℂ (T x) y = inner ℂ x (T y) := hsym x y
          rw [h1, starRingEnd_apply]
        have hu_star : u * star u = 1 := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu_norm]
          norm_num
        have hterm2 : (t : ℂ) * star u * inner ℂ x (T y) = ((t * ‖inner ℂ x (T y)‖ : ℝ) : ℂ) := by
          rw [mul_assoc, hu_mul]; push_cast; ring
        have hterm3 : (t : ℂ) * u * inner ℂ y (T x) = ((t * ‖inner ℂ x (T y)‖ : ℝ) : ℂ) := by
          rw [hsym_yx, mul_assoc, ← star_star u, ← star_mul, mul_comm (inner ℂ x (T y)), hu_mul]
          simp
        rw [hexp, hterm2, hterm3, hu_star, mul_one] at h0
        have hre_sq : ((t : ℂ) ^ 2 * inner ℂ y (T y)).re = t ^ 2 * (inner ℂ y (T y)).re := by
          have h1 : (t : ℂ) ^ 2 = ((t ^ 2 : ℝ) : ℂ) := by push_cast; rfl
          rw [h1, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        have hre : (inner ℂ x (T x) - ((t * ‖inner ℂ x (T y)‖ : ℝ) : ℂ) -
            ((t * ‖inner ℂ x (T y)‖ : ℝ) : ℂ) + (t : ℂ) ^ 2 * inner ℂ y (T y)).re =
            (inner ℂ x (T x)).re - 2 * t * ‖inner ℂ x (T y)‖ +
              t ^ 2 * (inner ℂ y (T y)).re := by
          simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re, hre_sq]
          ring
        linarith
      by_cases hy0 : (inner ℂ y (T y)).re = 0
      · have h1 := hquad (1 + (inner ℂ x (T x)).re / (2 * ‖inner ℂ x (T y)‖))
        rw [hy0, mul_zero, add_zero] at h1
        have hcalc : 2 * (1 + (inner ℂ x (T x)).re / (2 * ‖inner ℂ x (T y)‖)) *
            ‖inner ℂ x (T y)‖ = 2 * ‖inner ℂ x (T y)‖ + (inner ℂ x (T x)).re := by
          field_simp [ne_of_gt hnp]
        linarith
      · have hypos : 0 < (inner ℂ y (T y)).re := lt_of_le_of_ne (hpos y) (Ne.symm hy0)
        have h1 := hquad (‖inner ℂ x (T y)‖ / (inner ℂ y (T y)).re)
        have hmul := mul_nonneg (le_of_lt hypos) h1
        have hcalc : (inner ℂ y (T y)).re *
            ((inner ℂ x (T x)).re - 2 * (‖inner ℂ x (T y)‖ / (inner ℂ y (T y)).re) *
              ‖inner ℂ x (T y)‖ +
              (‖inner ℂ x (T y)‖ / (inner ℂ y (T y)).re) ^ 2 * (inner ℂ y (T y)).re) =
            (inner ℂ x (T x)).re * (inner ℂ y (T y)).re - ‖inner ℂ x (T y)‖ ^ 2 := by
          field_simp [ne_of_gt hypos]
          ring
        linarith
  refine ContinuousLinearMap.opNorm_le_bound T hc fun x => ?_
  by_cases hTx : T x = 0
  · simp [hTx, mul_nonneg hc (norm_nonneg x)]
  · have h1 := hcs (T x) x
    have hnorm : ‖inner ℂ (T x) (T x)‖ = ‖T x‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]
      simp [sq]
    rw [hnorm] at h1
    have h2 : (inner ℂ (T x) (T (T x))).re * (inner ℂ x (T x)).re ≤
        (c * ‖T x‖ ^ 2) * (c * ‖x‖ ^ 2) :=
      mul_le_mul (hle (T x)) (hle x) (hpos x) (mul_nonneg hc (sq_nonneg _))
    have h3 : (‖T x‖ ^ 2) ^ 2 ≤ (c * ‖T x‖ * ‖x‖) ^ 2 := by nlinarith
    have h4 : ‖T x‖ ^ 2 ≤ c * ‖T x‖ * ‖x‖ := by
      nlinarith [sq_nonneg ‖T x‖, mul_nonneg (mul_nonneg hc (norm_nonneg (T x))) (norm_nonneg x)]
    have hposTx : 0 < ‖T x‖ := norm_pos_iff.mpr hTx
    nlinarith

private lemma zero_one_mem_reducedGroupoidCStar {H : Type} [Group H]
    (hnon : ¬ IsAmenable H) :
    ((0, (1 : BoundedContinuousFunction ℕ ℂ)) :
      (l2 H →L[ℂ] l2 H) × BoundedContinuousFunction ℕ ℂ) ∈ ReducedGroupoidCStar H := by
  classical
  have hnotP2 : ¬ HasReiterP2 H := fun h => hnon (isAmenable_of_hasReiterP2 h)
  unfold HasReiterP2 at hnotP2
  push Not at hnotP2
  rcases hnotP2 with ⟨F, ε, hε, hF⟩
  let F' : Finset H := insert (1 : H) (F ∪ F.image (·⁻¹))
  have hF'_nonempty : 0 < F'.card := Finset.card_pos.mpr ⟨1, Finset.mem_insert_self _ _⟩
  have hF'_card_pos : (0 : ℝ) < (F'.card : ℝ) := Nat.cast_pos.mpr hF'_nonempty
  have hF'_sym : ∀ h : H, h ∈ F' ↔ h⁻¹ ∈ F' := by
    intro h
    simp only [F', Finset.mem_insert, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (rfl | hh | ⟨g, hg, rfl⟩)
      · exact Or.inl inv_one
      · exact Or.inr (Or.inr ⟨h, hh, rfl⟩)
      · rw [inv_inv]; exact Or.inr (Or.inl hg)
    · rintro (h1 | hh | ⟨g, hg, h1⟩)
      · left; exact inv_eq_one.mp h1
      · exact Or.inr (Or.inr ⟨h⁻¹, hh, inv_inv h⟩)
      · have : g = h := inv_inj.mp h1
        subst this
        exact Or.inr (Or.inl hg)
  let c : ℂ := (1 / (2 * (F'.card : ℝ)) : ℝ)
  let b : l2 H →L[ℂ] l2 H :=
    ((1 / 2 : ℝ) : ℂ) • (1 : l2 H →L[ℂ] l2 H) + c • ∑ h ∈ F', leftReg h
  have hb_mem : (b, (1 : BoundedContinuousFunction ℕ ℂ)) ∈ ReducedGroupoidCStar H := by
    have hsum_mem : (∑ h ∈ F', leftReg h, (F'.card : ℂ) • (1 : BoundedContinuousFunction ℕ ℂ)) ∈
        ReducedGroupoidCStar H := by
      have h1 : (∑ h ∈ F', ((leftReg h, (1 : BoundedContinuousFunction ℕ ℂ)) :
          (l2 H →L[ℂ] l2 H) × BoundedContinuousFunction ℕ ℂ)) ∈ ReducedGroupoidCStar H :=
        sum_mem fun h _ => mem_reducedGroupoidCStar_gen h
      have h2 : (∑ h ∈ F', ((leftReg h, (1 : BoundedContinuousFunction ℕ ℂ)) :
          (l2 H →L[ℂ] l2 H) × BoundedContinuousFunction ℕ ℂ)) =
          (∑ h ∈ F', leftReg h, (F'.card : ℂ) • (1 : BoundedContinuousFunction ℕ ℂ)) := by
        apply Prod.ext
        · exact Prod.fst_sum
        · rw [Prod.snd_sum, Finset.sum_const, Nat.cast_smul_eq_nsmul]
      rwa [← h2]
    have hone_mem : ((1 : l2 H →L[ℂ] l2 H), (1 : BoundedContinuousFunction ℕ ℂ)) ∈
        ReducedGroupoidCStar H := by
      simpa [leftReg_one] using mem_reducedGroupoidCStar_gen (1 : H)
    have hcomb := add_mem (SMulMemClass.smul_mem (((1 / 2 : ℝ) : ℂ)) hone_mem)
      (SMulMemClass.smul_mem c hsum_mem)
    have hEq : (((1 / 2 : ℝ) : ℂ) • ((1 : l2 H →L[ℂ] l2 H), (1 : BoundedContinuousFunction ℕ ℂ)) +
        c • (∑ h ∈ F', leftReg h, (F'.card : ℂ) • (1 : BoundedContinuousFunction ℕ ℂ))) =
        (b, (1 : BoundedContinuousFunction ℕ ℂ)) := by
      apply Prod.ext
      · rfl
      · ext k
        change (((1 / 2 : ℝ) : ℂ) * (1 : ℂ) + c * ((F'.card : ℂ) * (1 : ℂ))) = (1 : ℂ)
        have hne : (F'.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hF'_nonempty)
        dsimp [c]
        push_cast
        field_simp [hne]
        ring
    rwa [← hEq]
  have hb_sa : IsSelfAdjoint b := by
    rw [IsSelfAdjoint, star_add, star_smul, star_smul, star_one, star_sum]
    have hsum_star : ∑ h ∈ F', star (leftReg h) = ∑ h ∈ F', leftReg h := by
      simp_rw [leftReg_star]
      refine Finset.sum_nbij (fun h => h⁻¹) (fun h hh => (hF'_sym h).mp hh) ?_ ?_ (fun _ _ => rfl)
      · intro a _ b _ hab; exact inv_inj.mp hab
      · intro a ha; exact ⟨a⁻¹, (hF'_sym a).mp ha, inv_inv a⟩
    simp only [Complex.star_def, Complex.conj_ofReal, hsum_star, b, c]
  have hb_quad : ∀ ξ : l2 H,
      ‖ξ‖ ^ 2 - (inner ℂ ξ (b ξ)).re =
        (1 / (4 * (F'.card : ℝ))) * ∑ h ∈ F', ‖leftReg h ξ - ξ‖ ^ 2 := by
    intro ξ
    have hterm : ∀ h : H,
        ‖leftReg h ξ - ξ‖ ^ 2 = 2 * ‖ξ‖ ^ 2 - 2 * (inner ℂ ξ (leftReg h ξ)).re := by
      intro h
      rw [norm_sub_sq (𝕜 := ℂ), leftReg_norm_apply]
      have hcomm : (inner ℂ (leftReg h ξ) ξ).re = (inner ℂ ξ (leftReg h ξ)).re := by
        rw [← inner_conj_symm, Complex.conj_re]
      simp only [RCLike.re_to_complex, hcomm]
      ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    have hb_apply : (inner ℂ ξ (b ξ)).re =
        (1 / 2 : ℝ) * ‖ξ‖ ^ 2 + (1 / (2 * (F'.card : ℝ))) *
          ∑ h ∈ F', (inner ℂ ξ (leftReg h ξ)).re := by
      have hbx : b ξ = ((1 / 2 : ℝ) : ℂ) • ξ + c • ∑ h ∈ F', leftReg h ξ := by
        simp [b]
      rw [hbx, inner_add_right, inner_smul_right, inner_smul_right, inner_sum, Complex.add_re]
      have h1 : ((((1 / 2 : ℝ) : ℂ) * inner ℂ ξ ξ)).re = (1 / 2 : ℝ) * ‖ξ‖ ^ 2 := by
        rw [inner_self_eq_norm_sq_to_K]
        simp [Complex.mul_re, sq]
      have h2 : (c * ∑ h ∈ F', inner ℂ ξ (leftReg h ξ)).re =
          (1 / (2 * (F'.card : ℝ))) * ∑ h ∈ F', (inner ℂ ξ (leftReg h ξ)).re := by
        dsimp [c]
        simp [Complex.mul_re, Complex.re_sum]
      rw [h1, h2]
    rw [hb_apply]
    have hne : (F'.card : ℝ) ≠ 0 := ne_of_gt hF'_card_pos
    field_simp [hne]
    ring
  have hb_pos : ∀ ξ : l2 H, 0 ≤ (inner ℂ ξ (b ξ)).re := by
    intro ξ
    have hle_sum : ∑ h ∈ F', ‖leftReg h ξ - ξ‖ ^ 2 ≤ (F'.card : ℝ) * (4 * ‖ξ‖ ^ 2) := by
      calc ∑ h ∈ F', ‖leftReg h ξ - ξ‖ ^ 2
        ≤ ∑ _h ∈ F', (2 * ‖ξ‖) ^ 2 := Finset.sum_le_sum fun h _ => by
            have h1 : ‖leftReg h ξ - ξ‖ ≤ 2 * ‖ξ‖ := by
              calc ‖leftReg h ξ - ξ‖ ≤ ‖leftReg h ξ‖ + ‖ξ‖ := norm_sub_le _ _
                _ = 2 * ‖ξ‖ := by rw [leftReg_norm_apply]; ring
            nlinarith [norm_nonneg (leftReg h ξ - ξ), norm_nonneg ξ]
        _ = (F'.card : ℝ) * (4 * ‖ξ‖ ^ 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
    have hq := hb_quad ξ
    have h1 : (1 / (4 * (F'.card : ℝ))) * ∑ h ∈ F', ‖leftReg h ξ - ξ‖ ^ 2 ≤ ‖ξ‖ ^ 2 := by
      have hne : (F'.card : ℝ) ≠ 0 := ne_of_gt hF'_card_pos
      calc (1 / (4 * (F'.card : ℝ))) * ∑ h ∈ F', ‖leftReg h ξ - ξ‖ ^ 2
        ≤ (1 / (4 * (F'.card : ℝ))) * ((F'.card : ℝ) * (4 * ‖ξ‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hle_sum (by positivity)
        _ = ‖ξ‖ ^ 2 := by field_simp [hne]
    linarith
  let δ : ℝ := ε ^ 2 / (4 * (F'.card : ℝ))
  have hδ_pos : 0 < δ := by positivity
  have hb_le : ∀ ξ : l2 H, (inner ℂ ξ (b ξ)).re ≤ (1 - δ) * ‖ξ‖ ^ 2 := by
    intro ξ
    by_cases hξ0 : ξ = 0
    · simp [hξ0]
    · have hnorm_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ0
      let α : ℂ := ((‖ξ‖⁻¹ : ℝ) : ℂ)
      let η : l2 H := α • ξ
      have hη_norm : ‖η‖ = 1 := by
        dsimp [η]
        rw [norm_smul]
        dsimp [α]
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm_pos),
          inv_mul_cancel₀ (ne_of_gt hnorm_pos)]
      rcases hF η hη_norm with ⟨h₀, hh₀F, hh₀⟩
      have hh₀F' : h₀ ∈ F' := Finset.mem_insert_of_mem (Finset.mem_union_left _ hh₀F)
      have hsum_ge : ε ^ 2 ≤ ∑ h ∈ F', ‖leftReg h η - η‖ ^ 2 := by
        have h1 : ε ^ 2 ≤ ‖leftReg h₀ η - η‖ ^ 2 := by nlinarith
        have h2 : ‖leftReg h₀ η - η‖ ^ 2 ≤ ∑ h ∈ F', ‖leftReg h η - η‖ ^ 2 :=
          Finset.single_le_sum (f := fun h => ‖leftReg h η - η‖ ^ 2)
            (fun _ _ => sq_nonneg _) hh₀F'
        exact le_trans h1 h2
      have hq := hb_quad η
      rw [hη_norm, one_pow] at hq
      have hη_le : (inner ℂ η (b η)).re ≤ 1 - δ := by
        have h1 : δ ≤ (1 / (4 * (F'.card : ℝ))) * ∑ h ∈ F', ‖leftReg h η - η‖ ^ 2 := by
          dsimp [δ]
          rw [div_eq_mul_inv, mul_comm (ε ^ 2), ← one_div]
          exact mul_le_mul_of_nonneg_left hsum_ge
            (div_nonneg zero_le_one (mul_nonneg (by norm_num) (le_of_lt hF'_card_pos)))
        linarith
      have hscale : (inner ℂ η (b η)).re = (‖ξ‖ ^ 2)⁻¹ * (inner ℂ ξ (b ξ)).re := by
        have hst : (starRingEnd ℂ) α = α := by dsimp [α]; exact Complex.conj_ofReal _
        dsimp [η]
        rw [map_smul, inner_smul_left, inner_smul_right, hst, ← mul_assoc]
        dsimp [α]
        rw [← Complex.ofReal_mul]
        simp [Complex.mul_re, sq]
      rw [hscale] at hη_le
      have hsq_pos : 0 < ‖ξ‖ ^ 2 := sq_pos_of_pos hnorm_pos
      have hm := mul_le_mul_of_nonneg_left hη_le (le_of_lt hsq_pos)
      rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hsq_pos), one_mul] at hm
      linarith
  have h1mδ : 0 ≤ 1 - δ := by
    let e : l2 H := lp.single 2 (1 : H) (1 : ℂ)
    have he : ‖e‖ = 1 := by simp [e, lp.norm_single]
    have h1 := hb_pos e
    have h2 := hb_le e
    rw [he, one_pow, mul_one] at h2
    linarith
  have hb_norm_lt : ‖b‖ < 1 := by
    have hle := selfAdjoint_pos_norm_le b hb_sa (1 - δ) h1mδ hb_pos hb_le
    linarith
  have htend : Tendsto (fun m : ℕ => ((b, (1 : BoundedContinuousFunction ℕ ℂ)) :
      (l2 H →L[ℂ] l2 H) × BoundedContinuousFunction ℕ ℂ) ^ m) atTop
      (𝓝 (0, (1 : BoundedContinuousFunction ℕ ℂ))) := by
    rw [Metric.tendsto_atTop]
    intro r hr
    have hpow : Tendsto (fun m : ℕ => ‖b‖ ^ m) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg b) hb_norm_lt
    rcases (Metric.tendsto_atTop.mp hpow) r hr with ⟨N, hN⟩
    refine ⟨max N 1, fun m hm => ?_⟩
    have hm_pos : 0 < m := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) hm)
    have hdist : dist (((b, (1 : BoundedContinuousFunction ℕ ℂ)) :
        (l2 H →L[ℂ] l2 H) × BoundedContinuousFunction ℕ ℂ) ^ m)
        (0, (1 : BoundedContinuousFunction ℕ ℂ)) = ‖b ^ m‖ := by
      rw [Prod.pow_def, one_pow, Prod.dist_eq, dist_self, dist_zero_right]
      exact max_eq_left (norm_nonneg _)
    rw [hdist]
    have h2 := hN m (le_trans (le_max_left _ _) hm)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (norm_nonneg b) m)] at h2
    exact lt_of_le_of_lt (norm_pow_le' b hm_pos) h2
  exact isClosed_reducedGroupoidCStar.mem_of_tendsto htend
    (Filter.Eventually.of_forall fun m => pow_mem hb_mem m)

private lemma reducedGroupCStar_embed {H : Type} [Group H] (hnon : ¬ IsAmenable H) :
    ∀ a ∈ ReducedGroupCStar H,
      ((a, (0 : BoundedContinuousFunction ℕ ℂ)) :
        (l2 H →L[ℂ] l2 H) × BoundedContinuousFunction ℕ ℂ) ∈ ReducedGroupoidCStar H := by
  have h01 := zero_one_mem_reducedGroupoidCStar hnon
  let f : (l2 H →L[ℂ] l2 H) → (l2 H →L[ℂ] l2 H) × BoundedContinuousFunction ℕ ℂ :=
    fun a => (a, 0)
  have hf_cont : Continuous f := continuous_id.prodMk continuous_const
  have hpre_closed : IsClosed (f ⁻¹' (ReducedGroupoidCStar H : Set _)) :=
    isClosed_reducedGroupoidCStar.preimage hf_cont
  have hsub_gen : Set.range (leftReg (H := H)) ⊆ f ⁻¹' (ReducedGroupoidCStar H : Set _) := by
    rintro _ ⟨h, rfl⟩
    change (leftReg h, (0 : BoundedContinuousFunction ℕ ℂ)) ∈ ReducedGroupoidCStar H
    have hEq : (leftReg h, (0 : BoundedContinuousFunction ℕ ℂ)) =
        (leftReg h, (1 : BoundedContinuousFunction ℕ ℂ)) -
        (0, (1 : BoundedContinuousFunction ℕ ℂ)) := by
      ext <;> simp
    rw [hEq]
    exact sub_mem (mem_reducedGroupoidCStar_gen h) h01
  have hone : ((1 : l2 H →L[ℂ] l2 H), (0 : BoundedContinuousFunction ℕ ℂ)) ∈
      ReducedGroupoidCStar H := by
    rw [← leftReg_one]
    exact hsub_gen ⟨1, rfl⟩
  let S : StarSubalgebra ℂ (l2 H →L[ℂ] l2 H) :=
    { carrier := f ⁻¹' (ReducedGroupoidCStar H : Set _)
      mul_mem' := fun {a b} ha hb => by
        have ha' : (a, (0 : BoundedContinuousFunction ℕ ℂ)) ∈ ReducedGroupoidCStar H := ha
        have hb' : (b, (0 : BoundedContinuousFunction ℕ ℂ)) ∈ ReducedGroupoidCStar H := hb
        have hm := (ReducedGroupoidCStar H).mul_mem ha' hb'
        simpa [f] using hm
      one_mem' := by
        change ((1 : l2 H →L[ℂ] l2 H), (0 : BoundedContinuousFunction ℕ ℂ)) ∈
          ReducedGroupoidCStar H
        exact hone
      add_mem' := fun {a b} ha hb => by
        have ha' : (a, (0 : BoundedContinuousFunction ℕ ℂ)) ∈ ReducedGroupoidCStar H := ha
        have hb' : (b, (0 : BoundedContinuousFunction ℕ ℂ)) ∈ ReducedGroupoidCStar H := hb
        have hm := (ReducedGroupoidCStar H).add_mem ha' hb'
        simpa [f] using hm
      zero_mem' := by
        change ((0 : l2 H →L[ℂ] l2 H), (0 : BoundedContinuousFunction ℕ ℂ)) ∈
          ReducedGroupoidCStar H
        exact zero_mem _
      algebraMap_mem' := fun c => by
        change (algebraMap ℂ (l2 H →L[ℂ] l2 H) c, (0 : BoundedContinuousFunction ℕ ℂ)) ∈
          ReducedGroupoidCStar H
        have h2 := SMulMemClass.smul_mem c hone
        simpa [Algebra.algebraMap_eq_smul_one] using h2
      star_mem' := fun {a} ha => by
        have ha' : (a, (0 : BoundedContinuousFunction ℕ ℂ)) ∈ ReducedGroupoidCStar H := ha
        have hm := star_mem ha'
        rw [Prod.star_def, star_zero] at hm
        exact hm }
  have hadj : StarAlgebra.adjoin ℂ (Set.range (leftReg (H := H))) ≤ S :=
    StarAlgebra.adjoin_le hsub_gen
  intro a ha
  exact (closure_minimal hadj hpre_closed) ha

private lemma isQuasidiagonal_reducedGroupCStar {H : Type} [Group H]
    (hnon : ¬ IsAmenable H)
    (hqd : IsQuasidiagonal (ReducedGroupoidCStar H)) :
    IsQuasidiagonal (ReducedGroupCStar H) := by
  rcases hqd with ⟨k, φ, hcp, hcontr, hnorm, hmult⟩
  let ι : ReducedGroupCStar H →ₗ[ℂ] ReducedGroupoidCStar H :=
    { toFun := fun a => ⟨(a.1, 0), reducedGroupCStar_embed hnon a.1 a.2⟩
      map_add' := fun a b => Subtype.ext (Prod.ext rfl (by change (0 : _) = 0 + 0; simp))
      map_smul' := fun c a => Subtype.ext (Prod.ext rfl (by change (0 : _) = c • 0; simp)) }
  have hι_mul : ∀ a b : ReducedGroupCStar H, ι (a * b) = ι a * ι b :=
    fun a b => Subtype.ext (Prod.ext rfl (by change (0 : _) = 0 * 0; simp))
  have hι_star : ∀ a : ReducedGroupCStar H, ι (star a) = star (ι a) :=
    fun a => Subtype.ext (Prod.ext rfl (by change (0 : _) = star 0; simp))
  have hι_norm : ∀ a : ReducedGroupCStar H, ‖ι a‖ = ‖a‖ := by
    intro a
    change ‖(a.1, (0 : BoundedContinuousFunction ℕ ℂ))‖ = ‖a.1‖
    rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
  refine ⟨k, fun n => (φ n).comp ι, ?_, ?_, ?_, ?_⟩
  · intro n
    refine ⟨fun a => by simp [hι_star, (hcp n).1], fun m Y v => ?_⟩
    let Y' : Matrix (Fin m) (Fin m) (ReducedGroupoidCStar H) := Y.map ι
    have hEq : ∀ i j : Fin m, ι ((Y.conjTranspose * Y) i j) = (Y'.conjTranspose * Y') i j := by
      intro i j
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, map_sum, hι_mul, hι_star, Y',
        Matrix.map_apply]
    simpa [hEq] using (hcp n).2 m Y' v
  · intro n a
    simpa [hι_norm] using hcontr n (ι a)
  · intro a
    simpa [hι_norm] using hnorm (ι a)
  · intro a b
    simpa [hι_mul] using hmult (ι a) (ι b)

/-! ### Part 4: Rosenberg Step R1 (asymptotically unital compression) and R2 (Hahn-Banach + CFC) -/

private noncomputable def uGen {H : Type} [Group H] (h : H) : ReducedGroupCStar H :=
  ⟨leftReg h, StarSubalgebra.le_topologicalClosure _
    (StarAlgebra.subset_adjoin ℂ _ ⟨h, rfl⟩)⟩

private lemma uGen_one {H : Type} [Group H] : uGen (1 : H) = 1 :=
  Subtype.ext leftReg_one

private lemma uGen_mul {H : Type} [Group H] (h₁ h₂ : H) :
    uGen (h₁ * h₂) = uGen h₁ * uGen h₂ :=
  Subtype.ext (leftReg_mul h₁ h₂)

private lemma uGen_star {H : Type} [Group H] (h : H) :
    star (uGen h) = uGen h⁻¹ :=
  Subtype.ext (leftReg_star h)

private lemma uGen_norm {H : Type} [Group H] (h : H) : ‖uGen h‖ = 1 :=
  leftReg_norm h

private lemma isClosed_reducedGroupCStar {H : Type} [Group H] :
    IsClosed (ReducedGroupCStar H : Set (l2 H →L[ℂ] l2 H)) :=
  StarSubalgebra.isClosed_topologicalClosure _

private lemma orthonormal_sum_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : OrthonormalBasis ι ℂ E) (c : ι → ℂ) :
    ‖∑ j : ι, c j • e j‖ ^ 2 = ∑ j : ι, ‖c j‖ ^ 2 := by
  have h1 : inner ℂ (∑ j : ι, c j • e j) (∑ j : ι, c j • e j) =
      ∑ j : ι, ((‖c j‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [sum_inner]
    have hterm : ∀ i : ι, inner ℂ (c i • e i) (c j • e j) =
        if i = j then ((‖c j‖ ^ 2 : ℝ) : ℂ) else 0 := by
      intro i
      rw [inner_smul_left, inner_smul_right, orthonormal_iff_ite.mp e.orthonormal]
      by_cases hij : i = j
      · subst hij
        simp only [ite_true, mul_one, mul_comm (starRingEnd ℂ (c i)) (c i),
          Complex.mul_conj, Complex.normSq_eq_norm_sq]
      · simp [hij]
    simp_rw [hterm]
    simp
  have h2 := congrArg Complex.re h1
  rw [← RCLike.re_to_complex, inner_self_eq_norm_sq, Complex.re_sum] at h2
  simpa only [Complex.ofReal_re] using h2

private lemma exists_spectral_proj_compress {k : ℕ} (p : MatC k)
    (hp_sa : IsSelfAdjoint p)
    (hp_pos : ∀ v : EuclideanSpace ℂ (Fin k), 0 ≤ (inner ℂ v (p v)).re)
    (hp_le1 : ‖p‖ ≤ 1) (hp_gt : (3 / 4 : ℝ) < ‖p‖) :
    ∃ (r : ℕ) (U : EuclideanSpace ℂ (Fin r) →L[ℂ] EuclideanSpace ℂ (Fin k)),
      0 < r ∧ ‖U‖ ≤ 1 ∧
      (ContinuousLinearMap.adjoint U).comp U = 1 ∧
      ‖U.comp (ContinuousLinearMap.adjoint U) - p‖ ≤ 2 * ‖p * p - p‖ := by
  classical
  have hp_sym : p.toLinearMap.IsSymmetric :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hp_sa
  have hfin : Module.finrank ℂ (EuclideanSpace ℂ (Fin k)) = k :=
    finrank_euclideanSpace_fin
  let e : OrthonormalBasis (Fin k) ℂ (EuclideanSpace ℂ (Fin k)) :=
    hp_sym.eigenvectorBasis hfin
  let lam : Fin k → ℝ := hp_sym.eigenvalues hfin
  have heig : ∀ j : Fin k, p (e j) = ((lam j : ℝ) : ℂ) • e j := by
    intro j
    have h1 : p (e j) = (lam j : ℝ) • e j := hp_sym.apply_eigenvectorBasis hfin j
    exact h1.trans (Complex.coe_smul (lam j) (e j)).symm
  have hlam_bounds : ∀ j : Fin k, 0 ≤ lam j ∧ lam j ≤ 1 := by
    intro j
    constructor
    · have h0 := hp_pos (e j)
      rw [heig j, inner_smul_right, orthonormal_iff_ite.mp e.orthonormal, if_pos rfl, mul_one,
        Complex.ofReal_re] at h0
      exact h0
    · have h1 : ‖p (e j)‖ ≤ 1 := by
        calc ‖p (e j)‖ ≤ ‖p‖ * ‖e j‖ := ContinuousLinearMap.le_opNorm p (e j)
          _ = ‖p‖ := by rw [e.orthonormal.1, mul_one]
          _ ≤ 1 := hp_le1
      rw [heig j, norm_smul, Complex.norm_real, Real.norm_eq_abs, e.orthonormal.1, mul_one] at h1
      exact le_of_abs_le h1
  let S : Finset (Fin k) := Finset.univ.filter (fun j => (1 / 2 : ℝ) ≤ lam j)
  have hS_ne : S.Nonempty := by
    by_contra hS_empty
    rw [Finset.not_nonempty_iff_eq_empty] at hS_empty
    have hlt_half : ∀ j : Fin k, lam j < 1 / 2 := by
      intro j
      by_contra hge
      push Not at hge
      have : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hge⟩
      rw [hS_empty] at this
      exact Finset.notMem_empty j this
    have hp_le_half : ‖p‖ ≤ 1 / 2 := by
      refine ContinuousLinearMap.opNorm_le_bound p (by norm_num) fun x => ?_
      have hx_repr : x = ∑ j : Fin k, inner ℂ (e j) x • e j := (e.sum_repr' x).symm
      have hpx : p x = ∑ j : Fin k, (((lam j : ℝ) : ℂ) * inner ℂ (e j) x) • e j := by
        conv_lhs => rw [hx_repr]
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul, heig j, smul_smul, mul_comm]
      have hsq : ‖p x‖ ^ 2 ≤ ((1 / 2 : ℝ) * ‖x‖) ^ 2 := by
        rw [hpx, orthonormal_sum_norm_sq e]
        have hx_sq : ‖x‖ ^ 2 = ∑ j : Fin k, ‖inner ℂ (e j) x‖ ^ 2 := by
          conv_lhs => rw [hx_repr]
          exact orthonormal_sum_norm_sq e _
        rw [mul_pow, hx_sq, Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        have hlj := hlam_bounds j
        have hlt := hlt_half j
        have hsq_le : lam j ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith
        exact mul_le_mul_of_nonneg_right hsq_le (sq_nonneg _)
      nlinarith [norm_nonneg (p x), norm_nonneg x]
    linarith
  let r : ℕ := S.card
  have hr_pos : 0 < r := Finset.card_pos.mpr hS_ne
  let enumS : Fin r ≃ S := S.equivFin.symm
  let Ufun : EuclideanSpace ℂ (Fin r) → EuclideanSpace ℂ (Fin k) :=
    fun x => ∑ i : Fin r, x i • e (enumS i).1
  have hU_norm : ∀ x : EuclideanSpace ℂ (Fin r), ‖Ufun x‖ = ‖x‖ := by
    intro x
    have hsq : ‖Ufun x‖ ^ 2 = ‖x‖ ^ 2 := by
      have hinj : Function.Injective (fun i : Fin r => (enumS i).1) :=
        Subtype.val_injective.comp enumS.injective
      have h1 : inner ℂ (Ufun x) (Ufun x) = ∑ i : Fin r, ((‖x i‖ ^ 2 : ℝ) : ℂ) := by
        dsimp [Ufun]
        rw [inner_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [sum_inner]
        have hterm : ∀ j : Fin r, inner ℂ (x j • e (enumS j).1) (x i • e (enumS i).1) =
            if j = i then ((‖x i‖ ^ 2 : ℝ) : ℂ) else 0 := by
          intro j
          rw [inner_smul_left, inner_smul_right, orthonormal_iff_ite.mp e.orthonormal]
          by_cases hji : j = i
          · subst hji
            simp only [ite_true, mul_one, mul_comm (starRingEnd ℂ (x j)) (x j),
              Complex.mul_conj, Complex.normSq_eq_norm_sq]
          · have hne : (enumS j).1 ≠ (enumS i).1 := fun h => hji (hinj h)
            simp [hji, hne]
        simp_rw [hterm]
        simp
      have h2 := congrArg Complex.re h1
      rw [← RCLike.re_to_complex, inner_self_eq_norm_sq, Complex.re_sum] at h2
      have h3 : ‖x‖ ^ 2 = ∑ i : Fin r, ‖x i‖ ^ 2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      rw [h3]
      simpa only [Complex.ofReal_re] using h2
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  let Uli : EuclideanSpace ℂ (Fin r) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin k) :=
    { toFun := Ufun
      map_add' := fun x y => by
        dsimp [Ufun]
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => add_smul _ _ _
      map_smul' := fun c x => by
        dsimp [Ufun]
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ => mul_smul _ _ _
      norm_map' := hU_norm }
  let U : EuclideanSpace ℂ (Fin r) →L[ℂ] EuclideanSpace ℂ (Fin k) :=
    Uli.toContinuousLinearMap
  have hU_norm_le : ‖U‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound U zero_le_one fun x => ?_
    rw [one_mul]; exact le_of_eq (hU_norm x)
  let Uadj : EuclideanSpace ℂ (Fin k) →L[ℂ] EuclideanSpace ℂ (Fin r) :=
    ContinuousLinearMap.adjoint U
  have hUadj_U : Uadj.comp U = 1 := by
    ext x i
    have h1 : inner ℂ (EuclideanSpace.single i (1 : ℂ)) (Uadj (U x)) =
        inner ℂ (EuclideanSpace.single i (1 : ℂ)) x := by
      rw [ContinuousLinearMap.adjoint_inner_right]
      exact Uli.inner_map_map (EuclideanSpace.single i (1 : ℂ)) x
    simpa [EuclideanSpace.inner_single_left] using h1
  let P : MatC k := U.comp Uadj
  have hP_eig : ∀ j : Fin k, P (e j) = if j ∈ S then e j else 0 := by
    intro j
    have hUadj_ej : ∀ i : Fin r, (Uadj (e j)) i = if (enumS i).1 = j then 1 else 0 := by
      intro i
      have h1 : (Uadj (e j)) i = inner ℂ (EuclideanSpace.single i (1 : ℂ)) (Uadj (e j)) := by
        simp [EuclideanSpace.inner_single_left]
      rw [h1, ContinuousLinearMap.adjoint_inner_right]
      have hU_single : U (EuclideanSpace.single i (1 : ℂ)) = e (enumS i).1 := by
        change ∑ l : Fin r, (EuclideanSpace.single i (1 : ℂ)) l • e (enumS l).1 = e (enumS i).1
        have hterm : ∀ l : Fin r, (EuclideanSpace.single i (1 : ℂ)) l • e (enumS l).1 =
            if l = i then e (enumS i).1 else 0 := by
          intro l
          by_cases hli : l = i
          · subst hli; simp
          · simp [hli]
        simp_rw [hterm]
        simp
      rw [hU_single, orthonormal_iff_ite.mp e.orthonormal]
    change ∑ i : Fin r, (Uadj (e j)) i • e (enumS i).1 = if j ∈ S then e j else 0
    simp_rw [hUadj_ej]
    by_cases hjS : j ∈ S
    · simp only [hjS, ite_true]
      let i₀ : Fin r := enumS.symm ⟨j, hjS⟩
      have hterm : ∀ i : Fin r, (if (enumS i).1 = j then (1 : ℂ) else 0) • e (enumS i).1 =
          if i = i₀ then e j else 0 := by
        intro i
        by_cases hii : i = i₀
        · subst hii
          have : (enumS i₀).1 = j := by simp [i₀]
          simp [this]
        · have hne : (enumS i).1 ≠ j := by
            intro heq
            apply hii
            apply enumS.injective
            exact Subtype.ext (heq.trans (by simp [i₀]))
          simp [hii, hne]
      simp_rw [hterm]
      simp
    · simp only [hjS, ite_false]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hne : (enumS i).1 ≠ j := fun heq => hjS (heq ▸ (enumS i).2)
      simp [hne]
  have hP_sub_p : ‖P - p‖ ≤ 2 * ‖p * p - p‖ := by
    refine ContinuousLinearMap.opNorm_le_bound (P - p)
      (mul_nonneg (by norm_num) (norm_nonneg _)) fun x => ?_
    have hx_repr : x = ∑ j : Fin k, inner ℂ (e j) x • e j := (e.sum_repr' x).symm
    have hPp_x : (P - p) x = ∑ j : Fin k,
        ((((if j ∈ S then (1 : ℝ) else 0) - lam j : ℝ) : ℂ) * inner ℂ (e j) x) • e j := by
      conv_lhs => rw [hx_repr]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [sub_apply, map_smul, map_smul, hP_eig j, heig j]
      by_cases hjS : j ∈ S
      · simp only [hjS, ite_true, Complex.ofReal_sub, Complex.ofReal_one, sub_mul, one_mul,
          sub_smul, smul_smul]
        rw [mul_comm (inner ℂ (e j) x)]
      · simp only [hjS, ite_false, smul_zero, zero_sub, smul_smul, Complex.ofReal_neg,
          neg_mul, neg_smul]
        rw [mul_comm (inner ℂ (e j) x)]
    have hpp_x : (p * p - p) x = ∑ j : Fin k,
        (((lam j ^ 2 - lam j : ℝ) : ℂ) * inner ℂ (e j) x) • e j := by
      conv_lhs => rw [hx_repr]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [sub_apply, map_smul, map_smul]
      have hpp_ej : (p * p) (e j) = (((lam j ^ 2 : ℝ) : ℂ)) • e j := by
        change p (p (e j)) = _
        rw [heig j, map_smul, heig j, smul_smul]
        push_cast; rw [sq]
      rw [hpp_ej, heig j, smul_smul, smul_smul, ← sub_smul, ← mul_sub,
        mul_comm (inner ℂ (e j) x), ← Complex.ofReal_sub]
    have hsq_le : ‖(P - p) x‖ ^ 2 ≤ (2 * ‖p * p - p‖ * ‖x‖) ^ 2 := by
      rw [hPp_x, orthonormal_sum_norm_sq e]
      have h1 : ∑ j : Fin k,
          ‖(((if j ∈ S then (1 : ℝ) else 0) - lam j : ℝ) : ℂ) * inner ℂ (e j) x‖ ^ 2 ≤
          4 * ∑ j : Fin k, ‖((lam j ^ 2 - lam j : ℝ) : ℂ) * inner ℂ (e j) x‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        simp only [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        have hlj := hlam_bounds j
        have hcoef : ((if j ∈ S then (1 : ℝ) else 0) - lam j) ^ 2 ≤
            4 * (lam j ^ 2 - lam j) ^ 2 := by
          by_cases hjS : j ∈ S
          · have hge : (1 / 2 : ℝ) ≤ lam j := (Finset.mem_filter.mp hjS).2
            simp only [hjS, ite_true]
            have h1 : (1 : ℝ) ≤ (2 * lam j) ^ 2 := by nlinarith
            have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (1 - lam j))
            linarith
          · have hlt : lam j < 1 / 2 := by
              by_contra hge
              push Not at hge
              exact hjS (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hge⟩)
            simp only [hjS, ite_false]
            have h1 : (1 : ℝ) ≤ (2 * (1 - lam j)) ^ 2 := by nlinarith
            have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (lam j))
            linarith
        have hm := mul_le_mul_of_nonneg_right hcoef (sq_nonneg ‖inner ℂ (e j) x‖)
        linarith
      have h2 : ∑ j : Fin k, ‖((lam j ^ 2 - lam j : ℝ) : ℂ) * inner ℂ (e j) x‖ ^ 2 =
          ‖(p * p - p) x‖ ^ 2 := by
        rw [hpp_x, orthonormal_sum_norm_sq e]
      have h3 : ‖(p * p - p) x‖ ≤ ‖p * p - p‖ * ‖x‖ := ContinuousLinearMap.le_opNorm _ x
      have h4 : ‖(p * p - p) x‖ ^ 2 ≤ (‖p * p - p‖ * ‖x‖) ^ 2 := by
        nlinarith [norm_nonneg ((p * p - p) x), norm_nonneg (p * p - p), norm_nonneg x]
      have h4' : 4 * (‖p * p - p‖ * ‖x‖) ^ 2 = (2 * ‖p * p - p‖ * ‖x‖) ^ 2 := by ring
      linarith
    have hnn : 0 ≤ 2 * ‖p * p - p‖ * ‖x‖ := by positivity
    exact (sq_le_sq₀ (norm_nonneg _) hnn).mp hsq_le
  exact ⟨r, U, hr_pos, hU_norm_le, hUadj_U, hP_sub_p⟩

private lemma matC_compress_unitary_bound {k : ℕ} {A B p P : MatC k} {ε₀ : ℝ}
    (hA_le : ‖A‖ ≤ 1) (hB_le : ‖B‖ ≤ 1)
    (hPp : ‖P - p‖ < 2 * ε₀) (hAp : ‖A * p - A‖ < ε₀) (hAB : ‖A * B - p‖ < ε₀) :
    ‖A * P * B - P‖ < 6 * ε₀ := by
  have hsplit : A * P * B - P =
      A * (P - p) * B + (A * p - A) * B + (A * B - p) + (p - P) := by
    rw [mul_sub, sub_mul, sub_mul, sub_add_sub_cancel, sub_add_sub_cancel, sub_add_sub_cancel]
  have ht1 : ‖A * (P - p) * B‖ ≤ ‖P - p‖ := by
    calc ‖A * (P - p) * B‖ ≤ ‖A * (P - p)‖ * ‖B‖ := norm_mul_le _ _
      _ ≤ (‖A‖ * ‖P - p‖) * ‖B‖ :=
          mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ (1 * ‖P - p‖) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hA_le (norm_nonneg _)) hB_le
            (norm_nonneg _) (by positivity)
      _ = ‖P - p‖ := by ring
  have ht2 : ‖(A * p - A) * B‖ < ε₀ := by
    calc ‖(A * p - A) * B‖ ≤ ‖A * p - A‖ * ‖B‖ := norm_mul_le _ _
      _ ≤ ‖A * p - A‖ * 1 := mul_le_mul_of_nonneg_left hB_le (norm_nonneg _)
      _ = ‖A * p - A‖ := mul_one _
      _ < ε₀ := hAp
  have ht4 : ‖p - P‖ = ‖P - p‖ := norm_sub_rev _ _
  have hsum_le : ‖A * P * B - P‖ ≤
      ‖A * (P - p) * B‖ + ‖(A * p - A) * B‖ + ‖A * B - p‖ + ‖p - P‖ := by
    rw [hsplit]
    have h1 := norm_add_le (A * (P - p) * B + (A * p - A) * B + (A * B - p)) (p - P)
    have h2 := norm_add_le (A * (P - p) * B + (A * p - A) * B) (A * B - p)
    have h3 := norm_add_le (A * (P - p) * B) ((A * p - A) * B)
    linarith
  linarith

private lemma exists_asymptotically_unital_cp {H : Type} [Group H]
    (hqd : IsQuasidiagonal (ReducedGroupCStar H)) (F : Finset H) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (r : ℕ), 0 < r ∧ ∃ ψ : ReducedGroupCStar H →ₗ[ℂ] MatC r,
      IsCompletelyPositive ψ ∧
      (∀ a, ‖ψ a‖ ≤ ‖a‖) ∧
      ‖ψ 1 - 1‖ < δ ∧
      ∀ h ∈ F, ‖ψ (uGen h) * star (ψ (uGen h)) - 1‖ < δ := by
  classical
  rcases hqd with ⟨k, φ, hcp, hcontr, hnorm, hmult⟩
  let ε₀ : ℝ := min (δ / 16) (1 / 16)
  have hε₀ : 0 < ε₀ := lt_min (by positivity) (by norm_num)
  have h1_norm : ‖(1 : ReducedGroupCStar H)‖ = 1 := by
    rw [← uGen_one, uGen_norm]
  have hev1 : ∀ᶠ n in atTop, (3 / 4 : ℝ) < ‖φ n 1‖ := by
    have ht := hnorm 1
    rw [h1_norm] at ht
    exact ht.eventually (Ioi_mem_nhds (by norm_num : (3 / 4 : ℝ) < 1))
  have hev2 : ∀ᶠ n in atTop, ‖φ n (1 * 1) - φ n 1 * φ n 1‖ < ε₀ :=
    (hmult 1 1).eventually (Iio_mem_nhds hε₀)
  have hev3 : ∀ᶠ n in atTop, ∀ h ∈ F,
      ‖φ n (uGen h * 1) - φ n (uGen h) * φ n 1‖ < ε₀ ∧
      ‖φ n (uGen h * star (uGen h)) - φ n (uGen h) * φ n (star (uGen h))‖ < ε₀ := by
    rw [Filter.eventually_all_finset]
    intro h _
    exact ((hmult (uGen h) 1).eventually (Iio_mem_nhds hε₀)).and
      ((hmult (uGen h) (star (uGen h))).eventually (Iio_mem_nhds hε₀))
  rcases ((hev1.and hev2).and hev3).exists with ⟨n, ⟨hp_gt, hp_idem⟩, hF_mult⟩
  let p : MatC (k n) := φ n 1
  have hp_sa : IsSelfAdjoint p := by
    rw [IsSelfAdjoint, ← (hcp n).1 1, star_one]
  have hp_pos : ∀ v : EuclideanSpace ℂ (Fin (k n)), 0 ≤ (inner ℂ v (p v)).re := by
    intro v
    let Y1 : Matrix (Fin 1) (Fin 1) (ReducedGroupCStar H) := fun _ _ => 1
    have hY1 : (Y1.conjTranspose * Y1) 0 0 = 1 := by
      rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.conjTranspose_apply]
      simp [Y1]
    have h0 := (hcp n).2 1 Y1 (fun _ => v)
    simpa [p, hY1] using h0
  have hp_le1 : ‖p‖ ≤ 1 := by
    calc ‖p‖ ≤ ‖(1 : ReducedGroupCStar H)‖ := hcontr n 1
      _ = 1 := h1_norm
  rcases exists_spectral_proj_compress p hp_sa hp_pos hp_le1 hp_gt with
    ⟨r, U, hr_pos, hU_norm_le, hUadj_U, hP_sub_p⟩
  let Uadj : EuclideanSpace ℂ (Fin (k n)) →L[ℂ] EuclideanSpace ℂ (Fin r) :=
    ContinuousLinearMap.adjoint U
  have hUadj_norm_le : ‖Uadj‖ ≤ 1 := by
    rw [show ‖Uadj‖ = ‖U‖ from ContinuousLinearMap.adjoint.norm_map U]
    exact hU_norm_le
  let P : MatC (k n) := U.comp Uadj
  have hP_sub_p_lt : ‖P - p‖ < 2 * ε₀ := by
    have h1 : ‖p * p - p‖ = ‖φ n (1 * 1) - φ n 1 * φ n 1‖ := by
      dsimp only [p]
      rw [one_mul, norm_sub_rev]
    rw [h1] at hP_sub_p
    linarith
  let ψ : ReducedGroupCStar H →ₗ[ℂ] MatC r :=
    { toFun := fun a => Uadj.comp ((φ n a).comp U)
      map_add' := fun a b => by ext x; simp [map_add]
      map_smul' := fun c a => by ext x; simp [map_smul] }
  have hψ_cp : IsCompletelyPositive ψ := by
    refine ⟨fun a => ?_, fun m Y v => ?_⟩
    · rw [ContinuousLinearMap.star_eq_adjoint]
      dsimp [ψ]
      rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
        ContinuousLinearMap.adjoint_adjoint, ← ContinuousLinearMap.star_eq_adjoint, ← (hcp n).1 a]
      rfl
    · have hEq : ∀ i j : Fin m,
          inner ℂ (v i) (ψ ((Y.conjTranspose * Y) i j) (v j)) =
            inner ℂ (U (v i)) (φ n ((Y.conjTranspose * Y) i j) (U (v j))) := by
        intro i j
        dsimp [ψ, Uadj]
        exact ContinuousLinearMap.adjoint_inner_right U (v i) _
      simp_rw [hEq]
      exact (hcp n).2 m Y (fun i => U (v i))
  have hψ_contr : ∀ a, ‖ψ a‖ ≤ ‖a‖ := by
    intro a
    dsimp [ψ]
    calc ‖Uadj.comp ((φ n a).comp U)‖
      ≤ ‖Uadj‖ * ‖(φ n a).comp U‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * (‖φ n a‖ * ‖U‖) :=
          mul_le_mul hUadj_norm_le (ContinuousLinearMap.opNorm_comp_le _ _)
            (norm_nonneg _) zero_le_one
      _ ≤ 1 * (‖a‖ * 1) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul (hcontr n a) hU_norm_le (norm_nonneg _) (norm_nonneg _)) zero_le_one
      _ = ‖a‖ := by ring
  have hUPU : Uadj.comp (P.comp U) = 1 := by
    refine ContinuousLinearMap.ext fun x => ?_
    change Uadj (U (Uadj (U x))) = x
    have hx : Uadj (U x) = x := congrArg (fun T : MatC r => T x) hUadj_U
    rw [hx, hx]
  have hψ_one : ‖ψ 1 - 1‖ < δ := by
    have hEq : ψ 1 - 1 = Uadj.comp ((p - P).comp U) := by
      calc ψ 1 - 1 = Uadj.comp (p.comp U) - Uadj.comp (P.comp U) := by rw [hUPU]; rfl
        _ = Uadj.comp ((p - P).comp U) := by ext x; simp
    rw [hEq]
    have hle : ‖Uadj.comp ((p - P).comp U)‖ ≤ ‖P - p‖ := by
      calc ‖Uadj.comp ((p - P).comp U)‖
        ≤ ‖Uadj‖ * (‖p - P‖ * ‖U‖) :=
            le_trans (ContinuousLinearMap.opNorm_comp_le _ _)
              (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
        _ ≤ 1 * (‖p - P‖ * 1) :=
            mul_le_mul hUadj_norm_le
              (mul_le_mul_of_nonneg_left hU_norm_le (norm_nonneg _))
              (mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one
        _ = ‖P - p‖ := by rw [one_mul, mul_one, norm_sub_rev]
    have hε_le : ε₀ ≤ δ / 16 := min_le_left _ _
    linarith
  refine ⟨r, hr_pos, ψ, hψ_cp, hψ_contr, hψ_one, fun h hhF => ?_⟩
  rcases hF_mult h hhF with ⟨hm1, hm2⟩
  let A : MatC (k n) := φ n (uGen h)
  let B : MatC (k n) := φ n (star (uGen h))
  have hA_le : ‖A‖ ≤ 1 := le_trans (hcontr n (uGen h)) (le_of_eq (uGen_norm h))
  have hB_le : ‖B‖ ≤ 1 := by
    calc ‖B‖ ≤ ‖star (uGen h)‖ := hcontr n (star (uGen h))
      _ = ‖uGen h⁻¹‖ := by rw [uGen_star]
      _ = 1 := uGen_norm h⁻¹
  have hU_star : star (ψ (uGen h)) = Uadj.comp (B.comp U) := by
    rw [← hψ_cp.1 (uGen h)]
    rfl
  have hprod_eq : ψ (uGen h) * star (ψ (uGen h)) - 1 =
      Uadj.comp ((A * P * B - P).comp U) := by
    rw [hU_star]
    refine ContinuousLinearMap.ext fun x => ?_
    have h1 : (ψ (uGen h) * Uadj.comp (B.comp U)) x = Uadj ((A * P * B) (U x)) := rfl
    have h2 : (1 : MatC r) x = Uadj (P (U x)) := by
      have := congrArg (fun T : MatC r => T x) hUPU
      exact this.symm
    rw [sub_apply, h1, h2, ← map_sub]
    rfl
  rw [hprod_eq]
  have hle_comp : ‖Uadj.comp ((A * P * B - P).comp U)‖ ≤ ‖A * P * B - P‖ := by
    calc ‖Uadj.comp ((A * P * B - P).comp U)‖
      ≤ ‖Uadj‖ * (‖A * P * B - P‖ * ‖U‖) :=
          le_trans (ContinuousLinearMap.opNorm_comp_le _ _)
            (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
      _ ≤ 1 * (‖A * P * B - P‖ * 1) :=
          mul_le_mul hUadj_norm_le
            (mul_le_mul_of_nonneg_left hU_norm_le (norm_nonneg _))
            (mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one
      _ = ‖A * P * B - P‖ := by ring
  have hAp : ‖A * p - A‖ < ε₀ := by
    have h1 : ‖A * p - A‖ = ‖φ n (uGen h * 1) - φ n (uGen h) * φ n 1‖ := by
      dsimp only [A, p]
      rw [mul_one, norm_sub_rev]
    rw [h1]
    exact hm1
  have hAB : ‖A * B - p‖ < ε₀ := by
    have huu : uGen h * star (uGen h) = 1 := by
      rw [uGen_star, ← uGen_mul, mul_inv_cancel, uGen_one]
    have h1 : ‖A * B - p‖ =
        ‖φ n (uGen h * star (uGen h)) - φ n (uGen h) * φ n (star (uGen h))‖ := by
      dsimp only [A, B, p]
      rw [huu, norm_sub_rev]
    rw [h1]
    exact hm2
  have hbound : ‖A * P * B - P‖ < 6 * ε₀ :=
    matC_compress_unitary_bound hA_le hB_le hP_sub_p_lt hAp hAB
  have hε_le : ε₀ ≤ δ / 16 := min_le_left _ _
  linarith

/-! #### Block operators on `PiLp 2 (fun _ : Fin r => l2 H)` and `CFC.sqrt` -/

private abbrev Hr (H : Type) (r : ℕ) : Type := PiLp 2 (fun _ : Fin r => l2 H)

private noncomputable def hrProj {H : Type} {r : ℕ} (p : Fin r) : Hr H r →L[ℂ] l2 H :=
  ({ toFun := fun x => x p
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl } : Hr H r →ₗ[ℂ] l2 H).mkContinuous 1 fun x => by
    rw [one_mul]
    exact PiLp.norm_apply_le x p

private lemma hrProj_apply {H : Type} {r : ℕ} (p : Fin r) (x : Hr H r) :
    hrProj p x = x p := rfl

private noncomputable def hrInj {H : Type} {r : ℕ} (q : Fin r) : l2 H →L[ℂ] Hr H r :=
  ({ toFun := fun ξ => WithLp.toLp 2 (Pi.single q ξ : Fin r → l2 H)
     map_add' := fun ξ η => by
       ext i; simp [Pi.single_apply]; split_ifs <;> simp
     map_smul' := fun c ξ => by
       ext i; simp [Pi.single_apply]
     norm_map' := fun ξ => by
       classical
       have hsq : ‖WithLp.toLp 2 (Pi.single q ξ : Fin r → l2 H)‖ ^ 2 = ‖ξ‖ ^ 2 := by
         rw [PiLp.norm_sq_eq_of_L2]
         have hterm : ∀ i : Fin r, ‖(Pi.single q ξ : Fin r → l2 H) i‖ ^ 2 =
             if i = q then ‖ξ‖ ^ 2 else 0 := by
           intro i
           by_cases hi : i = q
           · subst hi; simp
           · simp [hi]
         simp_rw [hterm]
         simp
       exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq } :
    l2 H →ₗᵢ[ℂ] Hr H r).toContinuousLinearMap

private lemma hrInj_apply {H : Type} {r : ℕ} (q : Fin r) (ξ : l2 H) (i : Fin r) :
    hrInj q ξ i = (Pi.single q ξ : Fin r → l2 H) i := rfl

private lemma hrProj_comp_hrInj {H : Type} {r : ℕ} (p q : Fin r) :
    (hrProj (H := H) p).comp (hrInj q) = if p = q then 1 else 0 := by
  ext ξ g
  by_cases hpq : p = q
  · subst hpq; simp [hrProj_apply, hrInj_apply]
  · simp [hpq, hrProj_apply, hrInj_apply]

private lemma sum_hrInj_comp_hrProj {H : Type} {r : ℕ} :
    (∑ p : Fin r, (hrInj (H := H) p).comp (hrProj p)) = 1 := by
  ext x i g
  simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply,
    hrProj_apply, one_apply_eq_self]
  have h1 : (∑ p : Fin r, hrInj (H := H) p (x p)) i = x i := by
    change (WithLp.ofLp (∑ p : Fin r, hrInj (H := H) p (x p))) i = x i
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    have hterm : ∀ p : Fin r, (hrInj (H := H) p (x p)) i =
        if p = i then x i else 0 := by
      intro p
      rw [hrInj_apply]
      by_cases hpi : p = i
      · subst hpi; simp
      · simp [hpi]
    simp_rw [hterm]
    simp
  exact congrArg (fun ξ : l2 H => ξ g) h1

private lemma adjoint_hrInj {H : Type} {r : ℕ} (p : Fin r) :
    ContinuousLinearMap.adjoint (hrInj (H := H) p) = hrProj p := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x ξ
  rw [PiLp.inner_apply]
  have hterm : ∀ i : Fin r, inner ℂ (x i) (hrInj p ξ i) =
      if i = p then inner ℂ (x p) ξ else 0 := by
    intro i
    by_cases hip : i = p
    · subst hip; simp [hrInj_apply]
    · simp [hrInj_apply, hip]
  simp_rw [hterm]
  simp [hrProj_apply]

private lemma adjoint_hrProj {H : Type} {r : ℕ} (p : Fin r) :
    ContinuousLinearMap.adjoint (hrProj (H := H) p) = hrInj p := by
  rw [← adjoint_hrInj p, ContinuousLinearMap.adjoint_adjoint]

private noncomputable def matEntry {H : Type} {r : ℕ} (T : Hr H r →L[ℂ] Hr H r)
    (p q : Fin r) : l2 H →L[ℂ] l2 H :=
  (hrProj p).comp (T.comp (hrInj q))

private noncomputable def blockOp {H : Type} {r : ℕ}
    (A : Matrix (Fin r) (Fin r) (l2 H →L[ℂ] l2 H)) : Hr H r →L[ℂ] Hr H r :=
  ∑ p : Fin r, ∑ q : Fin r, (hrInj p).comp ((A p q).comp (hrProj q))

private lemma matEntry_blockOp {H : Type} {r : ℕ}
    (A : Matrix (Fin r) (Fin r) (l2 H →L[ℂ] l2 H)) (p q : Fin r) :
    matEntry (blockOp A) p q = A p q := by
  dsimp [matEntry, blockOp]
  ext ξ g
  simp only [ContinuousLinearMap.comp_apply, FunLike.coe_sum, Finset.sum_apply, hrProj_apply]
  have h1 : (∑ i : Fin r, ∑ j : Fin r, hrInj (H := H) i ((A i j) (hrInj q ξ j))) p = A p q ξ := by
    change (WithLp.ofLp (∑ i : Fin r, ∑ j : Fin r, hrInj (H := H) i ((A i j) (hrInj q ξ j)))) p =
      A p q ξ
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    have houter : ∀ i : Fin r,
        (WithLp.ofLp (∑ j : Fin r, hrInj (H := H) i ((A i j) (hrInj q ξ j)))) p =
          if i = p then A p q ξ else 0 := by
      intro i
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      by_cases hip : i = p
      · subst hip
        have hinner : ∀ j : Fin r,
            (hrInj (H := H) i ((A i j) (hrInj q ξ j))) i =
              if j = q then A i q ξ else 0 := by
          intro j
          rw [hrInj_apply, Pi.single_eq_same, hrInj_apply]
          by_cases hjq : j = q
          · subst hjq; simp
          · simp [hjq]
        simp_rw [hinner]
        simp
      · simp only [hip, ite_false]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [hrInj_apply]
        exact Pi.single_eq_of_ne (Ne.symm hip) _
    simp_rw [houter]
    simp
  exact congrArg (fun η : l2 H => η g) h1

private lemma matEntry_mul {H : Type} {r : ℕ} (T S : Hr H r →L[ℂ] Hr H r) (p q : Fin r) :
    matEntry (T * S) p q = ∑ l : Fin r, matEntry T p l * matEntry S l q := by
  dsimp [matEntry]
  have h1 : T * S = T.comp ((∑ l : Fin r, (hrInj (H := H) l).comp (hrProj l)).comp S) := by
    rw [sum_hrInj_comp_hrProj]; ext x; rfl
  rw [h1]
  ext ξ g
  simp [ContinuousLinearMap.mul_def, map_sum]

private lemma matEntry_star {H : Type} {r : ℕ} (T : Hr H r →L[ℂ] Hr H r) (p q : Fin r) :
    matEntry (star T) p q = star (matEntry T q p) := by
  dsimp [matEntry]
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    adjoint_hrInj, adjoint_hrProj, ContinuousLinearMap.comp_assoc]

private lemma blockOp_apply_inner {H : Type} {r : ℕ}
    (A : Matrix (Fin r) (Fin r) (l2 H →L[ℂ] l2 H)) (x y : Hr H r) :
    inner ℂ x (blockOp A y) = ∑ p : Fin r, ∑ q : Fin r, inner ℂ (x p) (A p q (y q)) := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  have h1 : (blockOp A y) p = ∑ q : Fin r, A p q (y q) := by
    have h2 : (blockOp A y) p = hrProj p (blockOp A y) := rfl
    rw [h2]
    dsimp [blockOp]
    simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply, hrProj_apply]
    change (WithLp.ofLp (∑ i : Fin r, ∑ j : Fin r, hrInj (H := H) i ((A i j) (y j)))) p = _
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    have houter : ∀ i : Fin r,
        (WithLp.ofLp (∑ j : Fin r, hrInj (H := H) i ((A i j) (y j)))) p =
          if i = p then ∑ j : Fin r, A p j (y j) else 0 := by
      intro i
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      by_cases hip : i = p
      · subst hip; simp [hrInj_apply]
      · simp only [hip, ite_false]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [hrInj_apply]
        exact Pi.single_eq_of_ne (Ne.symm hip) _
    simp_rw [houter]
    simp
  rw [h1, inner_sum]

private lemma blockOp_conjTranspose {H : Type} {r : ℕ}
    (A : Matrix (Fin r) (Fin r) (l2 H →L[ℂ] l2 H)) :
    star (blockOp A) = blockOp A.conjTranspose := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  rw [← inner_conj_symm, blockOp_apply_inner,
    blockOp_apply_inner, map_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Matrix.conjTranspose_apply, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right, inner_conj_symm]

private noncomputable def matStarSubalg (H : Type) [Group H] (r : ℕ) :
    StarSubalgebra ℂ (Hr H r →L[ℂ] Hr H r) where
  carrier := {T | ∀ p q : Fin r, matEntry T p q ∈ ReducedGroupCStar H}
  mul_mem' := fun {T S} hT hS p q => by
    rw [matEntry_mul]
    exact sum_mem fun l _ => mul_mem (hT p l) (hS l q)
  one_mem' := fun p q => by
    have hEq : matEntry (1 : Hr H r →L[ℂ] Hr H r) p q = (hrProj p).comp (hrInj q) := by
      ext ξ g; rfl
    rw [hEq, hrProj_comp_hrInj]
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  add_mem' := fun {T S} hT hS p q => by
    have hEq : matEntry (T + S) p q = matEntry T p q + matEntry S p q := by
      ext ξ g; simp [matEntry]
    rw [hEq]
    exact add_mem (hT p q) (hS p q)
  zero_mem' := fun p q => by
    have hEq : matEntry (0 : Hr H r →L[ℂ] Hr H r) p q = 0 := by
      ext ξ g; simp [matEntry]
    rw [hEq]
    exact zero_mem _
  algebraMap_mem' := fun c p q => by
    have hEq : matEntry (algebraMap ℂ (Hr H r →L[ℂ] Hr H r) c) p q =
        c • (if p = q then (1 : l2 H →L[ℂ] l2 H) else 0) := by
      rw [← hrProj_comp_hrInj p q]
      ext ξ g
      simp [matEntry, Algebra.algebraMap_eq_smul_one]
    rw [hEq]
    split_ifs
    · exact SMulMemClass.smul_mem c (one_mem _)
    · rw [smul_zero]; exact zero_mem _
  star_mem' := fun {T} hT p q => by
    rw [matEntry_star]
    exact star_mem (hT q p)

private lemma isClosed_matStarSubalg {H : Type} [Group H] (r : ℕ) :
    IsClosed (matStarSubalg H r : Set (Hr H r →L[ℂ] Hr H r)) := by
  have hEq : (matStarSubalg H r : Set (Hr H r →L[ℂ] Hr H r)) =
      ⋂ (p : Fin r) (q : Fin r),
        (fun T : Hr H r →L[ℂ] Hr H r => matEntry T p q) ⁻¹' (ReducedGroupCStar H : Set _) := by
    ext T; simp [matStarSubalg]
  rw [hEq]
  refine isClosed_iInter fun p => isClosed_iInter fun q => ?_
  have hcont : Continuous (fun T : Hr H r →L[ℂ] Hr H r => matEntry T p q) := by
    let L : (Hr H r →L[ℂ] Hr H r) →L[ℂ] (l2 H →L[ℂ] l2 H) :=
      (ContinuousLinearMap.compL ℂ (l2 H) (Hr H r) (l2 H) (hrProj p)).comp
        ((ContinuousLinearMap.compL ℂ (l2 H) (Hr H r) (Hr H r)).flip (hrInj q))
    exact L.continuous
  exact isClosed_reducedGroupCStar.preimage hcont

private lemma exists_sqrt_in_closed_starSubalgebra
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (s : StarSubalgebra ℂ (E →L[ℂ] E)) (hs : IsClosed (s : Set (E →L[ℂ] E)))
    (T : E →L[ℂ] E) (hT_mem : T ∈ s) (hT_nonneg : (0 : E →L[ℂ] E) ≤ T) :
    ∃ S : E →L[ℂ] E, S ∈ s ∧ star S * S = T := by
  let S : E →L[ℂ] E := cfc (Real.sqrt : ℝ → ℝ) T
  have hS_mem : S ∈ s :=
    cfc_mem (𝕜 := ℝ) (𝕜' := ℂ) (hs := hs) Real.sqrt hT_mem
  have hS_sq : star S * S = T := by
    have hS_sa : star S = S := by
      dsimp [S]
      rw [← cfc_star Real.sqrt T]
      simp only [star_trivial]
    rw [hS_sa]
    dsimp [S]
    rw [← cfc_mul Real.sqrt Real.sqrt T Real.continuous_sqrt.continuousOn
      Real.continuous_sqrt.continuousOn]
    have hcongr : cfc (fun x : ℝ => Real.sqrt x * Real.sqrt x) T = cfc (id : ℝ → ℝ) T :=
      cfc_congr fun x hx =>
        Real.mul_self_sqrt (spectrum_nonneg_of_nonneg hT_nonneg hx)
    rw [hcongr, cfc_id ℝ T]
  exact ⟨S, hS_mem, hS_sq⟩

private lemma exists_mat_sqrt {H : Type} [Group H] {r : ℕ}
    (X : Matrix (Fin r) (Fin r) (ReducedGroupCStar H))
    (hX_sa : X.conjTranspose = X)
    (hX_pos : ∀ v : Hr H r, 0 ≤ (inner ℂ v (blockOp (X.map Subtype.val) v)).re) :
    ∃ Y : Matrix (Fin r) (Fin r) (ReducedGroupCStar H), Y.conjTranspose * Y = X := by
  let T : Hr H r →L[ℂ] Hr H r := blockOp (X.map Subtype.val)
  have hT_mem : T ∈ matStarSubalg H r := by
    intro p q
    dsimp [T]
    rw [matEntry_blockOp]
    exact (X p q).2
  have hT_sa : IsSelfAdjoint T := by
    rw [IsSelfAdjoint]
    dsimp [T]
    rw [blockOp_conjTranspose]
    congr 1
    funext p q
    have h1 := congrArg (fun M : Matrix (Fin r) (Fin r) (ReducedGroupCStar H) => (M p q).1) hX_sa
    simpa [Matrix.conjTranspose_apply] using h1
  have hT_nonneg : (0 : Hr H r →L[ℂ] Hr H r) ≤ T := by
    rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff']
    refine ⟨hT_sa, fun v => ?_⟩
    have hsym : T.toLinearMap.IsSymmetric :=
      ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hT_sa
    have hreal : (inner ℂ (T v) v).im = 0 := by
      have h1 : inner ℂ (T v) v = star (inner ℂ (T v) v) := by
        calc inner ℂ (T v) v = inner ℂ v (T v) := hsym v v
          _ = star (inner ℂ (T v) v) := (inner_conj_symm v (T v)).symm
      have h2 := congrArg Complex.im h1
      simp only [Complex.star_def, Complex.conj_im] at h2
      linarith
    have hre_nonneg : 0 ≤ (inner ℂ (T v) v).re := by
      have h1 : inner ℂ (T v) v = inner ℂ v (T v) := hsym v v
      rw [h1]
      exact hX_pos v
    rw [Complex.nonneg_iff]
    exact ⟨hre_nonneg, hreal.symm⟩
  rcases exists_sqrt_in_closed_starSubalgebra (matStarSubalg H r) (isClosed_matStarSubalg r)
      T hT_mem hT_nonneg with ⟨S, hS_mem, hS_sq⟩
  let Y : Matrix (Fin r) (Fin r) (ReducedGroupCStar H) :=
    fun p q => ⟨matEntry S p q, hS_mem p q⟩
  refine ⟨Y, ?_⟩
  funext p q
  apply Subtype.ext
  have h1 : matEntry (star S * S) p q = matEntry T p q := by rw [hS_sq]
  have h2 : matEntry T p q = (X p q).1 := matEntry_blockOp (X.map Subtype.val) p q
  rw [matEntry_mul] at h1
  have h3 : ((Y.conjTranspose * Y) p q).1 =
      ∑ l : Fin r, matEntry (star S) p l * matEntry S l q := by
    rw [Matrix.mul_apply, AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Matrix.conjTranspose_apply, MulMemClass.coe_mul, StarMemClass.coe_star, matEntry_star]
  exact h3.trans (h1.trans h2)

private noncomputable def finsuppToL2 {H : Type} (v : H →₀ ℂ) : l2 H :=
  ⟨fun g => v g, by
    show Memℓp (fun g : H => v g) 2
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    exact summable_of_ne_finset_zero (s := v.support) fun g hg => by
      have : v g = 0 := Finsupp.notMem_support_iff.mp hg
      simp [this]⟩

private lemma finsuppToL2_apply {H : Type} (v : H →₀ ℂ) (g : H) :
    finsuppToL2 v g = v g := rfl

private lemma finsuppToL2_inner_leftReg {H : Type} [Group H] (h : H) (u v : H →₀ ℂ) :
    inner ℂ (finsuppToL2 u) (leftReg h (finsuppToL2 v)) =
      ∑ g ∈ u.support, star (u g) * v (h⁻¹ * g) := by
  rw [lp.inner_eq_tsum]
  rw [tsum_eq_sum (s := u.support)]
  · refine Finset.sum_congr rfl fun g _ => ?_
    simp [finsuppToL2_apply, leftReg_apply, mul_comm]
  · intro g hg
    have : u g = 0 := Finsupp.notMem_support_iff.mp hg
    simp [finsuppToL2_apply, this]

private lemma finsuppToL2_dense {H : Type} (ξ : l2 H) :
    ∀ ε : ℝ, 0 < ε → ∃ v : H →₀ ℂ, ‖finsuppToL2 v - ξ‖ < ε := by
  classical
  intro ε hε
  have hhas : HasSum (fun g : H => lp.single 2 g (ξ g)) ξ :=
    lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) ξ
  rcases (Metric.tendsto_atTop.mp hhas) ε hε with ⟨s, hs⟩
  let v : H →₀ ℂ := ∑ g ∈ s, Finsupp.single g (ξ g)
  refine ⟨v, ?_⟩
  have hEq : finsuppToL2 v = ∑ g ∈ s, lp.single 2 g (ξ g) := by
    ext x
    simp only [finsuppToL2_apply, v, Finsupp.coe_finsetSum, Finset.sum_apply,
      Finsupp.single_apply, lp.coeFn_sum, lp.single_apply, Pi.single_apply]
    refine Finset.sum_congr rfl fun g _ => ?_
    by_cases hgx : g = x
    · subst hgx; simp
    · simp [hgx, Ne.symm hgx]
  rw [hEq, ← dist_eq_norm]
  exact hs s (Finset.Subset.refl s)

private lemma exists_finsupp_approx_of_cp {H : Type} [Group H] {r : ℕ}
    (ψ : ReducedGroupCStar H →ₗ[ℂ] MatC r) (hψ_cp : IsCompletelyPositive ψ)
    (F : Finset H) (η : ℝ) (hη : 0 < η) :
    ∃ (m : ℕ) (ζ : Fin m → Fin r → (H →₀ ℂ)),
      ∀ h ∈ F, ∀ p q : Fin r,
        ‖inner ℂ (EuclideanSpace.single p (1 : ℂ)) (ψ (uGen h) (EuclideanSpace.single q 1)) -
          ∑ i : Fin m, ∑ g ∈ (ζ i p).support, star (ζ i p g) * ζ i q (h⁻¹ * g)‖ < η := by
  classical
  let ι := F × Fin r × Fin r
  let E := ι → ℂ
  let evalVec : (Fin r → (H →₀ ℂ)) → E :=
    fun ζ a => inner ℂ (finsuppToL2 (ζ a.2.1)) (leftReg a.1.1 (finsuppToL2 (ζ a.2.2)))
  let C0 : Set E := {x | ∃ (m : ℕ) (ζ : Fin m → Fin r → (H →₀ ℂ)), x = ∑ i : Fin m, evalVec (ζ i)}
  have h0_mem : (0 : E) ∈ C0 := ⟨0, Fin.elim0, by simp⟩
  have hadd_mem : ∀ x ∈ C0, ∀ y ∈ C0, x + y ∈ C0 := by
    rintro x ⟨m₁, ζ₁, rfl⟩ y ⟨m₂, ζ₂, rfl⟩
    refine ⟨m₁ + m₂, Fin.append ζ₁ ζ₂, ?_⟩
    rw [Fin.sum_univ_add]
    simp [Fin.append_left, Fin.append_right]
  have hsmul_mem : ∀ (s : ℝ), 0 ≤ s → ∀ x ∈ C0, s • x ∈ C0 := by
    rintro s hs x ⟨m, ζ, rfl⟩
    refine ⟨m, fun i p => ((Real.sqrt s : ℝ) : ℂ) • ζ i p, ?_⟩
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ext a
    change s • evalVec (ζ i) a = evalVec (fun p => ((Real.sqrt s : ℝ) : ℂ) • ζ i p) a
    rw [Complex.real_smul]
    dsimp only [evalVec]
    let α : ℂ := ((Real.sqrt s : ℝ) : ℂ)
    have h1 : finsuppToL2 (α • ζ i a.2.1) = α • finsuppToL2 (ζ i a.2.1) := by
      ext g; simp [finsuppToL2_apply]
    have h2 : finsuppToL2 (α • ζ i a.2.2) = α • finsuppToL2 (ζ i a.2.2) := by
      ext g; simp [finsuppToL2_apply]
    change (s : ℂ) * inner ℂ (finsuppToL2 (ζ i a.2.1))
        (leftReg a.1.1 (finsuppToL2 (ζ i a.2.2))) =
      inner ℂ (finsuppToL2 (α • ζ i a.2.1))
        (leftReg a.1.1 (finsuppToL2 (α • ζ i a.2.2)))
    rw [h1, h2, map_smul, inner_smul_left, inner_smul_right]
    dsimp [α]
    rw [Complex.conj_ofReal, ← mul_assoc]
    have hsq : ((Real.sqrt s : ℝ) : ℂ) * ((Real.sqrt s : ℝ) : ℂ) = (s : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hs]
    rw [hsq]
  have hC0_conv : Convex ℝ C0 := by
    intro x hx y hy a b ha hb _
    exact hadd_mem _ (hsmul_mem a ha x hx) _ (hsmul_mem b hb y hy)
  let C : Set E := closure C0
  have hC_conv : Convex ℝ C := hC0_conv.closure
  have hC_closed : IsClosed C := isClosed_closure
  have hC_smul : ∀ (s : ℝ), 0 ≤ s → ∀ x ∈ C, s • x ∈ C := by
    intro s hs x hx
    have hcont : Continuous (fun y : E => s • y) := continuous_const_smul s
    have hsub : (fun y : E => s • y) '' C0 ⊆ C := by
      rintro _ ⟨y, hy, rfl⟩
      exact subset_closure (hsmul_mem s hs y hy)
    exact image_closure_subset_closure_image hcont ⟨x, hx, rfl⟩ |> fun h =>
      closure_minimal hsub hC_closed h
  let w : E := fun a =>
    inner ℂ (EuclideanSpace.single a.2.1 (1 : ℂ))
      (ψ (uGen a.1.1) (EuclideanSpace.single a.2.2 1))
  have hw_mem : w ∈ C := by
    by_contra hw
    rcases geometric_hahn_banach_closed_point hC_conv hC_closed hw with ⟨L, t, hLt, htLw⟩
    have ht_pos : 0 < t := by
      have := hLt 0 (subset_closure h0_mem)
      simpa using this
    have hL_nonpos : ∀ x ∈ C, L x ≤ 0 := by
      intro x hx
      by_contra hpos
      push Not at hpos
      let s : ℝ := t / L x + 1
      have hs : 0 ≤ s := by dsimp [s]; positivity
      have h1 := hLt (s • x) (hC_smul s hs x hx)
      rw [map_smul, smul_eq_mul] at h1
      have h2 : s * L x = t + L x := by
        dsimp [s]; field_simp [ne_of_gt hpos]
      linarith
    let M : E →ₗ[ℝ] ℝ := -L.toLinearMap
    have hM_nonneg : ∀ x ∈ C, 0 ≤ M x := fun x hx => by
      dsimp [M]; linarith [hL_nonpos x hx]
    have hMw_neg : M w < 0 := by dsimp [M]; linarith
    let c : ι → ℂ := fun a =>
      (M (Pi.single a (1 : ℂ)) : ℂ) - Complex.I * (M (Pi.single a Complex.I) : ℂ)
    have hM_eq : ∀ x : E, M x = (∑ a : ι, c a * x a).re := by
      intro x
      have hx_sum : x = ∑ a : ι,
          ((x a).re • (Pi.single a (1 : ℂ) : E) + (x a).im • (Pi.single a Complex.I : E)) := by
        ext b
        simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, Complex.real_smul,
          Pi.single_apply]
        have hterm : ∀ a : ι,
            ((x a).re : ℂ) * (if b = a then (1 : ℂ) else 0) +
              ((x a).im : ℂ) * (if b = a then Complex.I else 0) =
              if a = b then x b else 0 := by
          intro a
          by_cases hab : a = b
          · subst hab
            simp only [ite_true, mul_one]
            exact Complex.re_add_im (x a)
          · have hba : b ≠ a := Ne.symm hab
            simp [hab, hba]
        simp_rw [hterm]
        rw [Finset.sum_ite_eq']
        simp
      conv_lhs => rw [hx_sum]
      rw [map_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      dsimp [c]
      simp [Complex.mul_re, Complex.I_re, Complex.I_im]
      ring
    let X : Matrix (Fin r) (Fin r) (ReducedGroupCStar H) := fun p q =>
      ((1 / 2 : ℝ) : ℂ) • ∑ h : F,
        (c (h, p, q) • uGen h.1 + star (c (h, q, p)) • star (uGen h.1))
    have hX_sa : X.conjTranspose = X := by
      funext p q
      rw [Matrix.conjTranspose_apply]
      dsimp only [X]
      simp only [star_smul, star_sum, star_add, star_star]
      have hst : star (((1 / 2 : ℝ) : ℂ)) = ((1 / 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_ofReal]
      rw [hst]
      congr 1
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [add_comm]
    have hX_pos_fin : ∀ ζ : Fin r → (H →₀ ℂ),
        0 ≤ (inner ℂ (WithLp.toLp 2 (fun p => finsuppToL2 (ζ p)))
          (blockOp (X.map Subtype.val) (WithLp.toLp 2 (fun p => finsuppToL2 (ζ p))))).re := by
      intro ζ
      rw [blockOp_apply_inner]
      have hre : (∑ p : Fin r, ∑ q : Fin r,
          inner ℂ (finsuppToL2 (ζ p)) ((X p q).1 (finsuppToL2 (ζ q)))).re = M (evalVec ζ) := by
        rw [hM_eq (evalVec ζ), Complex.re_sum]
        have h1 : ∀ p q : Fin r,
            inner ℂ (finsuppToL2 (ζ p)) ((X p q).1 (finsuppToL2 (ζ q))) =
              ((1 / 2 : ℝ) : ℂ) * ∑ h : F,
                (c (h, p, q) * inner ℂ (finsuppToL2 (ζ p)) (leftReg h.1 (finsuppToL2 (ζ q))) +
                  star (c (h, q, p)) *
                    star (inner ℂ (finsuppToL2 (ζ q)) (leftReg h.1 (finsuppToL2 (ζ p))))) := by
          intro p q
          have hXpq : (X p q).1 = ((1 / 2 : ℝ) : ℂ) • ∑ h : F,
              (c (h, p, q) • leftReg h.1 + star (c (h, q, p)) • star (leftReg h.1)) := by
            simp [X, uGen]
          rw [hXpq, smul_apply, inner_smul_right,
            FunLike.coe_sum, Finset.sum_apply, inner_sum]
          congr 1
          refine Finset.sum_congr rfl fun h _ => ?_
          rw [add_apply, smul_apply, smul_apply, inner_add_right, inner_smul_right,
            inner_smul_right]
          congr 1
          rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
            ← inner_conj_symm, starRingEnd_apply]
        simp_rw [h1]
        rw [Complex.re_sum]
        have hsum_split :
            (∑ p : Fin r, (∑ q : Fin r, (((1 / 2 : ℝ) : ℂ) * ∑ h : F,
              (c (h, p, q) * evalVec ζ (h, p, q) +
                star (c (h, q, p)) * star (evalVec ζ (h, q, p))))).re) =
            ∑ h : F, ∑ p : Fin r, ∑ q : Fin r, (c (h, p, q) * evalVec ζ (h, p, q)).re := by
          have hstep1 : ∀ p q : Fin r,
              ((((1 / 2 : ℝ) : ℂ) * ∑ h : F,
                (c (h, p, q) * evalVec ζ (h, p, q) +
                  star (c (h, q, p)) * star (evalVec ζ (h, q, p)))).re) =
              (1 / 2 : ℝ) * ∑ h : F, (c (h, p, q) * evalVec ζ (h, p, q)).re +
              (1 / 2 : ℝ) * ∑ h : F, (c (h, q, p) * evalVec ζ (h, q, p)).re := by
            intro p q
            rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
              Complex.re_sum]
            simp_rw [Complex.add_re]
            rw [Finset.sum_add_distrib, mul_add]
            congr 2
            refine Finset.sum_congr rfl fun h _ => ?_
            rw [← star_mul, mul_comm (evalVec ζ (h, q, p)), Complex.star_def, Complex.conj_re]
          simp_rw [Complex.re_sum, hstep1, Finset.sum_add_distrib]
          have hswap : (∑ p : Fin r, ∑ q : Fin r,
              (1 / 2 : ℝ) * ∑ h : F, (c (h, q, p) * evalVec ζ (h, q, p)).re) =
              ∑ p : Fin r, ∑ q : Fin r,
              (1 / 2 : ℝ) * ∑ h : F, (c (h, p, q) * evalVec ζ (h, p, q)).re :=
            Finset.sum_comm
          rw [hswap]
          have hdouble : ∀ a : ℝ, a + a = 2 * a := fun a => by ring
          rw [hdouble]
          trans ∑ p : Fin r, ∑ q : Fin r, ∑ h : F, (c (h, p, q) * evalVec ζ (h, p, q)).re
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun q _ => by ring
          · calc ∑ p : Fin r, ∑ q : Fin r, ∑ h : F, (c (h, p, q) * evalVec ζ (h, p, q)).re
              = ∑ p : Fin r, ∑ h : F, ∑ q : Fin r, (c (h, p, q) * evalVec ζ (h, p, q)).re :=
                  Finset.sum_congr rfl fun p _ => Finset.sum_comm
              _ = ∑ h : F, ∑ p : Fin r, ∑ q : Fin r, (c (h, p, q) * evalVec ζ (h, p, q)).re :=
                  Finset.sum_comm
        have hEq_eval : ∀ (p q : Fin r) (h : F),
            inner ℂ (finsuppToL2 (ζ p)) (leftReg h.1 (finsuppToL2 (ζ q))) = evalVec ζ (h, p, q) :=
          fun _ _ _ => rfl
        simp_rw [hEq_eval]
        rw [hsum_split]
        dsimp only [ι]
        simp_rw [Fintype.sum_prod_type]
      change 0 ≤ (∑ p : Fin r, ∑ q : Fin r,
          inner ℂ (finsuppToL2 (ζ p)) ((X p q).1 (finsuppToL2 (ζ q)))).re
      rw [hre]
      exact hM_nonneg (evalVec ζ) (subset_closure ⟨1, fun _ => ζ, by simp⟩)
    have hX_pos : ∀ v : Hr H r, 0 ≤ (inner ℂ v (blockOp (X.map Subtype.val) v)).re := by
      intro v
      let g : Hr H r → ℝ := fun u => (inner ℂ u (blockOp (X.map Subtype.val) u)).re
      have hg_cont : Continuous g :=
        Complex.continuous_re.comp
          (continuous_id.inner (blockOp (X.map Subtype.val)).continuous)
      by_contra hneg
      push Not at hneg
      have hopen : IsOpen {u : Hr H r | g u < 0} := isOpen_lt hg_cont continuous_const
      rcases Metric.isOpen_iff.mp hopen v hneg with ⟨ρ, hρ, hball⟩
      have hpick : ∀ p : Fin r, ∃ u : H →₀ ℂ,
          ‖finsuppToL2 u - v p‖ < ρ / ((r : ℝ) + 1) :=
        fun p => finsuppToL2_dense (v p) (ρ / ((r : ℝ) + 1)) (by positivity)
      choose ζ hζ using hpick
      let v' : Hr H r := WithLp.toLp 2 (fun p => finsuppToL2 (ζ p))
      have hdist : dist v' v < ρ := by
        rw [dist_eq_norm]
        have hsq : ‖v' - v‖ ^ 2 ≤ ((r : ℝ) * (ρ / ((r : ℝ) + 1))) ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2]
          have h1 : ∑ p : Fin r, ‖(v' - v) p‖ ^ 2 ≤
              ∑ _p : Fin r, (ρ / ((r : ℝ) + 1)) ^ 2 := by
            refine Finset.sum_le_sum fun p _ => ?_
            have hp : ‖finsuppToL2 (ζ p) - v p‖ < ρ / ((r : ℝ) + 1) := hζ p
            change ‖finsuppToL2 (ζ p) - v p‖ ^ 2 ≤ _
            nlinarith [norm_nonneg (finsuppToL2 (ζ p) - v p)]
          have h2 : ∑ _p : Fin r, (ρ / ((r : ℝ) + 1)) ^ 2 =
              (r : ℝ) * (ρ / ((r : ℝ) + 1)) ^ 2 := by
            simp [Finset.sum_const, nsmul_eq_mul]
          have h3 : (r : ℝ) * (ρ / ((r : ℝ) + 1)) ^ 2 ≤
              ((r : ℝ) * (ρ / ((r : ℝ) + 1))) ^ 2 := by
            by_cases hr0 : r = 0
            · subst hr0; simp
            · have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hr0
              nlinarith [sq_nonneg (ρ / ((r : ℝ) + 1))]
          linarith
        have hle : ‖v' - v‖ ≤ (r : ℝ) * (ρ / ((r : ℝ) + 1)) := by
          nlinarith [norm_nonneg (v' - v), mul_nonneg (Nat.cast_nonneg r)
            (div_nonneg (le_of_lt hρ) (by positivity : (0 : ℝ) ≤ (r : ℝ) + 1))]
        have hlt : (r : ℝ) * (ρ / ((r : ℝ) + 1)) < ρ := by
          have hr1 : (0 : ℝ) < (r : ℝ) + 1 := by positivity
          rw [mul_div_assoc', div_lt_iff₀ hr1]
          nlinarith
        exact lt_of_le_of_lt hle hlt
      have hlt0 : g v' < 0 := hball hdist
      have hge0 : 0 ≤ g v' := hX_pos_fin ζ
      linarith
    rcases exists_mat_sqrt X hX_sa hX_pos with ⟨Y, hY⟩
    have hcp_pos := hψ_cp.2 r Y (fun p => EuclideanSpace.single p (1 : ℂ))
    rw [hY] at hcp_pos
    have hEq_Mw : (∑ p : Fin r, ∑ q : Fin r,
        inner ℂ (EuclideanSpace.single p (1 : ℂ))
          (ψ (X p q) (EuclideanSpace.single q (1 : ℂ)))).re = M w := by
      rw [hM_eq w, Complex.re_sum]
      have h1 : ∀ p q : Fin r,
          inner ℂ (EuclideanSpace.single p (1 : ℂ))
            (ψ (X p q) (EuclideanSpace.single q (1 : ℂ))) =
          ((1 / 2 : ℝ) : ℂ) * ∑ h : F,
            (c (h, p, q) * w (h, p, q) + star (c (h, q, p)) * star (w (h, q, p))) := by
        intro p q
        simp only [X, map_smul, map_sum, map_add, smul_apply,
          FunLike.coe_sum, Finset.sum_apply, add_apply,
          inner_smul_right, inner_sum, inner_add_right]
        congr 1
        refine Finset.sum_congr rfl fun h _ => ?_
        congr 1
        rw [hψ_cp.1 (uGen h.1), ContinuousLinearMap.star_eq_adjoint,
          ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm, starRingEnd_apply]
      simp_rw [h1]
      have hstep1 : ∀ p q : Fin r,
          ((((1 / 2 : ℝ) : ℂ) * ∑ h : F,
            (c (h, p, q) * w (h, p, q) + star (c (h, q, p)) * star (w (h, q, p)))).re) =
          (1 / 2 : ℝ) * ∑ h : F, (c (h, p, q) * w (h, p, q)).re +
          (1 / 2 : ℝ) * ∑ h : F, (c (h, q, p) * w (h, q, p)).re := by
        intro p q
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          Complex.re_sum]
        simp_rw [Complex.add_re]
        rw [Finset.sum_add_distrib, mul_add]
        congr 2
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [← star_mul, mul_comm (w (h, q, p)), Complex.star_def, Complex.conj_re]
      simp_rw [Complex.re_sum, hstep1, Finset.sum_add_distrib]
      have hswap : (∑ p : Fin r, ∑ q : Fin r,
          (1 / 2 : ℝ) * ∑ h : F, (c (h, q, p) * w (h, q, p)).re) =
          ∑ p : Fin r, ∑ q : Fin r,
          (1 / 2 : ℝ) * ∑ h : F, (c (h, p, q) * w (h, p, q)).re := Finset.sum_comm
      rw [hswap]
      have hdouble : ∀ a : ℝ, a + a = 2 * a := fun a => by ring
      rw [hdouble]
      have h2 : 2 * ∑ p : Fin r, ∑ q : Fin r,
          (1 / 2 : ℝ) * ∑ h : F, (c (h, p, q) * w (h, p, q)).re =
          ∑ h : F, ∑ p : Fin r, ∑ q : Fin r, (c (h, p, q) * w (h, p, q)).re := by
        trans ∑ p : Fin r, ∑ q : Fin r, ∑ h : F, (c (h, p, q) * w (h, p, q)).re
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => by ring
        · calc ∑ p : Fin r, ∑ q : Fin r, ∑ h : F, (c (h, p, q) * w (h, p, q)).re
            = ∑ p : Fin r, ∑ h : F, ∑ q : Fin r, (c (h, p, q) * w (h, p, q)).re :=
                Finset.sum_congr rfl fun p _ => Finset.sum_comm
            _ = ∑ h : F, ∑ p : Fin r, ∑ q : Fin r, (c (h, p, q) * w (h, p, q)).re :=
                Finset.sum_comm
      rw [h2]
      dsimp only [ι]
      simp_rw [Fintype.sum_prod_type]
    linarith
  rcases Metric.mem_closure_iff.mp hw_mem η hη with ⟨x, ⟨m, ζ, rfl⟩, hdist⟩
  refine ⟨m, ζ, fun h hhF p q => ?_⟩
  have h1 : ‖w (⟨h, hhF⟩, p, q) - (∑ i : Fin m, evalVec (ζ i)) (⟨h, hhF⟩, p, q)‖ ≤
      ‖w - ∑ i : Fin m, evalVec (ζ i)‖ :=
    norm_le_pi_norm (w - ∑ i : Fin m, evalVec (ζ i)) (⟨h, hhF⟩, p, q)
  have h2 : (∑ i : Fin m, evalVec (ζ i)) (⟨h, hhF⟩, p, q) =
      ∑ i : Fin m, ∑ g ∈ (ζ i p).support, star (ζ i p g) * ζ i q (h⁻¹ * g) := by
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => finsuppToL2_inner_leftReg h (ζ i p) (ζ i q)
  rw [← h2]
  rw [dist_eq_norm] at hdist
  exact lt_of_le_of_lt h1 hdist

/-! ### Part 5: Rosenberg Step R3 (Hilbert-Schmidt kernel to Reiter P2) and Final Disproof -/

private lemma hs_norm_sq_eq_trace_mul_star {r : ℕ} (A : MatC r) :
    (∑ p : Fin r, ∑ q : Fin r,
      ‖inner ℂ (EuclideanSpace.single p (1 : ℂ)) (A (EuclideanSpace.single q 1))‖ ^ 2) =
    ∑ p : Fin r, (inner ℂ (EuclideanSpace.single p (1 : ℂ))
      ((A * star A) (EuclideanSpace.single p 1))).re := by
  let e : OrthonormalBasis (Fin r) ℂ (EuclideanSpace ℂ (Fin r)) :=
    EuclideanSpace.basisFun (Fin r) ℂ
  have he_eq : ∀ i : Fin r, e i = EuclideanSpace.single i (1 : ℂ) := by
    intro i; ext j; simp [e, EuclideanSpace.basisFun_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  have h1 : (A * star A) (EuclideanSpace.single p 1) = A (star A (EuclideanSpace.single p 1)) := rfl
  rw [h1, ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.adjoint_inner_left A,
    ← RCLike.re_to_complex, inner_self_eq_norm_sq]
  have hrepr : star A (EuclideanSpace.single p 1) =
      ∑ q : Fin r, inner ℂ (e q) (star A (EuclideanSpace.single p 1)) • e q :=
    (e.sum_repr' _).symm
  conv_rhs => rw [← ContinuousLinearMap.star_eq_adjoint, hrepr]
  rw [orthonormal_sum_norm_sq e]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [he_eq q, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    ← inner_conj_symm, RCLike.norm_conj]

private lemma sqrt_sub_sqrt_sq_le_sum_sq {α : Type*} (s : Finset α) (a b : α → ℂ) :
    (Real.sqrt (∑ i ∈ s, ‖a i‖ ^ 2) - Real.sqrt (∑ i ∈ s, ‖b i‖ ^ 2)) ^ 2 ≤
      ∑ i ∈ s, ‖a i - b i‖ ^ 2 := by
  have ha_nn : 0 ≤ ∑ i ∈ s, ‖a i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hb_nn : 0 ≤ ∑ i ∈ s, ‖b i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcs : (∑ i ∈ s, ‖a i‖ * ‖b i‖) ^ 2 ≤ (∑ i ∈ s, ‖a i‖ ^ 2) * (∑ i ∈ s, ‖b i‖ ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq s (fun i => ‖a i‖) (fun i => ‖b i‖)
  have hcs' : ∑ i ∈ s, ‖a i‖ * ‖b i‖ ≤
      Real.sqrt (∑ i ∈ s, ‖a i‖ ^ 2) * Real.sqrt (∑ i ∈ s, ‖b i‖ ^ 2) := by
    rw [← Real.sqrt_mul ha_nn]
    exact Real.le_sqrt_of_sq_le hcs
  have hpoint : ∀ i ∈ s, ‖a i‖ ^ 2 + ‖b i‖ ^ 2 - 2 * (‖a i‖ * ‖b i‖) ≤ ‖a i - b i‖ ^ 2 := by
    intro i _
    have h1 : ‖a i‖ - ‖b i‖ ≤ ‖a i - b i‖ := norm_sub_norm_le _ _
    have h2 : ‖b i‖ - ‖a i‖ ≤ ‖a i - b i‖ := by
      rw [norm_sub_rev]; exact norm_sub_norm_le _ _
    nlinarith [norm_nonneg (a i - b i)]
  have hsum := Finset.sum_le_sum hpoint
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hsq_exp : (Real.sqrt (∑ i ∈ s, ‖a i‖ ^ 2) - Real.sqrt (∑ i ∈ s, ‖b i‖ ^ 2)) ^ 2 =
      (∑ i ∈ s, ‖a i‖ ^ 2) + (∑ i ∈ s, ‖b i‖ ^ 2) -
        2 * (Real.sqrt (∑ i ∈ s, ‖a i‖ ^ 2) * Real.sqrt (∑ i ∈ s, ‖b i‖ ^ 2)) := by
    nlinarith [Real.sq_sqrt ha_nn, Real.sq_sqrt hb_nn]
  linarith

private lemma hasReiterP2_of_isQuasidiagonal {H : Type} [Group H]
    (hqd : IsQuasidiagonal (ReducedGroupCStar H)) : HasReiterP2 H := by
  classical
  intro F ε hε
  let F₁ : Finset H := insert (1 : H) F
  let δ : ℝ := min (1 / 32 : ℝ) (ε ^ 2 / 32)
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  rcases exists_asymptotically_unital_cp hqd F₁ δ hδ with
    ⟨r, hr_pos, ψ, hψ_cp, hψ_contr, hψ_one, hψ_unit⟩
  have hr_real : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr_pos
  let η : ℝ := δ / (4 * (r : ℝ))
  have hη : 0 < η := by positivity
  rcases exists_finsupp_approx_of_cp ψ hψ_cp F₁ η hη with ⟨m, ζ, hζ⟩
  let M : H → Fin r → Fin r → ℂ := fun h p q =>
    ∑ i : Fin m, ∑ g ∈ (ζ i p).support, star (ζ i p g) * ζ i q (h⁻¹ * g)
  have hM_approx : ∀ h ∈ F₁,
      |∑ p : Fin r, ∑ q : Fin r, ‖M h p q‖ ^ 2 - (r : ℝ)| ≤ 2 * δ * (r : ℝ) := by
    intro h hhF₁
    let w : Fin r → Fin r → ℂ := fun p q =>
      inner ℂ (EuclideanSpace.single p (1 : ℂ)) (ψ (uGen h) (EuclideanSpace.single q 1))
    have hw_hs : |∑ p : Fin r, ∑ q : Fin r, ‖w p q‖ ^ 2 - (r : ℝ)| ≤ δ * (r : ℝ) := by
      rw [hs_norm_sq_eq_trace_mul_star (ψ (uGen h))]
      have hcard : (r : ℝ) = ∑ _p : Fin r, (1 : ℝ) := by simp
      conv_lhs => rw [hcard, ← Finset.sum_sub_distrib]
      calc |∑ p : Fin r, ((inner ℂ (EuclideanSpace.single p (1 : ℂ))
              ((ψ (uGen h) * star (ψ (uGen h))) (EuclideanSpace.single p 1))).re - 1)|
        ≤ ∑ p : Fin r, |(inner ℂ (EuclideanSpace.single p (1 : ℂ))
            ((ψ (uGen h) * star (ψ (uGen h))) (EuclideanSpace.single p 1))).re - 1| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _p : Fin r, δ := Finset.sum_le_sum fun p _ => by
            have h1 : (inner ℂ (EuclideanSpace.single p (1 : ℂ))
                ((ψ (uGen h) * star (ψ (uGen h))) (EuclideanSpace.single p 1))).re - 1 =
                (inner ℂ (EuclideanSpace.single p (1 : ℂ))
                  ((ψ (uGen h) * star (ψ (uGen h)) - 1) (EuclideanSpace.single p 1))).re := by
              have hself : (inner ℂ (EuclideanSpace.single p (1 : ℂ))
                  (EuclideanSpace.single p (1 : ℂ))).re = 1 := by
                rw [← RCLike.re_to_complex, inner_self_eq_norm_sq, PiLp.norm_single, norm_one,
                  one_pow]
              rw [sub_apply, one_apply_eq_self, inner_sub_right, Complex.sub_re, hself]
            rw [h1]
            have h2 : |(inner ℂ (EuclideanSpace.single p (1 : ℂ))
                ((ψ (uGen h) * star (ψ (uGen h)) - 1) (EuclideanSpace.single p 1))).re| ≤
                ‖inner ℂ (EuclideanSpace.single p (1 : ℂ))
                  ((ψ (uGen h) * star (ψ (uGen h)) - 1) (EuclideanSpace.single p 1))‖ :=
              Complex.abs_re_le_norm _
            have h3 : ‖inner ℂ (EuclideanSpace.single p (1 : ℂ))
                ((ψ (uGen h) * star (ψ (uGen h)) - 1) (EuclideanSpace.single p 1))‖ ≤
                ‖ψ (uGen h) * star (ψ (uGen h)) - 1‖ := by
              have hle := ContinuousLinearMap.le_opNorm
                (ψ (uGen h) * star (ψ (uGen h)) - 1) (EuclideanSpace.single p (1 : ℂ))
              have hnorm1 : ‖EuclideanSpace.single p (1 : ℂ)‖ = 1 := by
                rw [PiLp.norm_single, norm_one]
              rw [hnorm1, mul_one] at hle
              calc ‖inner ℂ (EuclideanSpace.single p (1 : ℂ)) _‖
                ≤ ‖EuclideanSpace.single p (1 : ℂ)‖ *
                    ‖(ψ (uGen h) * star (ψ (uGen h)) - 1) (EuclideanSpace.single p 1)‖ :=
                    norm_inner_le_norm _ _
                _ ≤ 1 * ‖ψ (uGen h) * star (ψ (uGen h)) - 1‖ := by
                    rw [hnorm1]; exact mul_le_mul_of_nonneg_left hle zero_le_one
                _ = ‖ψ (uGen h) * star (ψ (uGen h)) - 1‖ := one_mul _
            exact le_trans (le_trans h2 h3) (le_of_lt (hψ_unit h hhF₁))
        _ = δ * (r : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hdiff_hs : |∑ p : Fin r, ∑ q : Fin r, ‖M h p q‖ ^ 2 -
        ∑ p : Fin r, ∑ q : Fin r, ‖w p q‖ ^ 2| ≤ δ * (r : ℝ) := by
      rw [← Finset.sum_sub_distrib]
      calc |∑ p : Fin r, (∑ q : Fin r, ‖M h p q‖ ^ 2 - ∑ q : Fin r, ‖w p q‖ ^ 2)|
        ≤ ∑ p : Fin r, |∑ q : Fin r, (‖M h p q‖ ^ 2 - ‖w p q‖ ^ 2)| := by
            simp_rw [← Finset.sum_sub_distrib]
            exact Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ p : Fin r, ∑ q : Fin r, |‖M h p q‖ ^ 2 - ‖w p q‖ ^ 2| :=
            Finset.sum_le_sum fun p _ => Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _p : Fin r, ∑ _q : Fin r, (3 * η) := Finset.sum_le_sum fun p _ =>
            Finset.sum_le_sum fun q _ => by
              have hw_le : ‖w p q‖ ≤ 1 := by
                have hnp : ‖EuclideanSpace.single p (1 : ℂ)‖ = 1 := by
                  rw [PiLp.norm_single, norm_one]
                have hnq : ‖EuclideanSpace.single q (1 : ℂ)‖ = 1 := by
                  rw [PiLp.norm_single, norm_one]
                have hle := ContinuousLinearMap.le_opNorm (ψ (uGen h))
                  (EuclideanSpace.single q (1 : ℂ))
                rw [hnq, mul_one] at hle
                calc ‖w p q‖ ≤ ‖EuclideanSpace.single p (1 : ℂ)‖ *
                      ‖ψ (uGen h) (EuclideanSpace.single q 1)‖ := norm_inner_le_norm _ _
                  _ ≤ 1 * ‖ψ (uGen h)‖ := by
                      rw [hnp]; exact mul_le_mul_of_nonneg_left hle zero_le_one
                  _ ≤ 1 * ‖uGen h‖ :=
                      mul_le_mul_of_nonneg_left (hψ_contr (uGen h)) zero_le_one
                  _ = 1 := by rw [uGen_norm, one_mul]
              have hd_lt : ‖w p q - M h p q‖ < η := hζ h hhF₁ p q
              have hη_le1 : η ≤ 1 := by
                have hδ_le : δ ≤ 1 / 32 := min_le_left _ _
                have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_pos
                dsimp [η]
                rw [div_le_one (by positivity)]
                linarith
              have hM_le : ‖M h p q‖ ≤ 2 := by
                have h1 : ‖M h p q‖ ≤ ‖w p q‖ + ‖w p q - M h p q‖ := by
                  have := norm_sub_le (w p q) (w p q - M h p q)
                  simpa using this
                linarith
              have hfac : ‖M h p q‖ ^ 2 - ‖w p q‖ ^ 2 =
                  (‖M h p q‖ - ‖w p q‖) * (‖M h p q‖ + ‖w p q‖) := by ring
              rw [hfac, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
              have hsub_le : |‖M h p q‖ - ‖w p q‖| ≤ η := by
                rw [abs_sub_comm]
                exact le_trans (abs_norm_sub_norm_le _ _) (le_of_lt hd_lt)
              have hadd_le : ‖M h p q‖ + ‖w p q‖ ≤ 3 := by linarith
              calc |‖M h p q‖ - ‖w p q‖| * (‖M h p q‖ + ‖w p q‖)
                ≤ η * 3 := mul_le_mul hsub_le hadd_le (add_nonneg (norm_nonneg _) (norm_nonneg _))
                    (le_of_lt hη)
                _ = 3 * η := by ring
        _ = (r : ℝ) * ((r : ℝ) * (3 * η)) := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ δ * (r : ℝ) := by
            dsimp [η]
            have hne : (r : ℝ) ≠ 0 := ne_of_gt hr_real
            have hcalc : (r : ℝ) * ((r : ℝ) * (3 * (δ / (4 * (r : ℝ))))) =
                (3 / 4 : ℝ) * δ * (r : ℝ) := by
              field_simp [hne]
            rw [hcalc]
            nlinarith
    have htri := abs_add_le
      (∑ p : Fin r, ∑ q : Fin r, ‖M h p q‖ ^ 2 - ∑ p : Fin r, ∑ q : Fin r, ‖w p q‖ ^ 2)
      (∑ p : Fin r, ∑ q : Fin r, ‖w p q‖ ^ 2 - (r : ℝ))
    have hEq : (∑ p : Fin r, ∑ q : Fin r, ‖M h p q‖ ^ 2 - ∑ p : Fin r, ∑ q : Fin r, ‖w p q‖ ^ 2) +
        (∑ p : Fin r, ∑ q : Fin r, ‖w p q‖ ^ 2 - (r : ℝ)) =
        ∑ p : Fin r, ∑ q : Fin r, ‖M h p q‖ ^ 2 - (r : ℝ) := by ring
    rw [hEq] at htri
    linarith
  let G₀ : Finset H := Finset.univ.biUnion fun i : Fin m =>
    Finset.univ.biUnion fun p : Fin r => (ζ i p).support
  let G₁ : Finset H := G₀ ∪ F₁.biUnion fun h => G₀.image fun g => h * g
  have hζ_zero_of_not_G₀ : ∀ (i : Fin m) (p : Fin r) (g : H), g ∉ G₀ → ζ i p g = 0 := by
    intro i p g hg
    apply Finsupp.notMem_support_iff.mp
    intro hmem
    exact hg (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
      Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, hmem⟩⟩)
  have hM_eq_G₁ : ∀ (h : H) (p q : Fin r),
      M h p q = ∑ i : Fin m, ∑ g ∈ G₁, star (ζ i p g) * ζ i q (h⁻¹ * g) := by
    intro h p q
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_subset (fun g hg => Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
        Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, hg⟩⟩)) fun g _ hg => ?_
    simp [Finsupp.notMem_support_iff.mp hg]
  let S : H → H → Fin m → Fin m → ℂ := fun g k i j =>
    ∑ p : Fin r, ζ i p g * star (ζ j p k)
  have hS_zero_left : ∀ g k i j, g ∉ G₀ → S g k i j = 0 := fun g k i j hg =>
    Finset.sum_eq_zero fun p _ => by simp [hζ_zero_of_not_G₀ i p g hg]
  have hS_zero_right : ∀ g k i j, k ∉ G₀ → S g k i j = 0 := fun g k i j hk =>
    Finset.sum_eq_zero fun p _ => by simp [hζ_zero_of_not_G₀ j p k hk]
  have hS_inner : ∀ h ∈ F₁,
      ∑ g ∈ G₁, ∑ k ∈ G₁, ∑ i : Fin m, ∑ j : Fin m,
        star (S g k i j) * S (h⁻¹ * g) (h⁻¹ * k) i j =
      ∑ p : Fin r, ∑ q : Fin r, ((‖M h p q‖ ^ 2 : ℝ) : ℂ) := by
    intro h _
    have hstep1 : ∀ g k i j,
        star (S g k i j) * S (h⁻¹ * g) (h⁻¹ * k) i j =
        ∑ p : Fin r, ∑ q : Fin r,
          (star (ζ i p g) * ζ i q (h⁻¹ * g)) * star (star (ζ j p k) * ζ j q (h⁻¹ * k)) := by
      intro g k i j
      dsimp [S]
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      simp only [map_mul, starRingEnd_self_apply]
      ring
    simp_rw [hstep1]
    let term : H → H → Fin m → Fin m → Fin r → Fin r → ℂ := fun g k i j p q =>
      (star (ζ i p g) * ζ i q (h⁻¹ * g)) * star (star (ζ j p k) * ζ j q (h⁻¹ * k))
    have hstepA :
        (∑ g ∈ G₁, ∑ k ∈ G₁, ∑ i : Fin m, ∑ j : Fin m, ∑ p : Fin r, ∑ q : Fin r,
          term g k i j p q) =
        ∑ g ∈ G₁, ∑ k ∈ G₁, ∑ p : Fin r, ∑ q : Fin r, ∑ i : Fin m, ∑ j : Fin m,
          term g k i j p q := by
      refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun k _ => ?_
      calc ∑ i : Fin m, ∑ j : Fin m, ∑ p : Fin r, ∑ q : Fin r, term g k i j p q
        = ∑ i : Fin m, ∑ p : Fin r, ∑ j : Fin m, ∑ q : Fin r, term g k i j p q :=
            Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ p : Fin r, ∑ i : Fin m, ∑ j : Fin m, ∑ q : Fin r, term g k i j p q :=
            Finset.sum_comm
        _ = ∑ p : Fin r, ∑ i : Fin m, ∑ q : Fin r, ∑ j : Fin m, term g k i j p q :=
            Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ p : Fin r, ∑ q : Fin r, ∑ i : Fin m, ∑ j : Fin m, term g k i j p q :=
            Finset.sum_congr rfl fun p _ => Finset.sum_comm
    have hstepB :
        (∑ g ∈ G₁, ∑ k ∈ G₁, ∑ p : Fin r, ∑ q : Fin r, ∑ i : Fin m, ∑ j : Fin m,
          term g k i j p q) =
        ∑ p : Fin r, ∑ q : Fin r, ∑ g ∈ G₁, ∑ k ∈ G₁, ∑ i : Fin m, ∑ j : Fin m,
          term g k i j p q := by
      calc ∑ g ∈ G₁, ∑ k ∈ G₁, ∑ p : Fin r, ∑ q : Fin r, ∑ i : Fin m, ∑ j : Fin m,
            term g k i j p q
        = ∑ g ∈ G₁, ∑ p : Fin r, ∑ k ∈ G₁, ∑ q : Fin r, ∑ i : Fin m, ∑ j : Fin m,
            term g k i j p q :=
            Finset.sum_congr rfl fun g _ => Finset.sum_comm
        _ = ∑ p : Fin r, ∑ g ∈ G₁, ∑ k ∈ G₁, ∑ q : Fin r, ∑ i : Fin m, ∑ j : Fin m,
            term g k i j p q :=
            Finset.sum_comm
        _ = ∑ p : Fin r, ∑ g ∈ G₁, ∑ q : Fin r, ∑ k ∈ G₁, ∑ i : Fin m, ∑ j : Fin m,
            term g k i j p q :=
            Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun g _ => Finset.sum_comm
        _ = ∑ p : Fin r, ∑ q : Fin r, ∑ g ∈ G₁, ∑ k ∈ G₁, ∑ i : Fin m, ∑ j : Fin m,
            term g k i j p q :=
            Finset.sum_congr rfl fun p _ => Finset.sum_comm
    have hstepC :
        (∑ p : Fin r, ∑ q : Fin r, ∑ g ∈ G₁, ∑ k ∈ G₁, ∑ i : Fin m, ∑ j : Fin m,
          term g k i j p q) =
        ∑ p : Fin r, ∑ q : Fin r, ∑ i : Fin m, ∑ g ∈ G₁, ∑ j : Fin m, ∑ k ∈ G₁,
          term g k i j p q := by
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      calc ∑ g ∈ G₁, ∑ k ∈ G₁, ∑ i : Fin m, ∑ j : Fin m, term g k i j p q
        = ∑ g ∈ G₁, ∑ i : Fin m, ∑ k ∈ G₁, ∑ j : Fin m, term g k i j p q :=
            Finset.sum_congr rfl fun g _ => Finset.sum_comm
        _ = ∑ i : Fin m, ∑ g ∈ G₁, ∑ k ∈ G₁, ∑ j : Fin m, term g k i j p q :=
            Finset.sum_comm
        _ = ∑ i : Fin m, ∑ g ∈ G₁, ∑ j : Fin m, ∑ k ∈ G₁, term g k i j p q :=
            Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun g _ => Finset.sum_comm
    calc
      ∑ g ∈ G₁, ∑ k ∈ G₁, ∑ i : Fin m, ∑ j : Fin m, ∑ p : Fin r, ∑ q : Fin r, term g k i j p q
        = ∑ p : Fin r, ∑ q : Fin r, ∑ i : Fin m, ∑ g ∈ G₁, ∑ j : Fin m, ∑ k ∈ G₁,
            term g k i j p q := hstepA.trans (hstepB.trans hstepC)
      _ = ∑ p : Fin r, ∑ q : Fin r,
            (∑ i : Fin m, ∑ g ∈ G₁, star (ζ i p g) * ζ i q (h⁻¹ * g)) *
              star (∑ j : Fin m, ∑ k ∈ G₁, star (ζ j p k) * ζ j q (h⁻¹ * k)) := by
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
          simp_rw [star_sum, Finset.sum_mul, Finset.mul_sum]
          rfl
      _ = ∑ p : Fin r, ∑ q : Fin r, ((‖M h p q‖ ^ 2 : ℝ) : ℂ) := by
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
          rw [← hM_eq_G₁ h p q, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hS_norm_sq :
      ∑ g ∈ G₁, ∑ k ∈ G₁, ∑ i : Fin m, ∑ j : Fin m, ‖S g k i j‖ ^ 2 =
        ∑ p : Fin r, ∑ q : Fin r, ‖M 1 p q‖ ^ 2 := by
    have h1 := congrArg Complex.re (hS_inner 1 (Finset.mem_insert_self _ _))
    simp only [inv_one, one_mul, Complex.re_sum, Complex.ofReal_re] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun k _ =>
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hS_shift_norm : ∀ h ∈ F₁, ∀ g : H,
      ∑ k ∈ G₁, ∑ i : Fin m, ∑ j : Fin m, ‖S (h⁻¹ * g) (h⁻¹ * k) i j‖ ^ 2 =
        ∑ k ∈ G₁, ∑ i : Fin m, ∑ j : Fin m, ‖S (h⁻¹ * g) k i j‖ ^ 2 := by
    intro h hh g
    have hsub1 : ∀ k ∈ G₀, h * k ∈ G₁ := fun k hk =>
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨h, hh, Finset.mem_image_of_mem _ hk⟩)
    have hL : ∑ k ∈ G₁, ∑ i : Fin m, ∑ j : Fin m, ‖S (h⁻¹ * g) (h⁻¹ * k) i j‖ ^ 2 =
        ∑ k ∈ G₀, ∑ i : Fin m, ∑ j : Fin m, ‖S (h⁻¹ * g) k i j‖ ^ 2 := by
      have h1 := Finset.sum_subset (s₁ := G₀.image (fun k => h * k)) (s₂ := G₁)
        (fun x hx => by rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩; exact hsub1 k hk)
        (f := fun k => ∑ i : Fin m, ∑ j : Fin m, ‖S (h⁻¹ * g) (h⁻¹ * k) i j‖ ^ 2)
        (fun k _ hk => Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
          have hk0 : h⁻¹ * k ∉ G₀ := fun hmem =>
            hk (Finset.mem_image.mpr ⟨h⁻¹ * k, hmem, mul_inv_cancel_left h k⟩)
          simp [hS_zero_right (h⁻¹ * g) (h⁻¹ * k) i j hk0])
      rw [← h1, Finset.sum_image (fun a _ b _ hab => mul_left_cancel hab)]
      simp only [inv_mul_cancel_left]
    have hR : ∑ k ∈ G₁, ∑ i : Fin m, ∑ j : Fin m, ‖S (h⁻¹ * g) k i j‖ ^ 2 =
        ∑ k ∈ G₀, ∑ i : Fin m, ∑ j : Fin m, ‖S (h⁻¹ * g) k i j‖ ^ 2 := by
      symm
      exact Finset.sum_subset (Finset.subset_union_left) fun k _ hk =>
        Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
          simp [hS_zero_right (h⁻¹ * g) k i j hk]
    exact hL.trans hR.symm
  have hS_shift_total : ∀ h ∈ F₁,
      ∑ g ∈ G₁, ∑ k ∈ G₁, ∑ i : Fin m, ∑ j : Fin m, ‖S (h⁻¹ * g) (h⁻¹ * k) i j‖ ^ 2 =
        ∑ g ∈ G₁, ∑ k ∈ G₁, ∑ i : Fin m, ∑ j : Fin m, ‖S g k i j‖ ^ 2 := by
    intro h hh
    simp_rw [hS_shift_norm h hh]
    have hsub1 : ∀ g ∈ G₀, h * g ∈ G₁ := fun g hg =>
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨h, hh, Finset.mem_image_of_mem _ hg⟩)
    have hL : ∑ g ∈ G₁, ∑ k ∈ G₁, ∑ i : Fin m, ∑ j : Fin m, ‖S (h⁻¹ * g) k i j‖ ^ 2 =
        ∑ g ∈ G₀, ∑ k ∈ G₁, ∑ i : Fin m, ∑ j : Fin m, ‖S g k i j‖ ^ 2 := by
      have h1 := Finset.sum_subset (s₁ := G₀.image (fun g => h * g)) (s₂ := G₁)
        (fun x hx => by rcases Finset.mem_image.mp hx with ⟨g, hg, rfl⟩; exact hsub1 g hg)
        (f := fun g => ∑ k ∈ G₁, ∑ i : Fin m, ∑ j : Fin m, ‖S (h⁻¹ * g) k i j‖ ^ 2)
        (fun g _ hg => Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun i _ =>
          Finset.sum_eq_zero fun j _ => by
            have hg0 : h⁻¹ * g ∉ G₀ := fun hmem =>
              hg (Finset.mem_image.mpr ⟨h⁻¹ * g, hmem, mul_inv_cancel_left h g⟩)
            simp [hS_zero_left (h⁻¹ * g) k i j hg0])
      rw [← h1, Finset.sum_image (fun a _ b _ hab => mul_left_cancel hab)]
      simp only [inv_mul_cancel_left]
    have hR : ∑ g ∈ G₁, ∑ k ∈ G₁, ∑ i : Fin m, ∑ j : Fin m, ‖S g k i j‖ ^ 2 =
        ∑ g ∈ G₀, ∑ k ∈ G₁, ∑ i : Fin m, ∑ j : Fin m, ‖S g k i j‖ ^ 2 := by
      symm
      exact Finset.sum_subset Finset.subset_union_left fun g _ hg =>
        Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun i _ =>
          Finset.sum_eq_zero fun j _ => by simp [hS_zero_left g k i j hg]
    exact hL.trans hR.symm
  let f : H → ℝ := fun g => Real.sqrt (∑ k ∈ G₁, ∑ i : Fin m, ∑ j : Fin m, ‖S g k i j‖ ^ 2)
  have hf_zero : ∀ g ∉ G₀, f g = 0 := by
    intro g hg
    dsimp [f]
    have h0 : ∑ k ∈ G₁, ∑ i : Fin m, ∑ j : Fin m, ‖S g k i j‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun i _ =>
        Finset.sum_eq_zero fun j _ => by simp [hS_zero_left g k i j hg]
    rw [h0, Real.sqrt_zero]
  let fL2 : l2 H := ⟨fun g => (f g : ℂ), by
    show Memℓp (fun g : H => (f g : ℂ)) 2
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    exact summable_of_ne_finset_zero (s := G₀) fun g hg => by simp [hf_zero g hg]⟩
  have hfL2_norm_sq : ‖fL2‖ ^ 2 = ∑ p : Fin r, ∑ q : Fin r, ‖M 1 p q‖ ^ 2 := by
    rw [lp_norm_sq_eq_tsum fL2, ← hS_norm_sq]
    rw [tsum_eq_sum (s := G₁)]
    · refine Finset.sum_congr rfl fun g _ => ?_
      change ‖(f g : ℂ)‖ ^ 2 = _
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _)
    · intro g hg
      have hg0 : g ∉ G₀ := fun hmem => hg (Finset.mem_union_left _ hmem)
      change ‖(f g : ℂ)‖ ^ 2 = 0
      simp [hf_zero g hg0]
  have hfL2_sq_ge : (r : ℝ) / 2 ≤ ‖fL2‖ ^ 2 := by
    rw [hfL2_norm_sq]
    have h1 := hM_approx 1 (Finset.mem_insert_self _ _)
    have hδ_le : δ ≤ 1 / 32 := min_le_left _ _
    have h2 := neg_le_of_abs_le h1
    nlinarith
  have hfL2_pos : 0 < ‖fL2‖ := by
    have hsq_pos : 0 < ‖fL2‖ ^ 2 := by linarith
    exact lt_of_le_of_ne (norm_nonneg fL2) fun h0 => by rw [← h0] at hsq_pos; norm_num at hsq_pos
  let α : ℂ := ((‖fL2‖⁻¹ : ℝ) : ℂ)
  let ξ : l2 H := α • fL2
  refine ⟨ξ, ?_, fun h hhF => ?_⟩
  · dsimp [ξ]
    rw [norm_smul]
    dsimp [α]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hfL2_pos),
      inv_mul_cancel₀ (ne_of_gt hfL2_pos)]
  · have hhF₁ : h ∈ F₁ := Finset.mem_insert_of_mem hhF
    have hdiff_sq : ‖leftReg h fL2 - fL2‖ ^ 2 ≤
        2 * (∑ p : Fin r, ∑ q : Fin r, ‖M 1 p q‖ ^ 2 -
          ∑ p : Fin r, ∑ q : Fin r, ‖M h p q‖ ^ 2) := by
      rw [lp_norm_sq_eq_tsum (leftReg h fL2 - fL2)]
      rw [tsum_eq_sum (s := G₁)]
      · have hpoint : ∀ g ∈ G₁,
            ‖(leftReg h fL2 - fL2) g‖ ^ 2 ≤
              ∑ k ∈ G₁, ∑ i : Fin m, ∑ j : Fin m,
                ‖S (h⁻¹ * g) (h⁻¹ * k) i j - S g k i j‖ ^ 2 := by
          intro g _
          change ‖(f (h⁻¹ * g) : ℂ) - (f g : ℂ)‖ ^ 2 ≤ _
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
          dsimp [f]
          rw [← hS_shift_norm h hhF₁ g]
          let s : Finset (H × Fin m × Fin m) := G₁ ×ˢ (Finset.univ ×ˢ Finset.univ)
          have h1 := sqrt_sub_sqrt_sq_le_sum_sq s
            (fun t => S (h⁻¹ * g) (h⁻¹ * t.1) t.2.1 t.2.2)
            (fun t => S g t.1 t.2.1 t.2.2)
          simpa [s, Finset.sum_product, Fintype.sum_prod_type] using h1
        have hsum_le := Finset.sum_le_sum hpoint
        have hexp :
            ∑ g ∈ G₁, ∑ k ∈ G₁, ∑ i : Fin m, ∑ j : Fin m,
              ‖S (h⁻¹ * g) (h⁻¹ * k) i j - S g k i j‖ ^ 2 =
            2 * (∑ p : Fin r, ∑ q : Fin r, ‖M 1 p q‖ ^ 2 -
              ∑ p : Fin r, ∑ q : Fin r, ‖M h p q‖ ^ 2) := by
          have hterm : ∀ g k i j,
              ‖S (h⁻¹ * g) (h⁻¹ * k) i j - S g k i j‖ ^ 2 =
              ‖S (h⁻¹ * g) (h⁻¹ * k) i j‖ ^ 2 + ‖S g k i j‖ ^ 2 -
                2 * (star (S g k i j) * S (h⁻¹ * g) (h⁻¹ * k) i j).re := by
            intro g k i j
            rw [norm_sub_sq (𝕜 := ℂ)]
            have hcomm : (inner ℂ (S (h⁻¹ * g) (h⁻¹ * k) i j) (S g k i j)).re =
                (star (S g k i j) * S (h⁻¹ * g) (h⁻¹ * k) i j).re := by
              rw [← inner_conj_symm, Complex.conj_re, RCLike.inner_apply, mul_comm,
                starRingEnd_apply]
            simp only [RCLike.re_to_complex, hcomm]
            ring
          simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
          rw [hS_shift_total h hhF₁, hS_norm_sq]
          have hre := congrArg Complex.re (hS_inner h hhF₁)
          simp only [Complex.re_sum, Complex.ofReal_re] at hre
          rw [hre]
          ring
        linarith
      · intro g hg
        change ‖(f (h⁻¹ * g) : ℂ) - (f g : ℂ)‖ ^ 2 = 0
        have hg0 : g ∉ G₀ := fun hmem => hg (Finset.mem_union_left _ hmem)
        have hhg0 : h⁻¹ * g ∉ G₀ := fun hmem =>
          hg (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨h, hhF₁,
            Finset.mem_image.mpr ⟨h⁻¹ * g, hmem, mul_inv_cancel_left h g⟩⟩))
        simp [hf_zero g hg0, hf_zero (h⁻¹ * g) hhg0]
    have hM_diff :
        ∑ p : Fin r, ∑ q : Fin r, ‖M 1 p q‖ ^ 2 - ∑ p : Fin r, ∑ q : Fin r, ‖M h p q‖ ^ 2 ≤
          4 * δ * (r : ℝ) := by
      have h1 := le_of_abs_le (hM_approx 1 (Finset.mem_insert_self _ _))
      have h2 := neg_le_of_abs_le (hM_approx h hhF₁)
      linarith
    have hξ_sub : ‖leftReg h ξ - ξ‖ ^ 2 = (‖fL2‖ ^ 2)⁻¹ * ‖leftReg h fL2 - fL2‖ ^ 2 := by
      have h1 : leftReg h ξ - ξ = α • (leftReg h fL2 - fL2) := by
        dsimp [ξ]; rw [map_smul, smul_sub]
      rw [h1, norm_smul]
      dsimp [α]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hfL2_pos), mul_pow, inv_pow]
    have hlt_sq : ‖leftReg h ξ - ξ‖ ^ 2 < ε ^ 2 := by
      rw [hξ_sub]
      have h1 : ‖leftReg h fL2 - fL2‖ ^ 2 ≤ 8 * δ * (r : ℝ) := by linarith
      have h2 : 8 * δ * (r : ℝ) ≤ 16 * δ * ‖fL2‖ ^ 2 := by nlinarith
      have h3 : (‖fL2‖ ^ 2)⁻¹ * ‖leftReg h fL2 - fL2‖ ^ 2 ≤ 16 * δ := by
        have hsq_pos : 0 < ‖fL2‖ ^ 2 := sq_pos_of_pos hfL2_pos
        calc (‖fL2‖ ^ 2)⁻¹ * ‖leftReg h fL2 - fL2‖ ^ 2
          ≤ (‖fL2‖ ^ 2)⁻¹ * (16 * δ * ‖fL2‖ ^ 2) :=
              mul_le_mul_of_nonneg_left (le_trans h1 h2) (inv_nonneg.mpr (le_of_lt hsq_pos))
          _ = 16 * δ := by field_simp [ne_of_gt hsq_pos]
      have hδ_le : δ ≤ ε ^ 2 / 32 := min_le_right _ _
      nlinarith
    nlinarith [norm_nonneg (leftReg h ξ - ξ)]

theorem main_disproof :
    ¬ ∃ (H : Type) (_ : Group H),
        IsQuasidiagonal (ReducedGroupoidCStar H) ∧ ¬ IsAmenable H := by
  rintro ⟨H, _, hqd, hnon⟩
  have hqd_grp : IsQuasidiagonal (ReducedGroupCStar H) :=
    isQuasidiagonal_reducedGroupCStar hnon hqd
  have hP2 : HasReiterP2 H := hasReiterP2_of_isQuasidiagonal hqd_grp
  exact hnon (isAmenable_of_hasReiterP2 hP2)

end OMA.Mo398376

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_398376.main) :=
  OMA.Mo398376.main_disproof
