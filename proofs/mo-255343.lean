import OMAStatements.S_mo_255343

open scoped ComplexConjugate ENNReal NNReal
open InnerProductSpace Filter Topology

namespace OMA.S_mo_255343_Proof

private noncomputable abbrev H := lp (fun _ : ℕ => ℂ) 2
private noncomputable abbrev HZ := lp (fun _ : ℤ => ℂ) 2

private noncomputable def eN (n : ℕ) : H := lp.single 2 n (1 : ℂ)
private noncomputable def eZ (k : ℤ) : HZ := lp.single 2 k (1 : ℂ)

private lemma eN_apply (n m : ℕ) : eN n m = if m = n then 1 else 0 := by
  simp [eN, lp.single_apply, Pi.single_apply]

private lemma eZ_apply (k m : ℤ) : eZ k m = if m = k then 1 else 0 := by
  simp [eZ, lp.single_apply, Pi.single_apply]

private lemma lp_finset_sum_apply {α : Type*} (s : Finset α) (f : α → H) (m : ℕ) :
    (∑ a ∈ s, f a) m = ∑ a ∈ s, f a m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, lp.coeFn_add, Pi.add_apply, ih]

private lemma tsum_sum_eq_add_ennreal {α β : Type*} (f : α ⊕ β → ℝ≥0∞) :
    (∑' x : α ⊕ β, f x) = (∑' a : α, f (Sum.inl a)) + (∑' b : β, f (Sum.inr b)) := by
  classical
  refine le_antisymm ?_ ?_
  · rw [ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun s => ?_
    let s1 : Finset α := s.preimage Sum.inl (fun _ _ _ _ h => Sum.inl.inj h)
    let s2 : Finset β := s.preimage Sum.inr (fun _ _ _ _ h => Sum.inr.inj h)
    have hsub : s ⊆ s1.image Sum.inl ∪ s2.image Sum.inr := by
      intro x hx
      cases x with
      | inl a => exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a, Finset.mem_preimage.mpr hx, rfl⟩)
      | inr b => exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b, Finset.mem_preimage.mpr hx, rfl⟩)
    calc ∑ x ∈ s, f x
        ≤ ∑ x ∈ s1.image Sum.inl ∪ s2.image Sum.inr, f x := Finset.sum_le_sum_of_subset hsub
      _ = (∑ x ∈ s1.image Sum.inl, f x) + (∑ x ∈ s2.image Sum.inr, f x) := by
          refine Finset.sum_union (Finset.disjoint_left.mpr ?_)
          intro x hx1 hx2
          rcases Finset.mem_image.mp hx1 with ⟨a, _, rfl⟩
          rcases Finset.mem_image.mp hx2 with ⟨b, _, h⟩
          exact Sum.inr_ne_inl h
      _ = (∑ a ∈ s1, f (Sum.inl a)) + (∑ b ∈ s2, f (Sum.inr b)) := by
          rw [Finset.sum_image (fun _ _ _ _ h => Sum.inl.inj h),
            Finset.sum_image (fun _ _ _ _ h => Sum.inr.inj h)]
      _ ≤ (∑' a : α, f (Sum.inl a)) + (∑' b : β, f (Sum.inr b)) :=
          add_le_add (ENNReal.sum_le_tsum s1) (ENNReal.sum_le_tsum s2)
  · rw [ENNReal.tsum_eq_iSup_sum, ENNReal.tsum_eq_iSup_sum, ENNReal.iSup_add]
    refine iSup_le fun s1 => ?_
    rw [ENNReal.add_iSup]
    refine iSup_le fun s2 => ?_
    calc (∑ a ∈ s1, f (Sum.inl a)) + (∑ b ∈ s2, f (Sum.inr b))
        = (∑ x ∈ s1.image Sum.inl, f x) + (∑ x ∈ s2.image Sum.inr, f x) := by
          rw [Finset.sum_image (fun _ _ _ _ h => Sum.inl.inj h),
            Finset.sum_image (fun _ _ _ _ h => Sum.inr.inj h)]
      _ = ∑ x ∈ s1.image Sum.inl ∪ s2.image Sum.inr, f x := by
          refine (Finset.sum_union (Finset.disjoint_left.mpr ?_)).symm
          intro x hx1 hx2
          rcases Finset.mem_image.mp hx1 with ⟨a, _, rfl⟩
          rcases Finset.mem_image.mp hx2 with ⟨b, _, h⟩
          exact Sum.inr_ne_inl h
      _ ≤ ∑' x : α ⊕ β, f x := ENNReal.sum_le_tsum _

private lemma tsum_int_eq_add_nat {M : Type*} [NormedAddCommGroup M] [CompleteSpace M]
    (f : ℤ → M) (hf : Summable f) :
    (∑' z : ℤ, f z) = (∑' n : ℕ, f (n : ℤ)) + (∑' k : ℕ, f (Int.negSucc k)) := by
  let s : Set ℤ := Set.range (Nat.cast : ℕ → ℤ)
  have hsplit := hf.tsum_subtype_add_tsum_subtype_compl s
  rw [← hsplit]
  congr 1
  · let e1 : ℕ ≃ s := Equiv.ofInjective (Nat.cast : ℕ → ℤ) Nat.cast_injective
    exact (Equiv.tsum_eq e1 (fun x : s => f x)).symm
  · let e2 : ℕ ≃ (sᶜ : Set ℤ) :=
      { toFun := fun k => ⟨Int.negSucc k, by rintro ⟨n, hn⟩; omega⟩
        invFun := fun x => match hx : x.1 with
          | Int.negSucc k => k
          | Int.ofNat n => absurd ⟨n, hx.symm⟩ x.2
        left_inv := fun _ => rfl
        right_inv := fun ⟨x, hx⟩ => by
          cases x with
          | ofNat n => exact absurd ⟨n, rfl⟩ hx
          | negSucc k => rfl }
    exact (Equiv.tsum_eq e2 (fun x : (sᶜ : Set ℤ) => f x)).symm

private lemma summable_of_tsum_ofReal_ne_top {ι : Type*} (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i)
    (hne : (∑' i, ENNReal.ofReal (f i)) ≠ ⊤) : Summable f := by
  refine summable_of_sum_le (c := (∑' i, ENNReal.ofReal (f i)).toReal) hf (fun s => ?_)
  have h1 : ENNReal.ofReal (∑ i ∈ s, f i) ≤ ∑' i, ENNReal.ofReal (f i) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => hf i)]
    exact ENNReal.sum_le_tsum s
  exact (ENNReal.ofReal_le_iff_le_toReal hne).mp h1

private lemma inner_eN_left (n : ℕ) (x : H) : ⟪eN n, x⟫_ℂ = x n := by
  rw [lp.inner_eq_tsum, tsum_eq_single n]
  · simp [eN_apply]
  · intro m hm; simp [eN_apply, hm]

private lemma inner_eZ_left (k : ℤ) (x : HZ) : ⟪eZ k, x⟫_ℂ = x k := by
  rw [lp.inner_eq_tsum, tsum_eq_single k]
  · simp [eZ_apply]
  · intro m hm; simp [eZ_apply, hm]

private lemma inner_eZ_right (k : ℤ) (x : HZ) : ⟪x, eZ k⟫_ℂ = conj (x k) := by
  rw [← inner_conj_symm, inner_eZ_left]

private lemma norm_sq_eq_tsum_H (x : H) : ‖x‖ ^ 2 = ∑' n : ℕ, ‖x n‖ ^ 2 := by
  have h : ⟪x, x⟫_ℂ = ∑' n : ℕ, ⟪x n, x n⟫_ℂ := lp.inner_eq_tsum x x
  have hre : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (E := H)]
    change (((‖x‖ : ℝ) : ℂ) ^ 2).re = ‖x‖ ^ 2
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  rw [← hre, h]
  have hsum : Summable (fun n : ℕ => ⟪x n, x n⟫_ℂ) := by
    have := (lp.memℓp x).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    refine Summable.of_norm ?_
    simpa [RCLike.inner_apply, norm_mul, sq] using this
  rw [Complex.re_tsum hsum]
  congr 1; ext n
  rw [RCLike.inner_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [Complex.ofReal_re]

private lemma norm_sq_eq_tsum_HZ (x : HZ) : ‖x‖ ^ 2 = ∑' k : ℤ, ‖x k‖ ^ 2 := by
  have h : ⟪x, x⟫_ℂ = ∑' k : ℤ, ⟪x k, x k⟫_ℂ := lp.inner_eq_tsum x x
  have hre : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (E := HZ)]
    change (((‖x‖ : ℝ) : ℂ) ^ 2).re = ‖x‖ ^ 2
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  rw [← hre, h]
  have hsum : Summable (fun k : ℤ => ⟪x k, x k⟫_ℂ) := by
    have := (lp.memℓp x).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    refine Summable.of_norm ?_
    simpa [RCLike.inner_apply, norm_mul, sq] using this
  rw [Complex.re_tsum hsum]
  congr 1; ext k
  rw [RCLike.inner_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [Complex.ofReal_re]

private lemma summable_norm_sq_of_weighted {a : ℤ → ℂ}
    (h1 : Summable (fun n : ℤ => |(n : ℝ)| * ‖a n‖ ^ 2)) :
    Summable (fun n : ℤ => ‖a n‖ ^ 2) := by
  have hbound : Summable (fun n : ℤ => |(n : ℝ)| * ‖a n‖ ^ 2 + (if n = 0 then ‖a 0‖ ^ 2 else 0)) :=
    h1.add (summable_of_ne_finset_zero (s := {0}) (fun n hn => by simp [Finset.mem_singleton.not.mp hn]))
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_) hbound
  by_cases hn : n = 0
  · subst hn; simp
  · have hge : (1 : ℝ) ≤ |(n : ℝ)| := by
      have : (1 : ℤ) ≤ |n| := Int.one_le_abs hn
      exact_mod_cast this
    rw [if_neg hn, add_zero]
    nlinarith [sq_nonneg ‖a n‖]

private lemma memℓp_shift {a : ℤ → ℂ} (h2 : Summable (fun n : ℤ => ‖a n‖ ^ 2)) (k : ℤ) :
    Memℓp (fun m : ℤ => a (m - k)) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  have heq : (fun m : ℤ => ‖a (m - k)‖ ^ ((2 : ℝ≥0∞).toReal)) =
      (fun m : ℤ => ‖a (m - k)‖ ^ 2) := by ext m; norm_num
  rw [heq]
  exact h2.comp_injective (fun _ _ h => by omega)

private lemma memℓp_conj_shift {a : ℤ → ℂ} (h2 : Summable (fun n : ℤ => ‖a n‖ ^ 2)) (m : ℤ) :
    Memℓp (fun k : ℤ => conj (a (m - k))) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  have heq : (fun k : ℤ => ‖conj (a (m - k))‖ ^ ((2 : ℝ≥0∞).toReal)) =
      (fun k : ℤ => ‖a (m - k)‖ ^ 2) := by ext k; simp
  rw [heq]
  exact h2.comp_injective (fun _ _ h => by omega)

private noncomputable def uVec {a : ℤ → ℂ} (h2 : Summable (fun n : ℤ => ‖a n‖ ^ 2)) (k : ℤ) : HZ :=
  ⟨fun m => a (m - k), memℓp_shift h2 k⟩

private noncomputable def vVec {a : ℤ → ℂ} (h2 : Summable (fun n : ℤ => ‖a n‖ ^ 2)) (m : ℤ) : HZ :=
  ⟨fun k => conj (a (m - k)), memℓp_conj_shift h2 m⟩

private lemma orthonormal_uVec {a : ℤ → ℂ}
    (h2 : Summable (fun n : ℤ => ‖a n‖ ^ 2))
    (horth : ∀ k : ℤ, ∑' n : ℤ, a n * starRingEnd ℂ (a (n + k)) = if k = 0 then 1 else 0) :
    Orthonormal ℂ (uVec h2) := by
  rw [orthonormal_iff_ite]
  intro j k
  rw [lp.inner_eq_tsum]
  have hsub : (∑' m : ℤ, ⟪(uVec h2 j) m, (uVec h2 k) m⟫_ℂ) =
      ∑' r : ℤ, a r * starRingEnd ℂ (a (r + (k - j))) := by
    let e : ℤ ≃ ℤ := Equiv.addRight k
    rw [← Equiv.tsum_eq e]
    congr 1; ext r
    rw [RCLike.inner_apply]
    change a (r + k - k) * starRingEnd ℂ (a (r + k - j)) = a r * starRingEnd ℂ (a (r + (k - j)))
    have h1 : r + k - k = r := by ring
    have h2' : r + k - j = r + (k - j) := by ring
    rw [h1, h2']
  rw [hsub, horth (k - j)]
  by_cases hjk : j = k
  · subst hjk; simp
  · have hne : k - j ≠ 0 := sub_ne_zero.mpr (Ne.symm hjk)
    simp [hjk, hne]

private lemma orthonormal_vVec {a : ℤ → ℂ}
    (h2 : Summable (fun n : ℤ => ‖a n‖ ^ 2))
    (horth : ∀ k : ℤ, ∑' n : ℤ, a n * starRingEnd ℂ (a (n + k)) = if k = 0 then 1 else 0) :
    Orthonormal ℂ (vVec h2) := by
  rw [orthonormal_iff_ite]
  intro m n
  rw [lp.inner_eq_tsum]
  have hsub : (∑' k : ℤ, ⟪(vVec h2 m) k, (vVec h2 n) k⟫_ℂ) =
      ∑' r : ℤ, a r * starRingEnd ℂ (a (r + (n - m))) := by
    let e : ℤ ≃ ℤ := (Equiv.neg ℤ).trans (Equiv.addLeft m)
    rw [← Equiv.tsum_eq e]
    congr 1; ext r
    rw [RCLike.inner_apply]
    change conj (a (n - (m + -r))) * starRingEnd ℂ (conj (a (m - (m + -r)))) =
      a r * starRingEnd ℂ (a (r + (n - m)))
    simp only [starRingEnd_self_apply]
    have h1 : m - (m + -r) = r := by ring
    have h2' : n - (m + -r) = r + (n - m) := by ring
    rw [h1, h2', mul_comm]
  rw [hsub, horth (n - m)]
  by_cases hmn : m = n
  · subst hmn; simp
  · have hne : n - m ≠ 0 := sub_ne_zero.mpr (Ne.symm hmn)
    simp [hmn, hne]

private noncomputable def spanLine (v : HZ) (hv : ‖v‖ = 1) : ℂ →ₗᵢ[ℂ] HZ where
  toFun c := c • v
  map_add' _ _ := add_smul _ _ _
  map_smul' _ _ := mul_smul _ _ _
  norm_map' c := by change ‖c • v‖ = ‖c‖; rw [norm_smul, hv, mul_one]

private lemma orthogonalFamily_of_orthonormal {ι : Type*} (w : ι → HZ) (hw : Orthonormal ℂ w) :
    OrthogonalFamily ℂ (fun _ : ι => ℂ) (fun i => spanLine (w i) (hw.1 i)) := by
  intro i j hij x y
  change ⟪x • w i, y • w j⟫_ℂ = 0
  rw [inner_smul_left, inner_smul_right, hw.2 hij, mul_zero, mul_zero]

private noncomputable def isometryOfOrthonormal {ι : Type*} (w : ι → HZ) (hw : Orthonormal ℂ w) :
    lp (fun _ : ι => ℂ) 2 →ₗᵢ[ℂ] HZ :=
  (orthogonalFamily_of_orthonormal w hw).linearIsometry

private lemma isometryOfOrthonormal_single {ι : Type*} [DecidableEq ι] (w : ι → HZ)
    (hw : Orthonormal ℂ w) (i : ι) :
    isometryOfOrthonormal w hw (lp.single 2 i (1 : ℂ)) = w i := by
  unfold isometryOfOrthonormal
  rw [OrthogonalFamily.linearIsometry_apply_single]
  change (1 : ℂ) • w i = w i
  rw [one_smul]

private lemma dense_span_eZ : Dense (Submodule.span ℂ (Set.range eZ) : Set HZ) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff, eq_bot_iff]
  intro z hz
  ext m
  have hzm := (Submodule.mem_orthogonal _ _).mp hz (eZ m) (Submodule.subset_span ⟨m, rfl⟩)
  rw [inner_eZ_left] at hzm
  exact hzm

private lemma dense_span_eN : Dense (Submodule.span ℂ (Set.range eN) : Set H) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff, eq_bot_iff]
  intro z hz
  ext m
  have hzm := (Submodule.mem_orthogonal _ _).mp hz (eN m) (Submodule.subset_span ⟨m, rfl⟩)
  rw [inner_eN_left] at hzm
  exact hzm

private lemma inner_isometry_adjoint {a : ℤ → ℂ}
    (h2 : Summable (fun n : ℤ => ‖a n‖ ^ 2))
    (horth : ∀ k : ℤ, ∑' n : ℤ, a n * starRingEnd ℂ (a (n + k)) = if k = 0 then 1 else 0)
    (x y : HZ) :
    ⟪isometryOfOrthonormal (uVec h2) (orthonormal_uVec h2 horth) x, y⟫_ℂ =
      ⟪x, isometryOfOrthonormal (vVec h2) (orthonormal_vVec h2 horth) y⟫_ℂ := by
  let U := isometryOfOrthonormal (uVec h2) (orthonormal_uVec h2 horth)
  let V := isometryOfOrthonormal (vVec h2) (orthonormal_vVec h2 horth)
  have hbasis : ∀ k m : ℤ, ⟪U (eZ k), eZ m⟫_ℂ = ⟪eZ k, V (eZ m)⟫_ℂ := by
    intro k m
    change ⟪isometryOfOrthonormal (uVec h2) _ (lp.single 2 k 1), eZ m⟫_ℂ =
      ⟪eZ k, isometryOfOrthonormal (vVec h2) _ (lp.single 2 m 1)⟫_ℂ
    rw [isometryOfOrthonormal_single, isometryOfOrthonormal_single, inner_eZ_right, inner_eZ_left]
    rfl
  have h1 : ∀ (k : ℤ) (y : HZ), ⟪U (eZ k), y⟫_ℂ = ⟪eZ k, V y⟫_ℂ := by
    intro k y
    let f1 : HZ →L[ℂ] ℂ := innerSL ℂ (U (eZ k))
    let f2 : HZ →L[ℂ] ℂ := (innerSL ℂ (eZ k)).comp V.toContinuousLinearMap
    have heq : (f1 : HZ → ℂ) = f2 :=
      Continuous.ext_on dense_span_eZ f1.continuous f2.continuous (fun w hw => by
        refine Submodule.span_induction (p := fun w _ => f1 w = f2 w) ?_ ?_ ?_ ?_ hw
        · rintro _ ⟨m, rfl⟩; exact hbasis k m
        · simp
        · intro u v _ _ hu hv; simp [hu, hv]
        · intro c u _ hu; simp [hu])
    exact congr_fun heq y
  let g1 : HZ →L[ℂ] ℂ := (innerSL ℂ y).comp U.toContinuousLinearMap
  let g2 : HZ →L[ℂ] ℂ := innerSL ℂ (V y)
  have heq : (g1 : HZ → ℂ) = g2 :=
    Continuous.ext_on dense_span_eZ g1.continuous g2.continuous (fun w hw => by
      refine Submodule.span_induction (p := fun w _ => g1 w = g2 w) ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨k, rfl⟩
        change ⟪y, U (eZ k)⟫_ℂ = ⟪V y, eZ k⟫_ℂ
        rw [← inner_conj_symm, h1 k y, inner_conj_symm]
      · simp
      · intro u v _ _ hu hv; simp [hu, hv]
      · intro c u _ hu; simp [hu])
  have hxy := congr_fun heq x
  change ⟪y, U x⟫_ℂ = ⟪V y, x⟫_ℂ at hxy
  rw [← inner_conj_symm, hxy, inner_conj_symm]

private lemma orthonormal_eZ_nat : Orthonormal ℂ (fun n : ℕ => eZ (n : ℤ)) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [inner_eZ_left, eZ_apply]
  by_cases h : i = j
  · subst h; simp
  · simp [h]

private noncomputable def embNat : H →ₗᵢ[ℂ] HZ :=
  isometryOfOrthonormal (fun n : ℕ => eZ (n : ℤ)) orthonormal_eZ_nat

private lemma embNat_single (n : ℕ) : embNat (eN n) = eZ (n : ℤ) :=
  isometryOfOrthonormal_single (fun n : ℕ => eZ (n : ℤ)) orthonormal_eZ_nat n

private lemma embNat_apply_ofNat (x : H) (n : ℕ) : embNat x (n : ℤ) = x n := by
  rw [← inner_eZ_left]
  let f1 : H →L[ℂ] ℂ := (innerSL ℂ (eZ (n : ℤ))).comp embNat.toContinuousLinearMap
  let f2 : H →L[ℂ] ℂ := innerSL ℂ (eN n)
  have heq : (f1 : H → ℂ) = f2 :=
    Continuous.ext_on dense_span_eN f1.continuous f2.continuous (fun w hw => by
      refine Submodule.span_induction (p := fun w _ => f1 w = f2 w) ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨m, rfl⟩
        change ⟪eZ (n : ℤ), embNat (eN m)⟫_ℂ = ⟪eN n, eN m⟫_ℂ
        rw [embNat_single, inner_eZ_left, inner_eN_left, eZ_apply, eN_apply]
        by_cases h : m = n <;> simp [h]
      · simp
      · intro u v _ _ hu hv; simp [hu, hv]
      · intro c u _ hu; simp [hu])
  have := congr_fun heq x
  simpa [f1, f2, inner_eN_left] using this

private lemma embNat_apply_negSucc (x : H) (k : ℕ) : embNat x (Int.negSucc k) = 0 := by
  rw [← inner_eZ_left]
  let f1 : H →L[ℂ] ℂ := (innerSL ℂ (eZ (Int.negSucc k))).comp embNat.toContinuousLinearMap
  have heq : (f1 : H → ℂ) = (0 : H →L[ℂ] ℂ) :=
    Continuous.ext_on dense_span_eN f1.continuous continuous_const (fun w hw => by
      refine Submodule.span_induction (p := fun w _ => f1 w = 0) ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨m, rfl⟩
        change ⟪eZ (Int.negSucc k), embNat (eN m)⟫_ℂ = 0
        rw [embNat_single, inner_eZ_left, eZ_apply, if_neg (by omega)]
      · simp
      · intro u v _ _ hu hv; simp [hu, hv]
      · intro c u _ hu; simp [hu])
  exact congr_fun heq x

private lemma tsum_comp_le_tsum_nonneg {α β : Type*} {f : β → ℝ} (hf : Summable f)
    (hf_nonneg : ∀ b, 0 ≤ f b) {g : α → β} (hg : Function.Injective g) :
    (∑' a, f (g a)) ≤ ∑' b, f b := by
  have hcomp : Summable (fun a => f (g a)) := hf.comp_injective hg
  have h1 : ENNReal.ofReal (∑' a, f (g a)) ≤ ENNReal.ofReal (∑' b, f b) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun a => hf_nonneg (g a)) hcomp,
      ENNReal.ofReal_tsum_of_nonneg hf_nonneg hf]
    exact ENNReal.tsum_comp_le_tsum_of_injective hg (fun b => ENNReal.ofReal (f b))
  exact (ENNReal.ofReal_le_ofReal_iff (tsum_nonneg hf_nonneg)).mp h1

private noncomputable def projPosFun (y : HZ) : H :=
  ⟨fun n : ℕ => y (n : ℤ), by
    change Memℓp (fun n : ℕ => y (n : ℤ)) 2
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    have h := (lp.memℓp y).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    exact h.comp_injective (fun _ _ h => by omega)⟩

private noncomputable def projNegFun (y : HZ) : H :=
  ⟨fun k : ℕ => y (Int.negSucc k), by
    change Memℓp (fun k : ℕ => y (Int.negSucc k)) 2
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    have h := (lp.memℓp y).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    exact h.comp_injective (fun _ _ h => by omega)⟩

private noncomputable def projPos : HZ →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := projPosFun
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1
    (fun y => by
      rw [one_mul]
      change ‖projPosFun y‖ ≤ ‖y‖
      have hle : ‖projPosFun y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
        rw [norm_sq_eq_tsum_H, norm_sq_eq_tsum_HZ]
        have hy : Summable (fun z : ℤ => ‖y z‖ ^ 2) := by
          simpa using (lp.memℓp y).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
        exact tsum_comp_le_tsum_nonneg hy (fun _ => sq_nonneg _) (fun _ _ h => by omega)
      nlinarith [norm_nonneg y, norm_nonneg (projPosFun y)])

private noncomputable def projNeg : HZ →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := projNegFun
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1
    (fun y => by
      rw [one_mul]
      change ‖projNegFun y‖ ≤ ‖y‖
      have hle : ‖projNegFun y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
        rw [norm_sq_eq_tsum_H, norm_sq_eq_tsum_HZ]
        have hy : Summable (fun z : ℤ => ‖y z‖ ^ 2) := by
          simpa using (lp.memℓp y).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
        exact tsum_comp_le_tsum_nonneg hy (fun _ => sq_nonneg _) (fun _ _ h => by omega)
      nlinarith [norm_nonneg y, norm_nonneg (projNegFun y)])

private lemma inner_projPos_add_projNeg (y z : HZ) :
    ⟪y, z⟫_ℂ = ⟪projPos y, projPos z⟫_ℂ + ⟪projNeg y, projNeg z⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum, lp.inner_eq_tsum]
  have hsum : Summable (fun k : ℤ => ⟪y k, z k⟫_ℂ) := by
    have hy : Summable (fun k : ℤ => ‖y k‖ ^ 2) := by
      simpa using (lp.memℓp y).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    have hz : Summable (fun k : ℤ => ‖z k‖ ^ 2) := by
      simpa using (lp.memℓp z).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    refine Summable.of_norm_bounded (hy.add hz) (fun k => ?_)
    have h1 : ‖⟪y k, z k⟫_ℂ‖ ≤ ‖y k‖ * ‖z k‖ := norm_inner_le_norm (y k) (z k)
    nlinarith [sq_nonneg (‖y k‖ - ‖z k‖)]
  exact tsum_int_eq_add_nat (fun k : ℤ => ⟪y k, z k⟫_ℂ) hsum

private lemma inner_projPos_eq_inner_embNat (y : HZ) (x : H) :
    ⟪projPos y, x⟫_ℂ = ⟪y, embNat x⟫_ℂ := by
  rw [inner_projPos_add_projNeg y (embNat x)]
  have h1 : projPos (embNat x) = x := by ext n; exact embNat_apply_ofNat x n
  have h2 : projNeg (embNat x) = 0 := by ext k; exact embNat_apply_negSucc x k
  rw [h1, h2, inner_zero_right, add_zero]

private lemma isCompactOperator_of_hilbertSchmidt (K : H →L[ℂ] H)
    (hHS : Summable (fun n : ℕ => ‖K (eN n)‖ ^ 2)) :
    IsCompactOperator K := by
  let KN : ℕ → H →L[ℂ] H := fun N =>
    ∑ n ∈ Finset.range N, (ContinuousLinearMap.toSpanSingleton ℂ (K (eN n))).comp (innerSL ℂ (eN n))
  have hKN_comp : ∀ N, IsCompactOperator (KN N) := by
    intro N
    have hterm : ∀ n, IsCompactOperator
        ((ContinuousLinearMap.toSpanSingleton ℂ (K (eN n))).comp (innerSL ℂ (eN n))) := fun n =>
      (isCompactOperator_of_locallyCompactSpace_dom (innerSL ℂ (eN n))).clm_comp
        (ContinuousLinearMap.toSpanSingleton ℂ (K (eN n)))
    induction N with
    | zero => simpa [KN] using isCompactOperator_zero
    | succ N ih =>
      have : KN (N + 1) = KN N +
          (ContinuousLinearMap.toSpanSingleton ℂ (K (eN N))).comp (innerSL ℂ (eN N)) := by
        simp [KN, Finset.sum_range_succ]
      rw [this]
      exact ih.add (hterm N)
  have hKN_tendsto : Tendsto KN atTop (𝓝 K) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have htail : Tendsto (fun N => ∑' n : ℕ, if N ≤ n then ‖K (eN n)‖ ^ 2 else 0) atTop (𝓝 0) := by
      have h1 := hHS.hasSum.tendsto_sum_nat
      have h2 : ∀ N, (∑' n : ℕ, if N ≤ n then ‖K (eN n)‖ ^ 2 else 0) =
          (∑' n : ℕ, ‖K (eN n)‖ ^ 2) - ∑ n ∈ Finset.range N, ‖K (eN n)‖ ^ 2 := by
        intro N
        have hsum_ge : Summable (fun n : ℕ => if N ≤ n then ‖K (eN n)‖ ^ 2 else 0) :=
          Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity)
            (fun n => by split_ifs <;> simp) hHS
        have hsum_lt : Summable (fun n : ℕ => if n < N then ‖K (eN n)‖ ^ 2 else 0) :=
          summable_of_ne_finset_zero (s := Finset.range N) (fun n hn => by
            rw [Finset.mem_range, not_lt] at hn; exact if_neg (not_lt.mpr hn))
        have hsplit : (∑' n : ℕ, ‖K (eN n)‖ ^ 2) =
            (∑' n : ℕ, if n < N then ‖K (eN n)‖ ^ 2 else 0) +
            (∑' n : ℕ, if N ≤ n then ‖K (eN n)‖ ^ 2 else 0) := by
          rw [← hsum_lt.tsum_add hsum_ge]
          congr 1; ext n; by_cases h : n < N
          · rw [if_pos h, if_neg (by omega), add_zero]
          · rw [if_neg h, if_pos (by omega), zero_add]
        have hfin : (∑' n : ℕ, if n < N then ‖K (eN n)‖ ^ 2 else 0) =
            ∑ n ∈ Finset.range N, ‖K (eN n)‖ ^ 2 := by
          rw [tsum_eq_sum (s := Finset.range N)]
          · refine Finset.sum_congr rfl fun n hn => by rw [if_pos (Finset.mem_range.mp hn)]
          · intro n hn; rw [Finset.mem_range] at hn; exact if_neg hn
        linarith
      simp_rw [h2]
      have hsub := tendsto_const_nhds (x := ∑' n : ℕ, ‖K (eN n)‖ ^ 2) |>.sub h1
      simpa using hsub
    rw [Metric.tendsto_atTop] at htail
    obtain ⟨N₀, hN₀⟩ := htail ((ε / 2) ^ 2) (by positivity)
    refine ⟨N₀, fun N hN => ?_⟩
    rw [dist_eq_norm]
    have htail_lt : (∑' n : ℕ, if N ≤ n then ‖K (eN n)‖ ^ 2 else 0) < (ε / 2) ^ 2 := by
      have h := hN₀ N hN
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun n => by split_ifs <;> positivity)] at h
      exact h
    have hnorm_le : ‖KN N - K‖ ≤ Real.sqrt (∑' n : ℕ, if N ≤ n then ‖K (eN n)‖ ^ 2 else 0) := by
      refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) (fun x => ?_)
      have hx_tendsto : Tendsto (fun M => ∑ n ∈ Finset.range M, (x n) • eN n) atTop (𝓝 x) := by
        rw [Metric.tendsto_atTop]
        intro δ hδ
        have hx2 : Summable (fun n : ℕ => ‖x n‖ ^ 2) := by
          simpa using (lp.memℓp x).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
        have hlim := hx2.hasSum.tendsto_sum_nat
        rw [Metric.tendsto_atTop] at hlim
        obtain ⟨M₀, hM₀⟩ := hlim (δ ^ 2) (by positivity)
        refine ⟨M₀, fun M hM => ?_⟩
        rw [dist_eq_norm]
        have hsq : ‖(∑ n ∈ Finset.range M, (x n) • eN n) - x‖ ^ 2 =
            (∑' n : ℕ, ‖x n‖ ^ 2) - ∑ n ∈ Finset.range M, ‖x n‖ ^ 2 := by
          rw [norm_sq_eq_tsum_H]
          have hcoord : ∀ m : ℕ, ((∑ n ∈ Finset.range M, (x n) • eN n) - x) m =
              if m < M then 0 else -x m := by
            intro m
            rw [lp.coeFn_sub, Pi.sub_apply, lp_finset_sum_apply]
            have hterm : ∀ n, ((x n) • eN n) m = if m = n then x n else 0 := fun n => by
              rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, eN_apply]
              split_ifs <;> simp
            simp_rw [hterm]
            by_cases hm : m < M
            · rw [if_pos hm, Finset.sum_eq_single m]
              · simp
              · intro n _ hnm; rw [if_neg (Ne.symm hnm)]
              · intro h; exact absurd (Finset.mem_range.mpr hm) h
            · rw [if_neg hm, Finset.sum_eq_zero]
              · simp
              · intro n hn; have hlt := Finset.mem_range.mp hn; rw [if_neg (by omega)]
          have hsum_ge : Summable (fun m : ℕ => if M ≤ m then ‖x m‖ ^ 2 else 0) :=
            Summable.of_nonneg_of_le (fun m => by split_ifs <;> positivity)
              (fun m => by split_ifs <;> simp) hx2
          have hsum_lt : Summable (fun m : ℕ => if m < M then ‖x m‖ ^ 2 else 0) :=
            summable_of_ne_finset_zero (s := Finset.range M) (fun m hm => by
              rw [Finset.mem_range] at hm; exact if_neg hm)
          have hsplit : (∑' m : ℕ, ‖x m‖ ^ 2) =
              (∑' m : ℕ, if m < M then ‖x m‖ ^ 2 else 0) +
              (∑' m : ℕ, if M ≤ m then ‖x m‖ ^ 2 else 0) := by
            rw [← hsum_lt.tsum_add hsum_ge]
            congr 1; ext m; by_cases h : m < M
            · rw [if_pos h, if_neg (by omega), add_zero]
            · rw [if_neg h, if_pos (by omega), zero_add]
          have hfin : (∑' m : ℕ, if m < M then ‖x m‖ ^ 2 else 0) =
              ∑ m ∈ Finset.range M, ‖x m‖ ^ 2 := by
            rw [tsum_eq_sum (s := Finset.range M)]
            · refine Finset.sum_congr rfl fun m hm => by rw [if_pos (Finset.mem_range.mp hm)]
            · intro m hm; rw [Finset.mem_range] at hm; exact if_neg hm
          have hlhs : (∑' m : ℕ, ‖((∑ n ∈ Finset.range M, (x n) • eN n) - x) m‖ ^ 2) =
              ∑' m : ℕ, if M ≤ m then ‖x m‖ ^ 2 else 0 := by
            congr 1; ext m; rw [hcoord m]
            by_cases hm : m < M
            · rw [if_pos hm, if_neg (by omega)]; simp
            · rw [if_neg hm, if_pos (by omega), norm_neg]
          linarith
        have hlt := hM₀ M hM
        rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith [sq_nonneg ‖(∑ n ∈ Finset.range M, (x n) • eN n) - x‖])] at hlt
        nlinarith [norm_nonneg ((∑ n ∈ Finset.range M, (x n) • eN n) - x)]
      have hK_tendsto : Tendsto (fun M => (KN N - K) (∑ n ∈ Finset.range M, (x n) • eN n))
          atTop (𝓝 ((KN N - K) x)) :=
        (KN N - K).continuous.continuousAt.tendsto.comp hx_tendsto
      have hnorm_tendsto : Tendsto (fun M => ‖(KN N - K) (∑ n ∈ Finset.range M, (x n) • eN n)‖)
          atTop (𝓝 ‖(KN N - K) x‖) :=
        continuous_norm.continuousAt.tendsto.comp hK_tendsto
      refine le_of_tendsto hnorm_tendsto ?_
      filter_upwards [Filter.eventually_ge_atTop N] with M hNM
      have heval : (KN N - K) (∑ n ∈ Finset.range M, (x n) • eN n) =
          -(∑ n ∈ Finset.Ico N M, (x n) • K (eN n)) := by
        have hKN_eval : KN N (∑ n ∈ Finset.range M, (x n) • eN n) =
            ∑ n ∈ Finset.range N, (x n) • K (eN n) := by
          simp only [KN, FunLike.coe_sum, Finset.sum_apply,
            ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
            innerSL_apply_apply]
          refine Finset.sum_congr rfl fun n hn => ?_
          congr 1
          rw [inner_eN_left, lp_finset_sum_apply]
          have hterm : ∀ m, ((x m) • eN m) n = if n = m then x m else 0 := fun m => by
            rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, eN_apply]
            split_ifs <;> simp
          simp_rw [hterm]
          rw [Finset.sum_eq_single n]
          · simp
          · intro m _ hmn; rw [if_neg (Ne.symm hmn)]
          · intro h; exact absurd (Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hn) hNM)) h
        have hK_eval : K (∑ n ∈ Finset.range M, (x n) • eN n) =
            ∑ n ∈ Finset.range M, (x n) • K (eN n) := by
          rw [map_sum]
          exact Finset.sum_congr rfl fun n _ => map_smul K (x n) (eN n)
        rw [sub_apply, hKN_eval, hK_eval]
        have hsplit : ∑ n ∈ Finset.range M, (x n) • K (eN n) =
            (∑ n ∈ Finset.range N, (x n) • K (eN n)) + ∑ n ∈ Finset.Ico N M, (x n) • K (eN n) := by
          rw [← Finset.sum_range_add_sum_Ico _ hNM]
        rw [hsplit]
        abel
      rw [heval, norm_neg]
      calc ‖∑ n ∈ Finset.Ico N M, (x n) • K (eN n)‖
          ≤ ∑ n ∈ Finset.Ico N M, ‖(x n) • K (eN n)‖ := norm_sum_le _ _
        _ = ∑ n ∈ Finset.Ico N M, ‖x n‖ * ‖K (eN n)‖ := by
            refine Finset.sum_congr rfl fun n _ => norm_smul _ _
        _ ≤ Real.sqrt (∑ n ∈ Finset.Ico N M, ‖x n‖ ^ 2) *
              Real.sqrt (∑ n ∈ Finset.Ico N M, ‖K (eN n)‖ ^ 2) := by
            have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Ico N M) (fun n => ‖x n‖) (fun n => ‖K (eN n)‖)
            rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
            exact Real.le_sqrt_of_sq_le hcs
        _ ≤ Real.sqrt (∑' n : ℕ, if N ≤ n then ‖K (eN n)‖ ^ 2 else 0) * ‖x‖ := by
            rw [mul_comm]
            have hx_le : Real.sqrt (∑ n ∈ Finset.Ico N M, ‖x n‖ ^ 2) ≤ ‖x‖ := by
              rw [← Real.sqrt_sq (norm_nonneg x), norm_sq_eq_tsum_H]
              refine Real.sqrt_le_sqrt ?_
              have hx2 : Summable (fun n : ℕ => ‖x n‖ ^ 2) := by
                simpa using (lp.memℓp x).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
              exact hx2.sum_le_tsum (Finset.Ico N M) (fun _ _ => sq_nonneg _)
            have hK_le : Real.sqrt (∑ n ∈ Finset.Ico N M, ‖K (eN n)‖ ^ 2) ≤
                Real.sqrt (∑' n : ℕ, if N ≤ n then ‖K (eN n)‖ ^ 2 else 0) := by
              refine Real.sqrt_le_sqrt ?_
              have hsum_ge : Summable (fun n : ℕ => if N ≤ n then ‖K (eN n)‖ ^ 2 else 0) :=
                Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity)
                  (fun n => by split_ifs <;> simp) hHS
              calc ∑ n ∈ Finset.Ico N M, ‖K (eN n)‖ ^ 2
                  = ∑ n ∈ Finset.Ico N M, if N ≤ n then ‖K (eN n)‖ ^ 2 else 0 :=
                    Finset.sum_congr rfl fun n hn => by rw [if_pos (Finset.mem_Ico.mp hn).1]
                _ ≤ ∑' n : ℕ, if N ≤ n then ‖K (eN n)‖ ^ 2 else 0 :=
                    hsum_ge.sum_le_tsum (Finset.Ico N M) (fun n _ => by split_ifs <;> positivity)
            exact mul_le_mul hK_le hx_le (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hsqrt_lt : Real.sqrt (∑' n : ℕ, if N ≤ n then ‖K (eN n)‖ ^ 2 else 0) < ε / 2 := by
      rw [Real.sqrt_lt' (by positivity)]
      exact htail_lt
    linarith
  exact isCompactOperator_of_tendsto hKN_tendsto (Eventually.of_forall hKN_comp)

private lemma orthogonal_eigenspaces_of_symm (A : H →L[ℂ] H) (hA : A.IsSymmetric)
    {μ₁ μ₂ : ℂ} (hne : μ₁ ≠ μ₂) {x y : H}
    (hx : x ∈ Module.End.eigenspace (A : Module.End ℂ H) μ₁)
    (hy : y ∈ Module.End.eigenspace (A : Module.End ℂ H) μ₂) :
    ⟪x, y⟫_ℂ = 0 := by
  by_cases hx0 : x = 0
  · subst hx0; simp
  have hx' : A x = μ₁ • x := Module.End.mem_eigenspace_iff.mp hx
  have hy' : A y = μ₂ • y := Module.End.mem_eigenspace_iff.mp hy
  have hμ1_real : conj μ₁ = μ₁ := by
    have h1 : ⟪A x, x⟫_ℂ = ⟪x, A x⟫_ℂ := hA x x
    rw [hx', inner_smul_left, inner_smul_right] at h1
    have hxx : ⟪x, x⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr hx0
    exact mul_right_cancel₀ hxx h1
  have h1 : ⟪A x, y⟫_ℂ = ⟪x, A y⟫_ℂ := hA x y
  rw [hx', hy', inner_smul_left, inner_smul_right, hμ1_real] at h1
  have hdiff : (μ₁ - μ₂) * ⟪x, y⟫_ℂ = 0 := by linear_combination h1
  exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hne)

private lemma hs_trace_eq_eigensum (K A : H →L[ℂ] H)
    (hHS : Summable (fun n : ℕ => ‖K (eN n)‖ ^ 2))
    (hA_eq : ∀ x y : H, ⟪A x, y⟫_ℂ = ⟪K x, K y⟫_ℂ) :
    Summable (fun μ : {μ : ℂ // μ ≠ 0} => μ.1.re * (Module.finrank ℂ (Module.End.eigenspace (A : Module.End ℂ H) μ.1) : ℝ)) ∧
    ∑' n : ℕ, ‖K (eN n)‖ ^ 2 =
      ∑' μ : {μ : ℂ // μ ≠ 0}, μ.1.re * (Module.finrank ℂ (Module.End.eigenspace (A : Module.End ℂ H) μ.1) : ℝ) := by
  have hK_comp : IsCompactOperator K := isCompactOperator_of_hilbertSchmidt K hHS
  have hA_symm : (A : Module.End ℂ H).IsSymmetric := fun x y => by
    change ⟪A x, y⟫_ℂ = ⟪x, A y⟫_ℂ
    rw [hA_eq x y, ← inner_conj_symm (K x), ← hA_eq y x, inner_conj_symm]
  have hA_eq_adj : A = K.adjoint.comp K := by
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_right ℂ
    intro y
    rw [hA_eq x y, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left]
  have hA_comp : IsCompactOperator A := by
    rw [hA_eq_adj]
    exact hK_comp.clm_comp K.adjoint
  have hfd : ∀ μ : {μ : ℂ // μ ≠ 0},
      FiniteDimensional ℂ (Module.End.eigenspace (A : Module.End ℂ H) μ.1) :=
    fun μ => ContinuousLinearMap.finite_dimensional_eigenspace hA_comp μ.1 μ.2
  let bPos : ∀ μ : {μ : ℂ // μ ≠ 0},
      OrthonormalBasis (Fin (Module.finrank ℂ (Module.End.eigenspace (A : Module.End ℂ H) μ.1))) ℂ
        (Module.End.eigenspace (A : Module.End ℂ H) μ.1) :=
    fun μ => haveI := hfd μ; stdOrthonormalBasis ℂ _
  have : CompleteSpace (Module.End.eigenspace (A : Module.End ℂ H) 0) :=
    completeSpace_coe_iff_isComplete.mpr (by
      have hker : (Module.End.eigenspace (A : Module.End ℂ H) 0 : Set H) = A ⁻¹' {0} := by
        ext x; simp
      have hcl : IsClosed (Module.End.eigenspace (A : Module.End ℂ H) 0 : Set H) := by
        rw [hker]; exact isClosed_singleton.preimage A.continuous
      exact hcl.isComplete)
  obtain ⟨ι₀, ⟨bZero⟩⟩ := exists_hilbertBasis ℂ (Module.End.eigenspace (A : Module.End ℂ H) 0)
  let I := ι₀ ⊕ Σ μ : {μ : ℂ // μ ≠ 0}, Fin (Module.finrank ℂ (Module.End.eigenspace (A : Module.End ℂ H) μ.1))
  let v : I → H := fun i => match i with
    | Sum.inl i₀ => (bZero i₀ : H)
    | Sum.inr ⟨μ, j⟩ => (bPos μ j : H)
  have hv_ortho : Orthonormal ℂ v := by
    constructor
    · intro i
      cases i with
      | inl i₀ => exact bZero.orthonormal.1 i₀
      | inr p => exact (bPos p.1).orthonormal.1 p.2
    · intro i₁ i₂ hne
      cases i₁ with
      | inl i₀ =>
        cases i₂ with
        | inl j₀ =>
          have hij : i₀ ≠ j₀ := fun h => hne (congrArg Sum.inl h)
          exact bZero.orthonormal.2 hij
        | inr p =>
          exact orthogonal_eigenspaces_of_symm A hA_symm (Ne.symm p.1.2) (bZero i₀).2 (bPos p.1 p.2).2
      | inr p₁ =>
        cases i₂ with
        | inl j₀ =>
          exact orthogonal_eigenspaces_of_symm A hA_symm p₁.1.2 (bPos p₁.1 p₁.2).2 (bZero j₀).2
        | inr p₂ =>
          by_cases hμ : p₁.1 = p₂.1
          · rcases p₁ with ⟨μ₁, j₁⟩
            rcases p₂ with ⟨μ₂, j₂⟩
            dsimp only at hμ
            subst hμ
            have hj : j₁ ≠ j₂ := fun h => hne (by subst h; rfl)
            exact (bPos μ₁).orthonormal.2 hj
          · exact orthogonal_eigenspaces_of_symm A hA_symm (fun h => hμ (Subtype.ext h))
              (bPos p₁.1 p₁.2).2 (bPos p₂.1 p₂.2).2
  have hv_bot : (Submodule.span ℂ (Set.range v))ᗮ = ⊥ := by
    rw [eq_bot_iff, ← ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hA_comp hA_symm]
    intro z hz
    have hle : (⨆ μ, Module.End.eigenspace (A : Module.End ℂ H) μ) ≤ (Submodule.span ℂ {z})ᗮ := by
      refine iSup_le fun μ y hy => ?_
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
      by_cases hμ : μ = 0
      · subst hμ
        let y0 : Module.End.eigenspace (A : Module.End ℂ H) 0 := ⟨y, hy⟩
        have hhas := bZero.hasSum_repr y0
        have hcont : Continuous (fun w : Module.End.eigenspace (A : Module.End ℂ H) 0 => ⟪(w : H), z⟫_ℂ) :=
          continuous_inner.comp (continuous_subtype_val.prodMk continuous_const)
        have hterm : ∀ i₀ : ι₀, ⟪((bZero.repr y0 i₀ • bZero i₀ : Module.End.eigenspace (A : Module.End ℂ H) 0) : H), z⟫_ℂ = 0 := by
          intro i₀
          change ⟪bZero.repr y0 i₀ • (bZero i₀ : H), z⟫_ℂ = 0
          rw [inner_smul_left]
          have hz0 : ⟪v (Sum.inl i₀), z⟫_ℂ = 0 :=
            (Submodule.mem_orthogonal _ _).mp hz _ (Submodule.subset_span ⟨Sum.inl i₀, rfl⟩)
          rw [show (bZero i₀ : H) = v (Sum.inl i₀) from rfl, hz0, mul_zero]
        let φz : Module.End.eigenspace (A : Module.End ℂ H) 0 →+ ℂ :=
          AddMonoidHom.mk' (fun w => ⟪(w : H), z⟫_ℂ)
            (fun w₁ w₂ => by change ⟪(w₁ : H) + (w₂ : H), z⟫_ℂ = _; rw [inner_add_left])
        have hhas0 : HasSum (fun i₀ : ι₀ => φz (bZero.repr y0 i₀ • bZero i₀)) (φz y0) :=
          hhas.map φz hcont
        have h0 : (fun i₀ : ι₀ => φz (bZero.repr y0 i₀ • bZero i₀)) = fun _ => (0 : ℂ) :=
          funext hterm
        rw [h0] at hhas0
        exact hhas0.unique hasSum_zero
      · let μ' : {μ : ℂ // μ ≠ 0} := ⟨μ, hμ⟩
        let yμ : Module.End.eigenspace (A : Module.End ℂ H) μ'.1 := ⟨y, hy⟩
        have hrep := (bPos μ').sum_repr' yμ
        have hsub : y = ∑ j, ⟪(bPos μ') j, yμ⟫_ℂ • v (Sum.inr ⟨μ', j⟩) := by
          have := congr_arg Subtype.val hrep
          simpa [v] using this.symm
        rw [hsub, sum_inner]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [inner_smul_left]
        have hz0 : ⟪v (Sum.inr ⟨μ', j⟩), z⟫_ℂ = 0 :=
          (Submodule.mem_orthogonal _ _).mp hz _ (Submodule.subset_span ⟨Sum.inr ⟨μ', j⟩, rfl⟩)
        rw [hz0, mul_zero]
    rw [Submodule.mem_orthogonal]
    intro x hx
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hle hx)
  let B : HilbertBasis I ℂ H := HilbertBasis.mkOfOrthogonalEqBot hv_ortho hv_bot
  have hENN : (∑' i : I, ENNReal.ofReal (‖K (v i)‖ ^ 2)) = ∑' n : ℕ, ENNReal.ofReal (‖K (eN n)‖ ^ 2) := by
    have hparseval_eN : ∀ w : H, ENNReal.ofReal (‖w‖ ^ 2) = ∑' m : ℕ, ENNReal.ofReal (‖⟪eN m, w⟫_ℂ‖ ^ 2) := by
      intro w
      rw [norm_sq_eq_tsum_H]
      have hw : Summable (fun m : ℕ => ‖w m‖ ^ 2) := by
        simpa using (lp.memℓp w).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hw]
      congr 1; ext m; rw [inner_eN_left]
    have hparseval_B : ∀ w : H, ENNReal.ofReal (‖w‖ ^ 2) = ∑' i : I, ENNReal.ofReal (‖⟪v i, w⟫_ℂ‖ ^ 2) := by
      intro w
      have hrepr : ‖B.repr w‖ ^ 2 = ‖w‖ ^ 2 := by rw [LinearIsometryEquiv.norm_map]
      rw [← hrepr]
      have h2 : ⟪B.repr w, B.repr w⟫_ℂ = ∑' i : I, ⟪B.repr w i, B.repr w i⟫_ℂ :=
        lp.inner_eq_tsum (B.repr w) (B.repr w)
      have hre : (⟪B.repr w, B.repr w⟫_ℂ).re = ‖B.repr w‖ ^ 2 := by
        rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
        change (((‖B.repr w‖ : ℝ) : ℂ) ^ 2).re = ‖B.repr w‖ ^ 2
        rw [← Complex.ofReal_pow, Complex.ofReal_re]
      have hsum : Summable (fun i : I => ‖B.repr w i‖ ^ 2) := by
        simpa using (lp.memℓp (B.repr w)).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
      have hsq : ‖B.repr w‖ ^ 2 = ∑' i : I, ‖B.repr w i‖ ^ 2 := by
        rw [← hre, h2]
        have hs : Summable (fun i : I => ⟪B.repr w i, B.repr w i⟫_ℂ) :=
          Summable.of_norm (by simpa [RCLike.inner_apply, norm_mul, sq] using hsum)
        rw [Complex.re_tsum hs]
        congr 1; ext i
        rw [RCLike.inner_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      rw [hsq, ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hsum]
      congr 1; ext i
      rw [HilbertBasis.repr_apply_apply, HilbertBasis.coe_mkOfOrthogonalEqBot]
    calc ∑' i : I, ENNReal.ofReal (‖K (v i)‖ ^ 2)
        = ∑' i : I, ∑' m : ℕ, ENNReal.ofReal (‖⟪eN m, K (v i)⟫_ℂ‖ ^ 2) := by
          congr 1; ext i; exact hparseval_eN (K (v i))
      _ = ∑' m : ℕ, ∑' i : I, ENNReal.ofReal (‖⟪eN m, K (v i)⟫_ℂ‖ ^ 2) := ENNReal.tsum_comm
      _ = ∑' m : ℕ, ∑' i : I, ENNReal.ofReal (‖⟪v i, K.adjoint (eN m)⟫_ℂ‖ ^ 2) := by
          congr 1; ext m; congr 1; ext i
          rw [← ContinuousLinearMap.adjoint_inner_left, norm_inner_symm]
      _ = ∑' m : ℕ, ENNReal.ofReal (‖K.adjoint (eN m)‖ ^ 2) := by
          congr 1; ext m; exact (hparseval_B (K.adjoint (eN m))).symm
      _ = ∑' m : ℕ, ∑' n : ℕ, ENNReal.ofReal (‖⟪eN n, K.adjoint (eN m)⟫_ℂ‖ ^ 2) := by
          congr 1; ext m; exact hparseval_eN (K.adjoint (eN m))
      _ = ∑' n : ℕ, ∑' m : ℕ, ENNReal.ofReal (‖⟪eN n, K.adjoint (eN m)⟫_ℂ‖ ^ 2) := ENNReal.tsum_comm
      _ = ∑' n : ℕ, ∑' m : ℕ, ENNReal.ofReal (‖⟪eN m, K (eN n)⟫_ℂ‖ ^ 2) := by
          congr 1; ext n; congr 1; ext m
          rw [ContinuousLinearMap.adjoint_inner_right, norm_inner_symm]
      _ = ∑' n : ℕ, ENNReal.ofReal (‖K (eN n)‖ ^ 2) := by
          congr 1; ext n; exact (hparseval_eN (K (eN n))).symm
  have hKv_zero : ∀ i₀ : ι₀, ‖K (v (Sum.inl i₀))‖ ^ 2 = 0 := by
    intro i₀
    have h0 : A (v (Sum.inl i₀)) = 0 := by
      have := Module.End.mem_eigenspace_iff.mp (bZero i₀).2
      simpa using this
    have := hA_eq (v (Sum.inl i₀)) (v (Sum.inl i₀))
    rw [h0, inner_zero_left] at this
    have hre := congr_arg Complex.re this
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)] at hre
    have hre' : (((‖K (v (Sum.inl i₀))‖ : ℝ) : ℂ) ^ 2).re = ‖K (v (Sum.inl i₀))‖ ^ 2 := by
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    rw [Complex.zero_re] at hre
    exact hre'.symm.trans hre.symm
  have hKv_pos : ∀ (μ : {μ : ℂ // μ ≠ 0}) (j : Fin (Module.finrank ℂ (Module.End.eigenspace (A : Module.End ℂ H) μ.1))),
      ‖K (v (Sum.inr ⟨μ, j⟩))‖ ^ 2 = μ.1.re := by
    intro μ j
    have heig : A (v (Sum.inr ⟨μ, j⟩)) = μ.1 • v (Sum.inr ⟨μ, j⟩) :=
      Module.End.mem_eigenspace_iff.mp (bPos μ j).2
    have hnorm : ‖v (Sum.inr ⟨μ, j⟩)‖ = 1 := (bPos μ).orthonormal.1 j
    have hinner := hA_eq (v (Sum.inr ⟨μ, j⟩)) (v (Sum.inr ⟨μ, j⟩))
    rw [heig, inner_smul_left, inner_self_eq_norm_sq_to_K (𝕜 := ℂ), hnorm] at hinner
    have hre := congr_arg Complex.re hinner
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)] at hre
    have hre' : (((‖K (v (Sum.inr ⟨μ, j⟩))‖ : ℝ) : ℂ) ^ 2).re = ‖K (v (Sum.inr ⟨μ, j⟩))‖ ^ 2 := by
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    have h1 : (starRingEnd ℂ μ.1 * ((1 : ℝ) : ℂ) ^ 2).re = μ.1.re := by simp
    exact hre'.symm.trans (hre.symm.trans h1)
  have hENN_fin : (∑' n : ℕ, ENNReal.ofReal (‖K (eN n)‖ ^ 2)) =
      ENNReal.ofReal (∑' n : ℕ, ‖K (eN n)‖ ^ 2) :=
    (ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hHS).symm
  have hENN_lhs : (∑' i : I, ENNReal.ofReal (‖K (v i)‖ ^ 2)) =
      ∑' μ : {μ : ℂ // μ ≠ 0}, ENNReal.ofReal (μ.1.re * (Module.finrank ℂ (Module.End.eigenspace (A : Module.End ℂ H) μ.1) : ℝ)) := by
    rw [tsum_sum_eq_add_ennreal]
    have hz : (∑' i₀ : ι₀, ENNReal.ofReal (‖K (v (Sum.inl i₀))‖ ^ 2)) = 0 := by
      simp [hKv_zero]
    rw [hz, zero_add, ENNReal.tsum_sigma']
    congr 1; ext μ
    rw [tsum_fintype]
    have hterm : ∀ j, ENNReal.ofReal (‖K (v (Sum.inr ⟨μ, j⟩))‖ ^ 2) = ENNReal.ofReal μ.1.re :=
      fun j => by rw [hKv_pos μ j]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_comm]
  have hnonneg : ∀ μ : {μ : ℂ // μ ≠ 0},
      0 ≤ μ.1.re * (Module.finrank ℂ (Module.End.eigenspace (A : Module.End ℂ H) μ.1) : ℝ) := by
    intro μ
    by_cases h0 : Module.finrank ℂ (Module.End.eigenspace (A : Module.End ℂ H) μ.1) = 0
    · simp [h0]
    · have hne : 0 < Module.finrank ℂ (Module.End.eigenspace (A : Module.End ℂ H) μ.1) :=
        Nat.pos_of_ne_zero h0
      have hμ_nonneg : 0 ≤ μ.1.re := by
        rw [← hKv_pos μ ⟨0, hne⟩]
        exact sq_nonneg _
      exact mul_nonneg hμ_nonneg (Nat.cast_nonneg _)
  have hsum_eig : Summable (fun μ : {μ : ℂ // μ ≠ 0} =>
      μ.1.re * (Module.finrank ℂ (Module.End.eigenspace (A : Module.End ℂ H) μ.1) : ℝ)) :=
    summable_of_tsum_ofReal_ne_top _ hnonneg (by
      rw [← hENN_lhs, hENN, hENN_fin]; exact ENNReal.ofReal_ne_top)
  refine ⟨hsum_eig, ?_⟩
  have heq_enn : ENNReal.ofReal (∑' n : ℕ, ‖K (eN n)‖ ^ 2) =
      ENNReal.ofReal (∑' μ : {μ : ℂ // μ ≠ 0}, μ.1.re * (Module.finrank ℂ (Module.End.eigenspace (A : Module.End ℂ H) μ.1) : ℝ)) := by
    rw [← hENN_fin, ← hENN, hENN_lhs, ENNReal.ofReal_tsum_of_nonneg hnonneg hsum_eig]
  exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg fun _ => sq_nonneg _)
    (tsum_nonneg hnonneg)).mp heq_enn

private lemma tsum_pair_eq_tsum_weighted (f : ℕ → ℝ) (hf_nonneg : ∀ m, 0 ≤ f m)
    (hf_sum : Summable (fun m : ℕ => ((m : ℝ) + 1) * f m)) :
    Summable (fun n : ℕ => ∑' k : ℕ, f (n + k)) ∧
    (∑' n : ℕ, ∑' k : ℕ, f (n + k)) = ∑' m : ℕ, ((m : ℝ) + 1) * f m := by
  have hENN : (∑' n : ℕ, ∑' k : ℕ, ENNReal.ofReal (f (n + k))) =
      ∑' m : ℕ, ENNReal.ofReal (((m : ℝ) + 1) * f m) := by
    rw [← ENNReal.tsum_prod' (f := fun p : ℕ × ℕ => ENNReal.ofReal (f (p.1 + p.2)))]
    have hsplit : (∑' p : ℕ × ℕ, ENNReal.ofReal (f (p.1 + p.2))) =
        ∑' m : ℕ, ∑' p : {p : ℕ × ℕ // p.1 + p.2 = m}, ENNReal.ofReal (f (p.1.1 + p.1.2)) := by
      let e : (Σ m : ℕ, {p : ℕ × ℕ // p.1 + p.2 = m}) ≃ ℕ × ℕ :=
        { toFun := fun s => s.2.1
          invFun := fun p => ⟨p.1 + p.2, ⟨p, rfl⟩⟩
          left_inv := fun ⟨m, ⟨p, hp⟩⟩ => by subst hp; rfl
          right_inv := fun _ => rfl }
      rw [← Equiv.tsum_eq e, ENNReal.tsum_sigma']
      rfl
    rw [hsplit]
    congr 1; ext m
    let eFin : Fin (m + 1) ≃ {p : ℕ × ℕ // p.1 + p.2 = m} :=
      { toFun := fun i => ⟨(i.1, m - i.1), by omega⟩
        invFun := fun p => ⟨p.1.1, by omega⟩
        left_inv := fun i => Fin.ext rfl
        right_inv := fun ⟨⟨a, b⟩, h⟩ => Subtype.ext (Prod.ext rfl (by dsimp only; omega)) }
    rw [← Equiv.tsum_eq eFin, tsum_fintype]
    have hterm : ∀ i : Fin (m + 1), ENNReal.ofReal (f ((eFin i).1.1 + (eFin i).1.2)) =
        ENNReal.ofReal (f m) := fun i => by rw [(eFin i).2]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    push_cast
    rfl
  have hf_n : ∀ n : ℕ, Summable (fun k : ℕ => f (n + k)) := fun n => by
    have hle : ∀ k : ℕ, f (n + k) ≤ (((n + k : ℕ) : ℝ) + 1) * f (n + k) := fun k => by
      have : (1 : ℝ) ≤ ((n + k : ℕ) : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (n + k)]
      nlinarith [hf_nonneg (n + k)]
    exact Summable.of_nonneg_of_le (fun k => hf_nonneg _) hle
      (hf_sum.comp_injective (fun _ _ h => by omega))
  have hENN_inner : ∀ n : ℕ, (∑' k : ℕ, ENNReal.ofReal (f (n + k))) =
      ENNReal.ofReal (∑' k : ℕ, f (n + k)) := fun n =>
    (ENNReal.ofReal_tsum_of_nonneg (fun k => hf_nonneg _) (hf_n n)).symm
  simp_rw [hENN_inner] at hENN
  have hsum_out : Summable (fun n : ℕ => ∑' k : ℕ, f (n + k)) :=
    summable_of_tsum_ofReal_ne_top _ (fun n => tsum_nonneg fun k => hf_nonneg _) (by
      rw [hENN, ← ENNReal.ofReal_tsum_of_nonneg (fun m => mul_nonneg (by positivity) (hf_nonneg m)) hf_sum]
      exact ENNReal.ofReal_ne_top)
  refine ⟨hsum_out, ?_⟩
  have heq_enn : ENNReal.ofReal (∑' n : ℕ, ∑' k : ℕ, f (n + k)) =
      ENNReal.ofReal (∑' m : ℕ, ((m : ℝ) + 1) * f m) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun n => tsum_nonneg fun k => hf_nonneg _) hsum_out,
      hENN, ← ENNReal.ofReal_tsum_of_nonneg (fun m => mul_nonneg (by positivity) (hf_nonneg m)) hf_sum]
  exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg fun _ => tsum_nonneg fun _ => hf_nonneg _)
    (tsum_nonneg fun m => mul_nonneg (by positivity) (hf_nonneg m))).mp heq_enn

private theorem main_proof : ∀ a : ℤ → ℂ,
    Summable (fun n : ℤ => |(n : ℝ)| * ‖a n‖ ^ 2) →
    (∀ k : ℤ, ∑' n : ℤ, a n * starRingEnd ℂ (a (n + k)) = if k = 0 then 1 else 0) →
    ∃ m : ℤ, HasSum (fun n : ℤ => (n : ℝ) * ‖a n‖ ^ 2) (m : ℝ) := by
  intro a h1 horth
  have h2 : Summable (fun n : ℤ => ‖a n‖ ^ 2) := summable_norm_sq_of_weighted h1
  have hsum_signed : Summable (fun n : ℤ => (n : ℝ) * ‖a n‖ ^ 2) := by
    refine Summable.of_norm ?_
    refine h1.congr fun n => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖a n‖)]
  let U := isometryOfOrthonormal (uVec h2) (orthonormal_uVec h2 horth)
  let V := isometryOfOrthonormal (vVec h2) (orthonormal_vVec h2 horth)
  let T : H →L[ℂ] H := projPos.comp (U.toContinuousLinearMap.comp embNat.toContinuousLinearMap)
  let T' : H →L[ℂ] H := projPos.comp (V.toContinuousLinearMap.comp embNat.toContinuousLinearMap)
  let K₁ : H →L[ℂ] H := projNeg.comp (U.toContinuousLinearMap.comp embNat.toContinuousLinearMap)
  let K₂ : H →L[ℂ] H := projNeg.comp (V.toContinuousLinearMap.comp embNat.toContinuousLinearMap)
  let A : H →L[ℂ] H := ContinuousLinearMap.id ℂ H - T'.comp T
  let B : H →L[ℂ] H := ContinuousLinearMap.id ℂ H - T.comp T'
  have hT_adj : ∀ x y : H, ⟪T x, y⟫_ℂ = ⟪x, T' y⟫_ℂ := by
    intro x y
    change ⟪projPos (U (embNat x)), y⟫_ℂ = ⟪x, projPos (V (embNat y))⟫_ℂ
    rw [inner_projPos_eq_inner_embNat, ← inner_conj_symm x, inner_projPos_eq_inner_embNat,
      inner_conj_symm, inner_isometry_adjoint h2 horth]
  have hA_eq : ∀ x y : H, ⟪A x, y⟫_ℂ = ⟪K₁ x, K₁ y⟫_ℂ := by
    intro x y
    have h1' : ⟪A x, y⟫_ℂ = ⟪x, y⟫_ℂ - ⟪T x, T y⟫_ℂ := by
      change ⟪x - T' (T x), y⟫_ℂ = _
      rw [inner_sub_left, ← inner_conj_symm (T' (T x)) y, ← hT_adj y (T x), inner_conj_symm]
    rw [h1']
    have hU := U.inner_map_map (embNat x) (embNat y)
    have hemb := embNat.inner_map_map x y
    rw [inner_projPos_add_projNeg (U (embNat x)) (U (embNat y))] at hU
    change ⟪x, y⟫_ℂ - ⟪projPos (U (embNat x)), projPos (U (embNat y))⟫_ℂ =
      ⟪projNeg (U (embNat x)), projNeg (U (embNat y))⟫_ℂ
    linear_combination -hU - hemb
  have hB_eq : ∀ x y : H, ⟪B x, y⟫_ℂ = ⟪K₂ x, K₂ y⟫_ℂ := by
    intro x y
    have h1' : ⟪B x, y⟫_ℂ = ⟪x, y⟫_ℂ - ⟪T' x, T' y⟫_ℂ := by
      change ⟪x - T (T' x), y⟫_ℂ = _
      rw [inner_sub_left, hT_adj (T' x) y]
    rw [h1']
    have hV := V.inner_map_map (embNat x) (embNat y)
    have hemb := embNat.inner_map_map x y
    rw [inner_projPos_add_projNeg (V (embNat x)) (V (embNat y))] at hV
    change ⟪x, y⟫_ℂ - ⟪projPos (V (embNat x)), projPos (V (embNat y))⟫_ℂ =
      ⟪projNeg (V (embNat x)), projNeg (V (embNat y))⟫_ℂ
    linear_combination -hV - hemb
  have hK1_eN : ∀ n : ℕ, ‖K₁ (eN n)‖ ^ 2 = ∑' k : ℕ, ‖a (Int.negSucc (n + k))‖ ^ 2 := by
    intro n
    rw [norm_sq_eq_tsum_H]
    congr 1; ext k
    change ‖(U (embNat (eN n))) (Int.negSucc k)‖ ^ 2 = _
    rw [embNat_single]
    change ‖(isometryOfOrthonormal (uVec h2) _ (lp.single 2 (n : ℤ) 1)) (Int.negSucc k)‖ ^ 2 = _
    rw [isometryOfOrthonormal_single]
    change ‖a (Int.negSucc k - (n : ℤ))‖ ^ 2 = _
    have hidx : Int.negSucc k - (n : ℤ) = Int.negSucc (n + k) := by omega
    rw [hidx]
  have hK2_eN : ∀ n : ℕ, ‖K₂ (eN n)‖ ^ 2 = ∑' k : ℕ, ‖a ((n + k + 1 : ℕ) : ℤ)‖ ^ 2 := by
    intro n
    rw [norm_sq_eq_tsum_H]
    congr 1; ext k
    change ‖(V (embNat (eN n))) (Int.negSucc k)‖ ^ 2 = _
    rw [embNat_single]
    change ‖(isometryOfOrthonormal (vVec h2) _ (lp.single 2 (n : ℤ) 1)) (Int.negSucc k)‖ ^ 2 = _
    rw [isometryOfOrthonormal_single]
    change ‖conj (a ((n : ℤ) - Int.negSucc k))‖ ^ 2 = _
    have hidx : (n : ℤ) - Int.negSucc k = ((n + k + 1 : ℕ) : ℤ) := by omega
    rw [hidx, RCLike.norm_conj]
  have hsum_neg : Summable (fun m : ℕ => ((m : ℝ) + 1) * ‖a (Int.negSucc m)‖ ^ 2) := by
    have hneg_inj : Function.Injective Int.negSucc := fun _ _ h => by omega
    have := h1.comp_injective hneg_inj
    refine this.congr fun m => ?_
    change |(Int.negSucc m : ℝ)| * ‖a (Int.negSucc m)‖ ^ 2 = ((m : ℝ) + 1) * ‖a (Int.negSucc m)‖ ^ 2
    have habs : |(Int.negSucc m : ℝ)| = (m : ℝ) + 1 := by
      have : (Int.negSucc m : ℝ) = -((m : ℝ) + 1) := by rw [Int.cast_negSucc]; push_cast; ring
      rw [this, abs_neg, abs_of_nonneg (by positivity)]
    rw [habs]
  have hsum_pos : Summable (fun m : ℕ => ((m : ℝ) + 1) * ‖a ((m + 1 : ℕ) : ℤ)‖ ^ 2) := by
    have hpos_inj : Function.Injective (fun m : ℕ => ((m + 1 : ℕ) : ℤ)) := fun a b h => by
      dsimp only at h; omega
    have := h1.comp_injective hpos_inj
    refine this.congr fun m => ?_
    change |(((m + 1 : ℕ) : ℤ) : ℝ)| * ‖a ((m + 1 : ℕ) : ℤ)‖ ^ 2 = ((m : ℝ) + 1) * ‖a ((m + 1 : ℕ) : ℤ)‖ ^ 2
    have habs : |(((m + 1 : ℕ) : ℤ) : ℝ)| = (m : ℝ) + 1 := by
      push_cast; rw [abs_of_nonneg (by positivity)]
    rw [habs]
  obtain ⟨hK1_HS', hK1_sum'⟩ := tsum_pair_eq_tsum_weighted (fun m => ‖a (Int.negSucc m)‖ ^ 2)
    (fun _ => sq_nonneg _) hsum_neg
  obtain ⟨hK2_HS', hK2_sum'⟩ := tsum_pair_eq_tsum_weighted (fun m => ‖a ((m + 1 : ℕ) : ℤ)‖ ^ 2)
    (fun _ => sq_nonneg _) hsum_pos
  have hK1_HS : Summable (fun n : ℕ => ‖K₁ (eN n)‖ ^ 2) := hK1_HS'.congr (fun n => (hK1_eN n).symm)
  have hK2_HS : Summable (fun n : ℕ => ‖K₂ (eN n)‖ ^ 2) := hK2_HS'.congr (fun n => (hK2_eN n).symm)
  have hK1_sum : (∑' n : ℕ, ‖K₁ (eN n)‖ ^ 2) = ∑' m : ℕ, ((m : ℝ) + 1) * ‖a (Int.negSucc m)‖ ^ 2 := by
    simp_rw [hK1_eN]; exact hK1_sum'
  have hK2_sum : (∑' n : ℕ, ‖K₂ (eN n)‖ ^ 2) = ∑' m : ℕ, ((m : ℝ) + 1) * ‖a ((m + 1 : ℕ) : ℤ)‖ ^ 2 := by
    simp_rw [hK2_eN]; exact hK2_sum'
  have hdiff_eq : (∑' z : ℤ, (z : ℝ) * ‖a z‖ ^ 2) =
      (∑' n : ℕ, ‖K₂ (eN n)‖ ^ 2) - (∑' n : ℕ, ‖K₁ (eN n)‖ ^ 2) := by
    rw [tsum_int_eq_add_nat _ hsum_signed]
    have hpos_eq : (∑' n : ℕ, ((n : ℤ) : ℝ) * ‖a (n : ℤ)‖ ^ 2) =
        ∑' m : ℕ, ((m : ℝ) + 1) * ‖a ((m + 1 : ℕ) : ℤ)‖ ^ 2 := by
      have hpos_sum : Summable (fun n : ℕ => ((n : ℤ) : ℝ) * ‖a (n : ℤ)‖ ^ 2) :=
        hsum_signed.comp_injective Nat.cast_injective
      rw [hpos_sum.tsum_eq_zero_add]
      simp only [Int.cast_natCast, Nat.cast_zero, Int.cast_zero, zero_mul, zero_add]
      congr 1; funext m; push_cast; ring
    have hneg_eq : (∑' m : ℕ, ((Int.negSucc m : ℤ) : ℝ) * ‖a (Int.negSucc m)‖ ^ 2) =
        -(∑' m : ℕ, ((m : ℝ) + 1) * ‖a (Int.negSucc m)‖ ^ 2) := by
      rw [← tsum_neg]
      congr 1; funext m; rw [Int.cast_negSucc]; push_cast; ring
    rw [hpos_eq, hneg_eq, hK1_sum, hK2_sum]
    ring
  obtain ⟨hsumA, htrA⟩ := hs_trace_eq_eigensum K₁ A hK1_HS hA_eq
  obtain ⟨hsumB, htrB⟩ := hs_trace_eq_eigensum K₂ B hK2_HS hB_eq
  have hfinrank_eq : ∀ μ : {μ : ℂ // μ ≠ 0}, μ.1 ≠ 1 →
      Module.finrank ℂ (Module.End.eigenspace (A : Module.End ℂ H) μ.1) =
        Module.finrank ℂ (Module.End.eigenspace (B : Module.End ℂ H) μ.1) := by
    intro μ hμ1
    have hK1_comp : IsCompactOperator K₁ := isCompactOperator_of_hilbertSchmidt K₁ hK1_HS
    have hK2_comp : IsCompactOperator K₂ := isCompactOperator_of_hilbertSchmidt K₂ hK2_HS
    have hA_comp : IsCompactOperator A := by
      have : A = K₁.adjoint.comp K₁ := by
        apply ContinuousLinearMap.ext; intro x; apply ext_inner_right ℂ; intro y
        rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left, hA_eq x y]
      rw [this]; exact hK1_comp.clm_comp K₁.adjoint
    have hB_comp : IsCompactOperator B := by
      have : B = K₂.adjoint.comp K₂ := by
        apply ContinuousLinearMap.ext; intro x; apply ext_inner_right ℂ; intro y
        rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left, hB_eq x y]
      rw [this]; exact hK2_comp.clm_comp K₂.adjoint
    have : FiniteDimensional ℂ (Module.End.eigenspace (A : Module.End ℂ H) μ.1) :=
      ContinuousLinearMap.finite_dimensional_eigenspace hA_comp μ.1 μ.2
    have : FiniteDimensional ℂ (Module.End.eigenspace (B : Module.End ℂ H) μ.1) :=
      ContinuousLinearMap.finite_dimensional_eigenspace hB_comp μ.1 μ.2
    have hAB_map : ∀ x ∈ Module.End.eigenspace (A : Module.End ℂ H) μ.1,
        T x ∈ Module.End.eigenspace (B : Module.End ℂ H) μ.1 := by
      intro x hx
      rw [Module.End.mem_eigenspace_iff] at hx ⊢
      change T x - T (T' (T x)) = μ.1 • T x
      have hx' : x - T' (T x) = μ.1 • x := hx
      calc T x - T (T' (T x)) = T (x - T' (T x)) := (map_sub T _ _).symm
        _ = T (μ.1 • x) := by rw [hx']
        _ = μ.1 • T x := map_smul T _ _
    have hBA_map : ∀ y ∈ Module.End.eigenspace (B : Module.End ℂ H) μ.1,
        T' y ∈ Module.End.eigenspace (A : Module.End ℂ H) μ.1 := by
      intro y hy
      rw [Module.End.mem_eigenspace_iff] at hy ⊢
      change T' y - T' (T (T' y)) = μ.1 • T' y
      have hy' : y - T (T' y) = μ.1 • y := hy
      calc T' y - T' (T (T' y)) = T' (y - T (T' y)) := (map_sub T' _ _).symm
        _ = T' (μ.1 • y) := by rw [hy']
        _ = μ.1 • T' y := map_smul T' _ _
    let φAB : Module.End.eigenspace (A : Module.End ℂ H) μ.1 →ₗ[ℂ]
        Module.End.eigenspace (B : Module.End ℂ H) μ.1 :=
      { toFun := fun x => ⟨T x.1, hAB_map x.1 x.2⟩
        map_add' := fun x₁ x₂ => Subtype.ext (map_add T x₁.1 x₂.1)
        map_smul' := fun c x => Subtype.ext (map_smul T c x.1) }
    let φBA : Module.End.eigenspace (B : Module.End ℂ H) μ.1 →ₗ[ℂ]
        Module.End.eigenspace (A : Module.End ℂ H) μ.1 :=
      { toFun := fun y => ⟨T' y.1, hBA_map y.1 y.2⟩
        map_add' := fun y₁ y₂ => Subtype.ext (map_add T' y₁.1 y₂.1)
        map_smul' := fun c y => Subtype.ext (map_smul T' c y.1) }
    have hφAB_inj : Function.Injective φAB := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      have hTx : T x.1 = 0 := congr_arg Subtype.val hx
      have hAx : x.1 - T' (T x.1) = μ.1 • x.1 := Module.End.mem_eigenspace_iff.mp x.2
      rw [hTx, map_zero, sub_zero] at hAx
      have hsub : (1 - μ.1) • x.1 = 0 := by rw [sub_smul, one_smul, ← hAx, sub_self]
      have hne : (1 : ℂ) - μ.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hμ1)
      exact Subtype.ext ((smul_eq_zero.mp hsub).resolve_left hne)
    have hφBA_inj : Function.Injective φBA := by
      rw [injective_iff_map_eq_zero]
      intro y hy
      have hTy : T' y.1 = 0 := congr_arg Subtype.val hy
      have hBy : y.1 - T (T' y.1) = μ.1 • y.1 := Module.End.mem_eigenspace_iff.mp y.2
      rw [hTy, map_zero, sub_zero] at hBy
      have hsub : (1 - μ.1) • y.1 = 0 := by rw [sub_smul, one_smul, ← hBy, sub_self]
      have hne : (1 : ℂ) - μ.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hμ1)
      exact Subtype.ext ((smul_eq_zero.mp hsub).resolve_left hne)
    exact le_antisymm (LinearMap.finrank_le_finrank_of_injective hφAB_inj)
      (LinearMap.finrank_le_finrank_of_injective hφBA_inj)
  let m : ℤ :=
    (Module.finrank ℂ (Module.End.eigenspace (B : Module.End ℂ H) 1) : ℤ) -
    (Module.finrank ℂ (Module.End.eigenspace (A : Module.End ℂ H) 1) : ℤ)
  refine ⟨m, ?_⟩
  have hval : (∑' z : ℤ, (z : ℝ) * ‖a z‖ ^ 2) = (m : ℝ) := by
    rw [hdiff_eq, htrA, htrB, ← hsumB.tsum_sub hsumA]
    let oneSub : {μ : ℂ // μ ≠ 0} := ⟨1, one_ne_zero⟩
    rw [tsum_eq_single oneSub]
    · simp [oneSub, m]
    · intro μ hμ
      have hne1 : μ.1 ≠ 1 := fun h => hμ (Subtype.ext h)
      rw [hfinrank_eq μ hne1, sub_self]
  rw [← hval]
  exact hsum_signed.hasSum

end OMA.S_mo_255343_Proof

theorem OMA.solution : type_of% @OMA.S_mo_255343.main :=
  OMA.S_mo_255343_Proof.main_proof
