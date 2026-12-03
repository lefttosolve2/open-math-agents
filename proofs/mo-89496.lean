import OMAStatements.S_mo_89496

open scoped lp RealInnerProductSpace

private noncomputable def geomL2 : ℓ²(ℕ, ℝ) :=
  ⟨(fun n => (1 / 2 : ℝ) ^ n : PreLp (fun _ : ℕ => ℝ)), by
    change Memℓp (fun n : ℕ => (1 / 2 : ℝ) ^ n) 2
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
    simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs, abs_pow,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hpow : ∀ n : ℕ, ((1 / 2 : ℝ) ^ n) ^ (2 : ℝ) = (1 / 4 : ℝ) ^ n := by
      intro n
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul, mul_comm, pow_mul]
      norm_num
    simp_rw [hpow]
    exact summable_geometric_of_lt_one (by norm_num) (by norm_num)⟩

private noncomputable def householder (w : ℓ²(ℕ, ℝ)) (hw : ‖w‖ = 1) :
    ℓ²(ℕ, ℝ) ≃ₗᵢ[ℝ] ℓ²(ℕ, ℝ) where
  toFun x := x - (2 * ⟪w, x⟫) • w
  invFun x := x - (2 * ⟪w, x⟫) • w
  map_add' x y := by
    rw [inner_add_right, mul_add, add_smul]
    abel
  map_smul' c x := by
    simp only [RingHom.id_apply, inner_smul_right, smul_sub, smul_smul]
    congr 1
    congr 1
    ring
  left_inv x := by
    dsimp only
    have hww : ⟪w, w⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, hw]; norm_num
    rw [inner_sub_right, inner_smul_right, hww, mul_one]
    rw [sub_eq_add_neg, sub_eq_add_neg, add_assoc, ← neg_smul, ← neg_smul, ← add_smul]
    have h0 : -(2 * ⟪w, x⟫) + -(2 * (⟪w, x⟫ - 2 * ⟪w, x⟫)) = 0 := by ring
    rw [h0, zero_smul, add_zero]
  right_inv x := by
    change x - (2 * ⟪w, x⟫) • w - (2 * ⟪w, x - (2 * ⟪w, x⟫) • w⟫) • w = x
    have hww : ⟪w, w⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, hw]; norm_num
    rw [inner_sub_right, inner_smul_right, hww, mul_one]
    rw [sub_eq_add_neg, sub_eq_add_neg, add_assoc, ← neg_smul, ← neg_smul, ← add_smul]
    have h0 : -(2 * ⟪w, x⟫) + -(2 * (⟪w, x⟫ - 2 * ⟪w, x⟫)) = 0 := by ring
    rw [h0, zero_smul, add_zero]
  norm_map' x := by
    have hsq : ‖x - (2 * ⟪w, x⟫) • w‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
      rw [inner_sub_left, inner_sub_right, inner_sub_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
      have hww : ⟪w, w⟫ = 1 := by
        rw [real_inner_self_eq_norm_sq, hw]; norm_num
      have hsym : ⟪x, w⟫ = ⟪w, x⟫ := real_inner_comm w x
      simp only [conj_trivial, hww, hsym]
      ring
    change ‖x - (2 * ⟪w, x⟫) • w‖ = ‖x‖
    nlinarith [norm_nonneg (x - (2 * ⟪w, x⟫) • w), norm_nonneg x]

theorem OMA.solution : type_of% @OMA.S_mo_89496.main := by
  refine ⟨?_, ?_⟩
  · intro E ι _ _ _ T b a hT hTb
    let S : Submodule ℝ E := Submodule.span ℝ (b '' {i | 0 < a i})
    let K : Submodule ℝ E :=
      ⨆ lam : {lam : ℝ // 0 < lam}, LinearMap.ker (T.toLinearMap - (lam : ℝ) • LinearMap.id)
    change S.topologicalClosure = K.topologicalClosure
    apply le_antisymm
    · apply Submodule.topologicalClosure_mono
      rw [Submodule.span_le]
      rintro _ ⟨i, hi, rfl⟩
      have hmem : b i ∈ LinearMap.ker (T.toLinearMap - (a i) • LinearMap.id) := by
        rw [LinearMap.mem_ker]
        simp only [LinearMap.sub_apply, ContinuousLinearMap.coe_coe, LinearMap.smul_apply,
          LinearMap.id_apply, hTb i, sub_self]
      exact le_iSup
        (fun lam : {lam : ℝ // 0 < lam} => LinearMap.ker (T.toLinearMap - (lam : ℝ) • LinearMap.id))
        ⟨a i, hi⟩ hmem
    · apply Submodule.topologicalClosure_minimal
      · rw [iSup_le_iff]
        rintro ⟨lam, hlam⟩ x hx
        rw [LinearMap.mem_ker] at hx
        have hTx : T x = lam • x := sub_eq_zero.mp hx
        have hcoeff_zero : ∀ i : ι, ¬ (0 < a i) → b.repr x i = 0 := by
          intro i hi
          have h1 : lam * ⟪b i, x⟫ = a i * ⟪b i, x⟫ := by
            calc lam * ⟪b i, x⟫ = ⟪b i, lam • x⟫ := (inner_smul_right (b i) x lam).symm
              _ = ⟪b i, T x⟫ := by rw [hTx]
              _ = ⟪T (b i), x⟫ := (hT.isSymmetric (b i) x).symm
              _ = ⟪a i • b i, x⟫ := by rw [hTb i]
              _ = a i * ⟪b i, x⟫ := inner_smul_left (b i) x (a i)
          have hne : lam - a i ≠ 0 := by linarith
          have hmul : (lam - a i) * ⟪b i, x⟫ = 0 := by linarith
          have h0 : ⟪b i, x⟫ = 0 := (mul_eq_zero.mp hmul).resolve_left hne
          rwa [b.repr_apply_apply]
        have hsum := b.hasSum_repr x
        refine mem_closure_of_tendsto hsum (Filter.Eventually.of_forall fun s => ?_)
        refine Submodule.sum_mem S fun i _ => ?_
        by_cases hi : 0 < a i
        · exact Submodule.smul_mem S _ (Submodule.subset_span ⟨i, hi, rfl⟩)
        · rw [hcoeff_zero i hi, zero_smul]
          exact S.zero_mem
      · exact S.isClosed_topologicalClosure
  · let b : HilbertBasis ℕ ℝ ℓ²(ℕ, ℝ) := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ _)
    have hgnz : geomL2 ≠ 0 := by
      intro h0
      have h := congrArg (fun f : ℓ²(ℕ, ℝ) => f 0) h0
      simp [geomL2] at h
    have hgnorm : ‖geomL2‖ ≠ 0 := norm_ne_zero_iff.mpr hgnz
    let w : ℓ²(ℕ, ℝ) := (‖geomL2‖⁻¹) • geomL2
    have hw_norm : ‖w‖ = 1 := by
      dsimp only [w]
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hgnorm]
    let U : ℓ²(ℕ, ℝ) ≃ₗᵢ[ℝ] ℓ²(ℕ, ℝ) := householder w hw_norm
    let b' : HilbertBasis ℕ ℝ ℓ²(ℕ, ℝ) := HilbertBasis.ofRepr U
    refine ⟨ℕ, ℕ, b, b', ?_⟩
    intro heq
    have hmem : b' 0 ∈ Submodule.span ℝ (Set.range b) := by
      rw [heq]
      exact Submodule.subset_span ⟨0, rfl⟩
    have hfin : ∀ x ∈ Submodule.span ℝ (Set.range b), {n : ℕ | x n ≠ 0}.Finite := by
      intro x hx
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨k, rfl⟩
        have hsub : {n : ℕ | b k n ≠ 0} ⊆ {k} := by
          intro n hn
          have hbk : b k = lp.single (E := fun _ : ℕ => ℝ) 2 k (1 : ℝ) := by
            have := b.repr_symm_single k
            exact this.symm
          rw [hbk] at hn
          by_contra hnk
          apply hn
          change (lp.single (E := fun _ : ℕ => ℝ) 2 k (1 : ℝ)) n = 0
          rw [lp.single_apply, Pi.single_eq_of_ne hnk]
        exact (Set.finite_singleton k).subset hsub
      · simp
      · intro x y _ _ hfx hfy
        refine (hfx.union hfy).subset fun n hn => ?_
        by_contra hnot
        simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hnot
        exact hn (by simp [hnot.1, hnot.2])
      · intro c x _ hfx
        refine hfx.subset fun n hn => ?_
        intro h0
        exact hn (by simp [h0])
    have hb0_fin := hfin (b' 0) hmem
    have hb'0 : b' 0 = U (lp.single 2 0 (1 : ℝ)) := by
      have h1 := b'.repr_symm_single 0
      exact h1.symm
    have hw_pos : ∀ n : ℕ, 0 < w n := by
      intro n
      have hpos1 : 0 < ‖geomL2‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hgnz)
      have hpos2 : 0 < (1 / 2 : ℝ) ^ n := by positivity
      exact mul_pos hpos1 hpos2
    have hinf_sub : Set.Ici (1 : ℕ) ⊆ {n : ℕ | (b' 0) n ≠ 0} := by
      intro n hn
      have hn1 : 1 ≤ n := hn
      have hn0 : n ≠ 0 := by omega
      rw [hb'0]
      let e0 : ℓ²(ℕ, ℝ) := lp.single (E := fun _ : ℕ => ℝ) 2 0 (1 : ℝ)
      have hsingle : e0 n = 0 := by
        dsimp only [e0]
        rw [lp.single_apply, Pi.single_eq_of_ne hn0]
      have hinner : ⟪w, e0⟫ = w 0 := by
        dsimp only [e0]
        rw [real_inner_comm, lp.inner_single_left]
        simp
      have hval : (U e0) n = e0 n - (2 * ⟪w, e0⟫) * w n := rfl
      change (U e0) n ≠ 0
      rw [hval, hsingle, hinner, zero_sub, neg_ne_zero]
      exact mul_ne_zero (mul_ne_zero two_ne_zero (ne_of_gt (hw_pos 0))) (ne_of_gt (hw_pos n))
    have hIci_inf : (Set.Ici (1 : ℕ)).Infinite :=
      Set.infinite_of_injective_forall_mem Nat.succ_injective (fun n => Nat.succ_pos n)
    exact hIci_inf (hb0_fin.subset hinf_sub)
