import OMAStatements.S_mo_86614

-- Credit: @nijv (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_86614.main := by
  intro m n A
  constructor
  · rintro ⟨x, hx, hAx⟩ y hy hAy
    have hsum_le : ∑ i, y i * A.mulVec x i ≤ 0 := by
      have heq : ∑ i, y i * A.mulVec x i = ∑ j, A.transpose.mulVec y j * x j := by
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        ring
      rw [heq]
      exact Finset.sum_nonpos fun j _ => mul_nonpos_of_nonpos_of_nonneg (hAy j) (hx j).le
    have hsum_nonneg : 0 ≤ ∑ i, y i * A.mulVec x i :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hy i) (hAx i).le
    have hsum_zero : ∑ i, y i * A.mulVec x i = 0 := le_antisymm hsum_le hsum_nonneg
    have hterm : ∀ i ∈ Finset.univ, y i * A.mulVec x i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (hy i) (hAx i).le).mp hsum_zero
    ext i
    exact (mul_eq_zero.mp (hterm i (Finset.mem_univ i))).resolve_right (hAx i).ne'
  · intro hy
    let K : Set ((Fin m → ℝ) × (Fin n → ℝ)) :=
      {p | (∀ i, 0 ≤ p.1 i) ∧ (∀ j, 0 ≤ p.2 j) ∧ (∑ i, p.1 i) + (∑ j, p.2 j) = 1}
    have hK_closed : IsClosed K := by
      have hK_eq : K = (⋂ i, {p : (Fin m → ℝ) × (Fin n → ℝ) | 0 ≤ p.1 i}) ∩
          (⋂ j, {p : (Fin m → ℝ) × (Fin n → ℝ) | 0 ≤ p.2 j}) ∩
          {p : (Fin m → ℝ) × (Fin n → ℝ) | (∑ i, p.1 i) + (∑ j, p.2 j) = 1} := by
        ext p
        simp [K, and_assoc]
      rw [hK_eq]
      refine ((isClosed_iInter fun i => isClosed_le continuous_const
        ((continuous_apply i).comp
          (continuous_fst : Continuous fun p : (Fin m → ℝ) × (Fin n → ℝ) => p.1))).inter
        (isClosed_iInter fun j => isClosed_le continuous_const
          ((continuous_apply j).comp
            (continuous_snd : Continuous fun p : (Fin m → ℝ) × (Fin n → ℝ) => p.2)))).inter ?_
      exact isClosed_eq
        ((continuous_finset_sum _ fun i _ => (continuous_apply i).comp
            (continuous_fst : Continuous fun p : (Fin m → ℝ) × (Fin n → ℝ) => p.1)).add
          (continuous_finset_sum _ fun j _ => (continuous_apply j).comp
            (continuous_snd : Continuous fun p : (Fin m → ℝ) × (Fin n → ℝ) => p.2)))
        continuous_const
    have hK_comp : IsCompact K := by
      let B : Set ((Fin m → ℝ) × (Fin n → ℝ)) :=
        (Set.univ.pi fun _ : Fin m => Set.Icc (0 : ℝ) 1) ×ˢ
        (Set.univ.pi fun _ : Fin n => Set.Icc (0 : ℝ) 1)
      have hB_comp : IsCompact B :=
        (isCompact_univ_pi fun _ => isCompact_Icc).prod (isCompact_univ_pi fun _ => isCompact_Icc)
      refine hB_comp.of_isClosed_subset hK_closed fun p hp => ?_
      refine ⟨fun i _ => ⟨hp.1 i, ?_⟩, fun j _ => ⟨hp.2.1 j, ?_⟩⟩
      · have h1 : p.1 i ≤ ∑ i', p.1 i' :=
          Finset.single_le_sum (fun i' _ => hp.1 i') (Finset.mem_univ i)
        have h2 : 0 ≤ ∑ j, p.2 j := Finset.sum_nonneg fun j _ => hp.2.1 j
        linarith [hp.2.2]
      · have h1 : p.2 j ≤ ∑ j', p.2 j' :=
          Finset.single_le_sum (fun j' _ => hp.2.1 j') (Finset.mem_univ j)
        have h2 : 0 ≤ ∑ i, p.1 i := Finset.sum_nonneg fun i _ => hp.1 i
        linarith [hp.2.2]
    have hK_conv : Convex ℝ K := by
      intro p hp q hq a b ha hb hab
      refine ⟨fun i => add_nonneg (mul_nonneg ha (hp.1 i)) (mul_nonneg hb (hq.1 i)),
        fun j => add_nonneg (mul_nonneg ha (hp.2.1 j)) (mul_nonneg hb (hq.2.1 j)), ?_⟩
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      calc a * ∑ i, p.1 i + b * ∑ i, q.1 i + (a * ∑ j, p.2 j + b * ∑ j, q.2 j)
          = a * ((∑ i, p.1 i) + ∑ j, p.2 j) + b * ((∑ i, q.1 i) + ∑ j, q.2 j) := by ring
        _ = a * 1 + b * 1 := by rw [hp.2.2, hq.2.2]
        _ = 1 := by linarith
    let L : ((Fin m → ℝ) × (Fin n → ℝ)) →ₗ[ℝ] (Fin n → ℝ) :=
      { toFun := fun p => A.transpose.mulVec p.1 + p.2
        map_add' := fun p q => by
          ext j
          simp [Matrix.mulVec_add, add_add_add_comm]
        map_smul' := fun c p => by
          ext j
          simp [Matrix.mulVec_smul]
          ring }
    let S : Set (Fin n → ℝ) := L '' K
    have hS_closed : IsClosed S := (hK_comp.image L.continuous_of_finiteDimensional).isClosed
    have hS_conv : Convex ℝ S := hK_conv.linear_image L
    have h0_not_mem : (0 : Fin n → ℝ) ∉ S := by
      rintro ⟨⟨y, z⟩, ⟨hy0, hz0, hsum1⟩, hL0⟩
      have hAy : ∀ j, A.transpose.mulVec y j ≤ 0 := fun j => by
        have h0j : A.transpose.mulVec y j + z j = 0 := congr_fun hL0 j
        linarith [hz0 j]
      have hy_zero : y = 0 := hy y hy0 hAy
      have hz_zero : z = 0 := by
        simpa [L, hy_zero, Matrix.mulVec_zero] using hL0
      simp [hy_zero, hz_zero] at hsum1
    obtain ⟨f, u, hf0, hfu⟩ := geometric_hahn_banach_point_closed hS_conv hS_closed h0_not_mem
    have hf_pos : ∀ w ∈ S, 0 < f w := fun w hw => by
      have hu : 0 < u := by simpa using hf0
      exact hu.trans (hfu w hw)
    let x : Fin n → ℝ := fun j => f (Pi.single j 1)
    have hf_eval : ∀ w : Fin n → ℝ, f w = ∑ j, w j * x j := fun w => by
      have hw : w = ∑ j, w j • Pi.single j (1 : ℝ) := by
        ext k
        simp [Pi.single_apply]
      conv_lhs => rw [hw]
      simp [map_sum, map_smul, smul_eq_mul, x]
    refine ⟨x, fun j => ?_, fun i => ?_⟩
    · have hpK : ((0 : Fin m → ℝ), Pi.single j (1 : ℝ)) ∈ K := by
        refine ⟨fun _ => le_refl 0, fun j' => ?_, ?_⟩
        · simp only [Pi.single_apply]
          split_ifs <;> norm_num
        · simp [Pi.single_apply]
      have hmem : Pi.single j (1 : ℝ) ∈ S := by
        refine ⟨((0 : Fin m → ℝ), Pi.single j 1), hpK, ?_⟩
        simp [L, Matrix.mulVec_zero]
      exact hf_pos _ hmem
    · have hpK : (Pi.single i (1 : ℝ), (0 : Fin n → ℝ)) ∈ K := by
        refine ⟨fun i' => ?_, fun _ => le_refl 0, ?_⟩
        · simp only [Pi.single_apply]
          split_ifs <;> norm_num
        · simp [Pi.single_apply]
      have hmem : A.transpose.mulVec (Pi.single i 1) ∈ S := by
        refine ⟨(Pi.single i 1, (0 : Fin n → ℝ)), hpK, ?_⟩
        simp [L]
      have hpos := hf_pos _ hmem
      rw [hf_eval] at hpos
      have heq : ∑ j, A.transpose.mulVec (Pi.single i 1) j * x j = A.mulVec x i := by
        simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.single_apply]
      rwa [heq] at hpos
