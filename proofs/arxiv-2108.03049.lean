import OMAStatements.S_arxiv_2108_03049

open Module in
theorem OMA.solution : type_of% @OMA.S_arxiv_2108_03049.main := by
  intro F _ m G _ b
  classical
  obtain ⟨k, snf⟩ := G.smithNormalForm b
  have hkm : k ≤ m := by
    have := Fintype.card_le_of_embedding snf.f
    simpa using this
  -- a permutation carrying the first k indices onto the range of snf.f
  let c : Fin k ↪ Fin m := Fin.castLEEmb hkm
  let e0 : {x // x ∈ Set.range c} ≃ {x // x ∈ Set.range snf.f} :=
    (Equiv.ofInjective c c.injective).symm.trans (Equiv.ofInjective snf.f snf.f.injective)
  let σ : Equiv.Perm (Fin m) := e0.extendSubtype
  have hσ : ∀ i, σ (Fin.castLE hkm i) = snf.f i := by
    intro i
    have h := Equiv.extendSubtype_apply_of_mem e0 (c i) ⟨i, rfl⟩
    have h2 : (e0 ⟨c i, ⟨i, rfl⟩⟩ : Fin m) = snf.f i := by
      simp only [e0, Equiv.trans_apply]
      have : (Equiv.ofInjective c c.injective).symm ⟨c i, ⟨i, rfl⟩⟩ = i :=
        (Equiv.ofInjective c c.injective).symm_apply_eq.2 rfl
      rw [this]
      rfl
    rw [← h2, ← h]
    rfl
  have ha : ∀ i, snf.a i ≠ 0 := by
    intro i h0
    apply snf.bN.ne_zero i
    apply Subtype.ext
    rw [snf.snf i, h0, zero_smul]
    rfl
  let u : Fin k → ℤˣ := fun i => if 0 ≤ snf.a i then 1 else -1
  have hu : ∀ i, snf.a i = ((snf.a i).natAbs : ℤ) * (u i : ℤ) := by
    intro i
    simp only [u]
    split_ifs with h
    · simp [abs_of_nonneg h]
    · push Not at h
      simp [abs_of_neg h]
  let ε : Fin m → ℤˣ := fun j => if h : j.val < k then u ⟨j.val, h⟩ else 1
  let e := (snf.bM.reindex σ.symm).unitsSMul ε
  refine ⟨k, hkm, e, snf.bN, fun i => (snf.a i).natAbs, fun i => Int.natAbs_pos.2 (ha i), ?_⟩
  intro i
  have hε : ε (Fin.castLE hkm i) = u i := by
    simp only [ε, Fin.coe_castLE, dif_pos i.isLt]
  rw [snf.snf i, Basis.unitsSMul_apply, Basis.reindex_apply, Equiv.symm_symm, hσ, hε,
    Units.smul_def, smul_smul, ← hu]
