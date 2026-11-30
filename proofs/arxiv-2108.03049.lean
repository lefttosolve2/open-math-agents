import OMAStatements.S_arxiv_2108_03049

open Module

theorem OMA.solution : type_of% @OMA.S_arxiv_2108_03049.main := by
  intro F _ m G _ b
  obtain ⟨k, s⟩ := G.smithNormalForm b
  have hkm : k ≤ m := by
    simpa using Fintype.card_le_of_injective s.f s.f.injective
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair s.f (Fin.castLEEmb hkm)
    s.f.injective (Fin.castLEEmb hkm).injective
  let u (i : Fin k) : ℤˣ := if 0 ≤ s.a i then 1 else -1
  have hu (i : Fin k) : (u i : ℤ) * s.a i = (s.a i).natAbs := by
    by_cases hi : 0 ≤ s.a i
    · simp [u, hi, abs_of_nonneg hi]
    · simp [u, hi, abs_of_neg (lt_of_not_ge hi)]
  refine ⟨k, hkm, s.bM.reindex σ, s.bN.unitsSMul u, fun i => (s.a i).natAbs, ?_, ?_⟩
  · intro i
    apply Nat.pos_of_ne_zero
    intro hi
    have ha : s.a i = 0 := Int.natAbs_eq_zero.mp hi
    have hz : (s.bN i : F) = 0 := by rw [s.snf, ha, zero_smul]
    exact s.bN.linearIndependent.ne_zero i (Subtype.ext hz)
  · intro i
    have hidx : σ.symm (Fin.castLE hkm i) = s.f i := by
      apply σ.injective
      simpa using (hσ i).symm
    rw [Basis.reindex_apply, hidx, Basis.unitsSMul_apply]
    change (u i : ℤ) • (s.bN i : F) = _
    rw [s.snf, smul_smul, hu]
