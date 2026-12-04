import OMAStatements.S_arxiv_2611_08796

open OMA.S_arxiv_2611_08796

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_08796.main := by
  intro n q s hs hq hq_one hq_neg_one
  let c := s⁻¹ * (q - q⁻¹)
  have hs_ne : s ≠ 0 := by
    intro h
    exact hq (by simpa [h] using hs.symm)
  have hc : c ≠ 0 := by
    refine mul_ne_zero (inv_ne_zero hs_ne) (sub_ne_zero.mpr ?_)
    intro h
    have hsq : q ^ 2 = 1 := calc
      q ^ 2 = q * q := pow_two q
      _ = q * q⁻¹ := congrArg (q * ·) h
      _ = 1 := mul_inv_cancel₀ hq
    exact (sq_ne_one_iff.mpr ⟨hq_one, hq_neg_one⟩) hsq
  let S : Subalgebra ℂ (Triangular n q s) :=
    Algebra.adjoin ℂ {a | ∃ (i j : Fin n) (h : i < j),
      i.val + 1 = j.val ∧ a = entry q s i j h}
  have adjacent (i j : Fin n) (h : i < j) (hgap : i.val + 1 = j.val) :
      entry q s i j h ∈ S :=
    Algebra.subset_adjoin ⟨i, j, h, hgap, rfl⟩
  have entries (i j : Fin n) (hij : i < j) : entry q s i j hij ∈ S := by
    generalize hd : j.val - i.val = d
    induction d using Nat.strong_induction_on generalizing i j with
    | h d ih =>
      by_cases hgap : i.val + 1 = j.val
      · exact adjacent i j hij hgap
      have hij_val : i.val < j.val := hij
      let k : Fin n := ⟨i.val + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hij_val) j.isLt⟩
      have hik : i < k := Nat.lt_succ_self _
      have hkj : k < j := by
        change i.val + 1 < j.val
        omega
      have hsmall : j.val - k.val < d := by
        change j.val - (i.val + 1) < d
        omega
      have hik_mem := adjacent i k hik rfl
      have hkj_mem := ih _ hsmall k j hkj rfl
      have hchain : entry q s i k hik * entry q s k j hkj =
          q⁻¹ • (entry q s k j hkj * entry q s i k hik) + c • entry q s i j hij := by
        simpa only [map_mul, map_add, map_smul] using
          RingQuot.mkAlgHom_rel ℂ (Relations.chain (n := n) (q := q) (s := s) i k j hik hkj)
      have hdiff := S.sub_mem (S.mul_mem hik_mem hkj_mem)
        (S.smul_mem (S.mul_mem hkj_mem hik_mem) q⁻¹)
      rw [hchain, add_sub_cancel_left] at hdiff
      simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using S.smul_mem hdiff c⁻¹
  let f := RingQuot.mkAlgHom ℂ (Relations n q s)
  have hcomap : (⊤ : Subalgebra ℂ (FreeAlgebra ℂ (Entry n))) ≤ S.comap f := by
    rw [← FreeAlgebra.adjoin_range_ι]
    apply Algebra.adjoin_le
    rintro _ ⟨⟨⟨i, j⟩, hij⟩, rfl⟩
    exact entries i j hij
  change S = ⊤
  apply top_unique
  intro a _
  obtain ⟨x, rfl⟩ := RingQuot.mkAlgHom_surjective ℂ (Relations n q s) a
  exact hcomap (Algebra.mem_top (x := x))

