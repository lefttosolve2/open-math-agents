import OMAStatements.S_arxiv_2611_08796

open OMA.S_arxiv_2611_08796

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_08796.main := by
  intro n q s hs hq hq₁ hqneg
  let c := s⁻¹ * (q - q⁻¹)
  have hs₀ : s ≠ 0 := by intro h; subst s; simp at hs; exact hq hs.symm
  have hq' : q - q⁻¹ ≠ 0 := by
    intro h
    have he : q^2 = 1 := by
      have h' := sub_eq_zero.mp h
      linear_combination q * h' + (mul_inv_cancel₀ hq)
    have h₀ : (q-1)*(q+1) = 0 := by linear_combination he
    exact (mul_eq_zero.mp h₀).elim (fun h => hq₁ (sub_eq_zero.mp h))
      (fun h => hqneg (eq_neg_of_add_eq_zero_left h))
  have hc : c ≠ 0 := mul_ne_zero (inv_ne_zero hs₀) hq'
  let S := Algebra.adjoin ℂ {a : Triangular n q s |
      ∃ (i j : Fin n) (h : i < j), i.val + 1 = j.val ∧ a = entry q s i j h}
  let π := RingQuot.mkAlgHom ℂ (Relations n q s)
  have hgen (N : ℕ) :
      ∀ (i j : Fin n) (h : i < j), j.val = N → entry q s i j h ∈ S := by
    induction N using Nat.strong_induction_on with
    | h N ih =>
      intro i j hij hj
      by_cases hstep : i.val + 1 = j.val
      · exact Algebra.subset_adjoin ⟨i,j,hij,hstep,rfl⟩
      · let k : Fin n := ⟨j.val - 1, by have hk := j.isLt; omega⟩
        have hik : i < k := by change i.val < j.val-1; omega
        have hkj : k < j := by change j.val-1 < j.val; omega
        have hik' := ih k.val (show k.val < N from hj ▸ hkj) i k hik rfl
        have hkj' : entry q s k j hkj ∈ S :=
          Algebra.subset_adjoin ⟨k,j,hkj,by change j.val-1+1=j.val; omega,rfl⟩
        have he := RingQuot.mkAlgHom_rel ℂ (Relations.chain (q := q) (s := s) i k j hik hkj)
        rw [map_mul, map_add, map_smul, map_mul, map_smul] at he
        have he' : entry q s i k hik * entry q s k j hkj =
            q⁻¹ • (entry q s k j hkj * entry q s i k hik) + c • entry q s i j hij := he
        have hm : c • entry q s i j hij ∈ S := by
          rw [← sub_eq_iff_eq_add'.mpr he']
          exact S.sub_mem (S.mul_mem hik' hkj') (S.smul_mem (S.mul_mem hkj' hik') _)
        have hp := S.smul_mem hm c⁻¹
        rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at hp
  apply top_unique
  intro z hz
  clear hz
  change z ∈ S
  obtain ⟨w, rfl⟩ := RingQuot.mkAlgHom_surjective ℂ (Relations n q s) z
  induction w using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes]
    exact S.algebraMap_mem r
  | grade1 t =>
    exact hgen t.val.2.val t.val.1 t.val.2 t.property rfl
  | mul a b ha hb =>
    rw [map_mul]
    exact S.mul_mem ha hb
  | add a b ha hb =>
    rw [map_add]
    exact S.add_mem ha hb
