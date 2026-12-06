import OMAStatements.S_arxiv_2602_04034

open OMA.S_arxiv_2602_04034

theorem OMA.solution : type_of% @OMA.S_arxiv_2602_04034.main := by
  intro A R B _ _ _ _ ops k hR n
  obtain ⟨t, c, g, hg, hsum⟩ := hR n
  refine ⟨t, c, g, hg, fun f x => ?_⟩
  classical
  have hf_expand : ∀ z : Fin n → A,
      f z = ∑ y : Fin n → A, (if z = y then (1 : R) else 0) • f y := by
    intro z
    simp
  calc
    ∑ i : Fin t, c i • f (g i x)
        = ∑ i : Fin t, c i • ∑ y : Fin n → A, (if g i x = y then (1 : R) else 0) • f y := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hf_expand (g i x)]
    _ = ∑ i : Fin t, ∑ y : Fin n → A, (c i * (if g i x = y then (1 : R) else 0)) • f y := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [mul_smul]
    _ = ∑ y : Fin n → A, (∑ i : Fin t, c i * (if g i x = y then (1 : R) else 0)) • f y := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_smul]
    _ = ∑ y : Fin n → A, (if x = y then (1 : R) else 0) • f y := by
          refine Finset.sum_congr rfl fun y _ => ?_
          have hy := hsum (fun z => if z = y then (1 : R) else 0) x
          simp only [smul_eq_mul] at hy
          rw [hy]
    _ = f x := (hf_expand x).symm
