import OMAStatements.S_mo_449289

private lemma check1 :
    ∀ n ∈ Finset.Icc 1 7, OMA.S_mo_449289.g n < OMA.S_mo_449289.g (n + 1) := by
  decide

private lemma check2 :
    ∀ n ∈ Finset.Icc 1 8,
      OMA.S_mo_449289.f n + 1 < OMA.S_mo_449289.g n ∧
      OMA.S_mo_449289.g n + 1 < OMA.S_mo_449289.f (OMA.S_mo_449289.f n) ∧
      OMA.S_mo_449289.g n ≠ n := by
  decide

private lemma check3 :
    ∀ n ∈ Finset.Icc 1 3,
      OMA.S_mo_449289.f (OMA.S_mo_449289.g n) = OMA.S_mo_449289.g (OMA.S_mo_449289.f n) := by
  decide

theorem OMA.solution : type_of% @OMA.S_mo_449289.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn1 hn7
    exact check1 n (Finset.mem_Icc.mpr ⟨hn1, hn7⟩)
  · intro n hn1 hn8
    exact check2 n (Finset.mem_Icc.mpr ⟨hn1, hn8⟩)
  · intro n hn1 hfn8
    have hn3 : n ≤ 3 := by
      by_contra h
      have hn4 : 4 ≤ n := by omega
      have hnum : 24 ≤ n ^ 2 + n + 4 := by nlinarith
      have hdiv : 12 ≤ (n ^ 2 + n + 4) / 2 := (Nat.le_div_iff_mul_le (by norm_num)).mpr (by omega)
      change (n ^ 2 + n + 4) / 2 ≤ 8 at hfn8
      omega
    exact check3 n (Finset.mem_Icc.mpr ⟨hn1, hn3⟩)
