import OMAStatements.S_arxiv_2509_03544

-- Problem: D5 conjugation-quandle colorings of H#H (arXiv 2509.03544, Theorem thm:main)
-- Credit: @yhay81
-- The relations say x1 and x4 commute with x3 and x2 = x3, so the colorings are the triples
-- (x1, x3, x4) with x1, x4 in the centralizer of x3: 10^2 + 4 * 5^2 + 5 * 2^2 = 220, not 160.

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2509_03544.main) := by
  intro h
  have h220 : ((Finset.univ : Finset (DihedralGroup 5 × DihedralGroup 5 × DihedralGroup 5 ×
        DihedralGroup 5)).filter
      (fun x : DihedralGroup 5 × DihedralGroup 5 × DihedralGroup 5 × DihedralGroup 5 =>
        x.2.1 = x.1⁻¹ * x.2.2.1 * x.1 ∧ x.2.2.1 = x.2.2.2⁻¹ * x.2.1 * x.2.2.2 ∧
        x.1 = x.2.2.1⁻¹ * x.1 * x.2.2.1 ∧ x.2.2.2 = x.2.2.1⁻¹ * x.2.2.2 * x.2.2.1)).card = 220 := by
    decide +kernel
  rw [h220] at h
  norm_num at h
