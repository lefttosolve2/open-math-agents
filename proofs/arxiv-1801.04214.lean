import OMAStatements.S_arxiv_1801_04214

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1801_04214.main) := by
  intro h
  have hm : Squarefree (5:ℤ) := (Int.prime_iff_natAbs_prime.mpr (by decide)).squarefree
  have hu : IsUnit (⟨1+(2:ℤ)^2*2,(2:ℤ)^2*1⟩ : ℤ√(5:ℤ)) := by
    rw [Zsqrtd.isUnit_iff_norm_isUnit]
    norm_num [Zsqrtd.norm]
  obtain ⟨a,b,ha,_⟩ := (h 2 2 5 2 1 (by decide) (by decide) hm).mp hu
  norm_num at ha
  omega
