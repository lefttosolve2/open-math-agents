import OMAStatements.S_mo_304145

open OMA.S_mo_304145 MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_304145.main := by
  intro s hs hs1
  have h1 : ¬ MemLp (fun _ : ℝ => (1 : ℝ)) 2 volume := by
    rw [memLp_const_iff (by norm_num) (by norm_num)]
    simp [Real.volume_univ]
  have h2 : ¬ MemLp (fun _ : ℝ => (2 : ℝ)) 2 volume := by
    rw [memLp_const_iff (by norm_num) (by norm_num)]
    simp [Real.volume_univ]
  have hz : ∀ c x, fracConst c s x = 0 := by
    intro c x
    simp [fracConst, show 2*c-c-c = 0 by ring]
  simp [h1, h2, hz]