import OMAStatements.S_arxiv_2205_09213

open Set Matrix OMA.S_arxiv_2205_09213

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2205_09213.main) := by
  intro h
  let B : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hB : B.IsSymm := by simp [B,IsSymm]
  have hs : IsGreatest ((fun μ : ℝ => |μ|) '' spectrum ℝ B) 1 := by
    have he : spectrum ℝ B = {1} := spectrum.one_eq
    rw [he, image_singleton]
    norm_num
  have hb : IsGreatest (insert 0 {x : ℝ | ∃ i j, i ≠ j ∧ B i j=x}) 0 := by
    refine ⟨mem_insert _ _,?_⟩
    intro x hx
    rcases hx with hx|⟨i,j,hij,rfl⟩
    · exact le_of_eq hx
    · simp [B,Matrix.one_apply_ne hij]
  have hzero : Bplus 2 1 0 - B = 0 := by simp [Bplus,B]
  have hd := (h 2 B 1 0 hB hs (by norm_num) hb).2.1
  rw [hzero] at hd
  have hp := hd.dotProduct_mulVec_pos (x := fun _ => 1) (by
    intro he
    have hz := congrFun he (0 : Fin 2)
    norm_num at hz)
  simp at hp
