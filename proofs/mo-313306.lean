import OMAStatements.S_mo_313306

open OMA.S_mo_313306

theorem OMA.solution : type_of% @OMA.S_mo_313306.main := by
  let fst := LinearMap.fst ℚ ℚ ℚ
  let snd := LinearMap.snd ℚ ℚ ℚ
  let d : Plane →ₗ[ℚ] Plane := (fst + snd).prod (fst - snd)
  have d_apply (x y : ℚ) : d (x, y) = (x + y, x - y) := rfl
  have hd : LinearMap.range d = ⊤ := LinearMap.range_eq_top.mpr (by
    rintro ⟨x,y⟩
    refine ⟨((x+y)/2, (x-y)/2), ?_⟩
    rw [d_apply]
    exact Prod.ext (by ring) (by ring))
  have ha : 0 < Module.finrank ℚ axis := by
    let v : axis := ⟨(1,0), rfl⟩
    have hv : v ≠ 0 := by
      intro h
      have he := congrArg (fun w : axis => w.val.1) h
      norm_num [v] at he
    haveI : Nontrivial axis := ⟨⟨v, 0, hv⟩⟩
    exact Module.finrank_pos
  refine ⟨d, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [d_apply]
  · norm_num [d_apply]
  · norm_num [d_apply]
  · norm_num [d_apply]
  · rw [hd, top_inf_eq]
    exact ha
  · rw [hd]
    have h := (⊤ : Submodule ℚ Plane).finrank_quotient_add_finrank
    rw [finrank_top] at h
    omega
