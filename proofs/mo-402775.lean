import OMAStatements.S_mo_402775

open OMA.S_mo_402775

theorem OMA.solution : type_of% @OMA.S_mo_402775.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro G M _ _ S
    have hp : preserves S (setStabilizer S : Subgroup G) := by
      intro g hg x hx
      exact (hg x).mpr hx
    have hmax (H : Subgroup G) (hH : preserves S H) : H ≤ setStabilizer S := by
      intro g hg x
      constructor
      · intro hx
        simpa [smul_smul] using hH g⁻¹ (H.inv_mem hg) (g • x) hx
      · exact hH g hg x
    refine ⟨hp, hmax, ?_⟩
    constructor
    · rintro ⟨H, hH, hc⟩ x hx y hy
      obtain ⟨g, hg, he⟩ := hc x hx y hy
      exact ⟨g, hmax H hH hg, he⟩
    · intro h
      exact ⟨_, hp, h⟩
  · intro G M N _ _ _ h f hf b
    let H : Subgroup G := MulAction.stabilizer G b
    refine ⟨H, ?_, ?_⟩
    · intro g hg x hx
      change g • b = b at hg
      change f x = b at hx
      change f (g • x) = b
      rw [hf, hx, hg]
    · intro x hx y hy
      change f x = b at hx
      change f y = b at hy
      obtain ⟨g, hg⟩ := h x y
      refine ⟨g, ?_, hg⟩
      change g • b = b
      calc
        g • b = g • f x := congrArg (fun z => g • z) hx.symm
        _ = f (g • x) := (hf g x).symm
        _ = b := hg.symm ▸ hy
  · rintro ⟨H, hp, hc⟩
    obtain ⟨g, hg, he⟩ := hc (1/4) (by norm_num) (3/4) (by norm_num)
    have hbad := (hp g hg (3/4) (by norm_num)).2
    linarith
