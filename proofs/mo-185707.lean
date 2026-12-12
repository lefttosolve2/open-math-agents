import OMAStatements.S_mo_185707
import Mathlib

-- Problem: mo-185707
-- Upstream: https://mathoverflow.net/questions/185707
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_185707.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R V W _ _ _ pair nd ε m1 m2 m3 d1 d2 d3 h1 h2 h3
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · intro h x
      apply nd
      intro w
      simpa only [h1] using h w x
    · intro h w x
      simp only [h1, h, map_zero]
    · intro h x y
      apply nd
      intro w
      simpa only [h2, h1, map_sub] using h w x y
    · intro h w x y
      simpa only [h2, h1, map_sub, map_zero] using congrArg (pair w) (h x y)
    · intro h x y z
      apply nd
      intro w
      simpa only [h3, h2, h1, map_add, map_sub] using h w x y z
    · intro h w x y z
      simpa only [h3, h2, h1, map_add, map_sub, map_zero] using
        congrArg (pair w) (h x y z)
  · intro R V _ _ _ v a b c ha hb hb' hc hc' hc''
    simp [ha, hb, hb', hc, hc', hc'', map_sub, map_add, map_smul]
  · intro R V _ _ ε m1 m2 m3 h1 h2 h3
    simp [h1, h2, h3]
  · intro V _ ε d m f _ hd he hm
    dsimp
    refine ⟨?_, ?_, ?_⟩ <;> intro x y <;> (try simp [hd, he, hm]) <;> abel
