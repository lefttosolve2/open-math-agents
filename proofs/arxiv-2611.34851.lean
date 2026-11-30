import OMAStatements.S_arxiv_2611_34851

open OMA.S_arxiv_2611_34851

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_34851.main := by
  intro M _ r
  have leftToRight : LeftCancels M → RightCancels M := by
    intro h a x y hxy
    apply (r.bijective a).1
    apply h a
    calc
      a * r.act x a = x * a := (r.move x a).symm
      _ = y * a := hxy
      _ = a * r.act y a := r.move y a
  have rightToLeft : RightCancels M → LeftCancels M := by
    intro h a x y hxy
    obtain ⟨u, hu⟩ := (r.bijective a).2 x
    obtain ⟨v, hv⟩ := (r.bijective a).2 y
    change r.act u a = x at hu
    change r.act v a = y at hv
    have huv : u = v := h a u v (calc
      u * a = a * x := by rw [r.move, hu]
      _ = a * y := hxy
      _ = v * a := by rw [r.move v a, hv])
    exact hu.symm.trans (huv ▸ hv)
  refine ⟨⟨leftToRight, rightToLeft⟩, ?_⟩
  intro h x
  have left : LeftCancels M := h.elim id rightToLeft
  exact (left x x (r.act x x) (r.move x x)).symm