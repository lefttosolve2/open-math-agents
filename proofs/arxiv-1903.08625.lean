import OMAStatements.S_arxiv_1903_08625

open OMA.S_arxiv_1903_08625 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1903_08625.main := by
  constructor
  · intro x
    refine ⟨2, 1, Part.some, by decide, by decide, Partrec.some, ?_⟩
    intro q h
    exact ⟨q, by simp, h, by push_cast; rw [pow_one]; linarith⟩
  · rintro x y z ⟨d,k,f,hd,hk,hf,H⟩ ⟨e,l,g,he,hl,hg,G⟩
    refine ⟨d^l*e,k*l, fun q => (g q).bind f, by positivity, by positivity,
      hg.bind (hf.comp Computable.snd), ?_⟩
    intro q hq
    obtain ⟨v,hv,hy,hv'⟩ := G q hq
    obtain ⟨u,hu,hx,hu'⟩ := H v hy
    refine ⟨u, Part.mem_bind_iff.mpr ⟨v,hv,hu⟩, hx, ?_⟩
    have h1 := pow_lt_pow_left₀ hu' (pow_nonneg (sub_nonneg.mpr hx.le) k) hl.ne'
    rw [mul_pow] at h1
    rw [pow_mul]
    push_cast
    calc
      _ < _ := h1
      _ < (d:ℝ)^l * ((e:ℝ)*((z:ℝ)-value q)) :=
        mul_lt_mul_of_pos_left hv' (by positivity)
      _ = _ := by ring
