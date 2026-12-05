import OMAStatements.S_arxiv_2410_05598

theorem OMA.solution : type_of% @OMA.S_arxiv_2410_05598.main := by
  intro A B _ _ M unit hinj hstable
  set f := AddLocalization.addMonoidOf (⊤ : AddSubmonoid A)
  set k := AddLocalization.addMonoidOf (⊤ : AddSubmonoid B)
  intro x y hxy
  obtain ⟨a, s, rfl⟩ := f.mk'_surjective x
  obtain ⟨b, t, rfl⟩ := f.mk'_surjective y
  unfold OMA.S_arxiv_2410_05598.completionMap at hxy
  rw [AddSubmonoid.LocalizationMap.map_mk', AddSubmonoid.LocalizationMap.map_mk'] at hxy
  rw [k.mk'_eq_iff_eq', k.eq_iff_exists] at hxy
  obtain ⟨c, hc⟩ := hxy
  obtain ⟨n, hn⟩ := hstable (a + t) (b + s) ⟨c, by
    simp only [map_add]; rw [add_comm, hc, add_comm]⟩
  rw [f.mk'_eq_iff_eq', f.eq_iff_exists]
  refine ⟨⟨n • unit, AddSubmonoid.mem_top _⟩, ?_⟩
  have := hinj (by simpa [map_add, map_nsmul] using hn : M (a + t + n • unit) = M (b + s + n • unit))
  simp only
  rw [add_comm, this, add_comm]
