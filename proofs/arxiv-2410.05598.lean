import OMAStatements.S_arxiv_2410_05598

open OMA.S_arxiv_2410_05598 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2410_05598.main := by
  intro A B _ _ M unit hinj hstable
  intro x y hxy
  induction x using AddLocalization.induction_on with
  | H p =>
  induction y using AddLocalization.induction_on with
  | H q =>
  obtain ⟨a, s⟩ := p
  obtain ⟨b, t⟩ := q
  simp only [completionMap, AddLocalization.mk_eq_addMonoidOf_mk',
    AddSubmonoid.LocalizationMap.map_mk'] at hxy
  rw [AddSubmonoid.LocalizationMap.mk'_eq_iff_eq, AddSubmonoid.LocalizationMap.eq_iff_exists] at hxy
  obtain ⟨c, hc⟩ := hxy
  rw [AddLocalization.mk_eq_mk_iff, AddLocalization.r_iff_exists]
  simp only at hc ⊢
  obtain ⟨n, hn⟩ := hstable ((t : A) + a) ((s : A) + b) ⟨(c : B), by
    rw [map_add, map_add, add_comm _ (c : B), hc, add_comm]⟩
  have key : (t : A) + a + n • unit = (s : A) + b + n • unit := by
    apply hinj
    simpa only [map_add, map_nsmul] using hn
  refine ⟨⟨n • unit, trivial⟩, ?_⟩
  simp only
  rw [add_comm, key, add_comm]
