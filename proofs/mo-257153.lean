import OMAStatements.S_mo_257153

-- Problem: Inductive generation of non-spatial locales
-- Upstream: formal-conjectures statements/mo-257153.lean:0 (declaration OMA.S_mo_257153.main)
-- Credit: @LocalSymmetry (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_mo_257153

private lemma cover_iff_dense (s : BinString) (U : Set BinString) :
    Cover s U ↔ DenseCover s U := by
  constructor
  · intro h
    induction h with
    | @mem s U hs =>
      intro t hst
      exact ⟨t, List.prefix_refl t, s, hs, hst⟩
    | @down s t U hst _ ih =>
      intro r htr
      exact ih r (hst.trans htr)
    | @ax s U f _ ih =>
      intro t hst
      obtain ⟨w, hfw, u, hu, huw⟩ := ih t hst (f.val t) (List.prefix_refl (f.val t))
      exact ⟨w, (f.property t hst).trans hfw, u, hu, huw⟩
  · intro h
    classical
    let f : BinString → BinString := fun t =>
      if ht : s <+: t then (h t ht).choose else t
    have hf : ∀ t, s <+: t → t <+: f t := by
      intro t ht
      simp only [f, dif_pos ht]
      exact (h t ht).choose_spec.1
    refine Cover.ax ⟨f, hf⟩ ?_
    intro t ht
    obtain ⟨u, hu, huf⟩ := (h t ht).choose_spec.2
    have huf' : u <+: f t := by
      simpa only [f, dif_pos ht] using huf
    exact Cover.down huf' (Cover.mem hu)

private lemma cover_trans (s : BinString) (U V : Set BinString)
    (hU : Cover s U) (hUV : ∀ u ∈ U, Cover u V) : Cover s V := by
  induction hU with
  | mem hs => exact hUV _ hs
  | down hst _ ih => exact Cover.down hst (ih hUV)
  | ax f _ ih => exact Cover.ax f (fun t ht => ih t ht hUV)

private lemma cover_loc (s t : BinString) (U : Set BinString)
    (hts : t <+: s) (htU : Cover t U) :
    Cover s {w | ∃ u ∈ U, s <+: w ∧ u <+: w} := by
  rw [cover_iff_dense] at htU ⊢
  intro r hsr
  obtain ⟨w, hrw, u, hu, huw⟩ := htU r (hts.trans hsr)
  exact ⟨w, hrw, w, ⟨u, hu, hsr.trans hrw, huw⟩, List.prefix_refl w⟩

private lemma sat_empty : Saturated (∅ : Set BinString) := by
  intro s hs
  rw [cover_iff_dense] at hs
  obtain ⟨_, _, u, hu, _⟩ := hs s (List.prefix_refl s)
  exact False.elim hu

private lemma no_point : ¬ ∃ P, IsPoint P := by
  rintro ⟨P, hnil, hdir, hcov⟩
  have hdense : DenseCover [] {u | u ∉ P} := by
    intro t _
    by_cases hf : t ++ [false] ∈ P
    · refine ⟨t ++ [true], List.prefix_append t [true], t ++ [true], ?_, List.prefix_refl _⟩
      intro ht
      obtain ⟨w, _, h1, h2⟩ := hdir (t ++ [false]) (t ++ [true]) hf ht
      rcases h1 with ⟨l1, hl1⟩
      rcases h2 with ⟨l2, hl2⟩
      have heq : (t ++ [false]) ++ l1 = (t ++ [true]) ++ l2 := hl1.trans hl2.symm
      simp [List.append_assoc] at heq
    · exact ⟨t ++ [false], List.prefix_append t [false], t ++ [false], hf, List.prefix_refl _⟩
  have hc : Cover [] {u | u ∉ P} := (cover_iff_dense [] {u | u ∉ P}).2 hdense
  obtain ⟨u, huP, huNP⟩ := hcov [] {u | u ∉ P} hnil hc
  exact huNP huP

theorem OMA.solution : type_of% @OMA.S_mo_257153.main := by
  refine ⟨cover_iff_dense, cover_trans, cover_loc, sat_empty, fun _ _ => trivial, no_point⟩
