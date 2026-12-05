import OMAStatements.S_mo_257153

namespace OMA.P_mo_257153

open OMA.S_mo_257153

private lemma cover_iff_dense (s : BinString) (U : Set BinString) :
    Cover s U ↔ DenseCover s U := by
  constructor
  · intro h
    induction h with
    | mem hu =>
      intro t hst
      exact ⟨t, List.prefix_refl t, _, hu, hst⟩
    | down hst _ ih =>
      intro r htr
      exact ih r (hst.trans htr)
    | ax f _ ih =>
      intro t hst
      obtain ⟨w, hftw, u, hu, huw⟩ := ih t hst (f.val t) (List.prefix_refl _)
      exact ⟨w, (f.property t hst).trans hftw, u, hu, huw⟩
  · intro hd
    have hchoose : ∀ t : BinString,
        ∃ w : BinString, (s <+: t → t <+: w ∧ ∃ u ∈ U, u <+: w) := by
      intro t
      by_cases hst : s <+: t
      · obtain ⟨w, htw, u, hu, huw⟩ := hd t hst
        exact ⟨w, fun _ => ⟨htw, u, hu, huw⟩⟩
      · exact ⟨t, fun h => (hst h).elim⟩
    choose g hg using hchoose
    refine Cover.ax ⟨g, fun t hst => (hg t hst).1⟩ ?_
    intro t hst
    obtain ⟨_, u, hu, hug⟩ := hg t hst
    exact Cover.down hug (Cover.mem hu)

private lemma prefix_true_false_disjoint {t w : BinString}
    (h1 : t ++ [true] <+: w) (h2 : t ++ [false] <+: w) : False := by
  obtain ⟨r1, hr1⟩ := h1
  obtain ⟨r2, hr2⟩ := h2
  have heq : t ++ (true :: r1) = t ++ (false :: r2) := by
    simpa [List.append_assoc] using hr1.trans hr2.symm
  have hcons := List.append_cancel_left heq
  exact Bool.noConfusion (List.cons.inj hcons).1

theorem solution : type_of% @OMA.S_mo_257153.main := by
  refine ⟨cover_iff_dense, ?_, ?_, ?_, ?_, ?_⟩
  · intro s U V hU hUV
    rw [cover_iff_dense] at hU ⊢
    intro t hst
    obtain ⟨w, htw, u, hu, huw⟩ := hU t hst
    have hdu := (cover_iff_dense u V).mp (hUV u hu)
    obtain ⟨w', hww', v, hv, hvw'⟩ := hdu w huw
    exact ⟨w', htw.trans hww', v, hv, hvw'⟩
  · intro s t U hts hU
    rw [cover_iff_dense] at hU ⊢
    intro r hsr
    obtain ⟨w, hrw, u, hu, huw⟩ := hU r (hts.trans hsr)
    exact ⟨w, hrw, w, ⟨u, hu, hsr.trans hrw, huw⟩, List.prefix_refl w⟩
  · intro s hs
    have hd := (cover_iff_dense s ∅).mp hs
    obtain ⟨_, _, _, hu, _⟩ := hd s (List.prefix_refl s)
    exact hu
  · intro s _
    trivial
  · rintro ⟨P, hnil, hdir, hcov⟩
    have hdense : DenseCover [] {u | u ∉ P} := by
      intro t _
      by_cases h1 : t ++ [true] ∈ P
      · have h2 : t ++ [false] ∉ P := by
          intro h2
          obtain ⟨w, _, hw1, hw2⟩ := hdir _ _ h1 h2
          exact prefix_true_false_disjoint hw1 hw2
        exact ⟨t ++ [false], List.prefix_append t [false], t ++ [false], h2, List.prefix_refl _⟩
      · exact ⟨t ++ [true], List.prefix_append t [true], t ++ [true], h1, List.prefix_refl _⟩
    have hc : Cover [] {u | u ∉ P} := (cover_iff_dense [] _).mpr hdense
    obtain ⟨u, huP, huNP⟩ := hcov [] _ hnil hc
    exact huNP huP

end OMA.P_mo_257153

theorem OMA.solution : type_of% @OMA.S_mo_257153.main :=
  OMA.P_mo_257153.solution
