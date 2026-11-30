import OMAStatements.S_mo_313721

open OMA.S_mo_313721

private theorem count_edges {V : Type*} (paths : List (List V))
    (hne : ∀ p ∈ paths, p ≠ []) :
    edgeCount paths + paths.length = paths.flatten.length := by
  induction paths with
  | nil => rfl
  | cons p ps ih =>
    have hp : 0 < p.length := List.length_pos_iff.mpr (hne p (by simp))
    have hs := ih (fun q hq => hne q (by simp [hq]))
    simp only [edgeCount, List.map_cons, List.sum_cons, List.length_cons,
      List.flatten_cons, List.length_append] at *
    omega

theorem OMA.solution : type_of% @OMA.S_mo_313721.main := by
  classical
  intro V _ _ G
  have H (paths : List (List V)) (hp : IsSpanningPathCollection G paths) :
      edgeCount paths + paths.length = Fintype.card V ∧ 0 < paths.length := by
    obtain ⟨hp, hn, hu⟩ := hp
    have hc : paths.flatten.toFinset = Finset.univ := Finset.eq_univ_of_forall (by simpa using hu)
    have he : paths.flatten.length = Fintype.card V := by
      rw [← List.toFinset_card_of_nodup hn, hc, Finset.card_univ]
    refine ⟨(count_edges paths (fun p h => (hp p h).1)).trans he, ?_⟩
    obtain ⟨v⟩ := ‹Nonempty V›
    have hv := hu v
    cases paths with
    | nil => simp at hv
    | cons p ps => simp
  refine ⟨fun paths hp => by have := H paths hp; omega, ?_⟩
  constructor
  · rintro ⟨paths, hp, he⟩
    have h := H paths hp
    have hcard : 0 < Fintype.card V := Fintype.card_pos
    have hl : paths.length = 1 := by omega
    obtain ⟨p, rfl⟩ := List.length_eq_one_iff.mp hl
    exact ⟨p, (hp.1 p (by simp)).2, by simpa using hp.2.1, by simpa using hp.2.2⟩
  · rintro ⟨p, hchain, hn, hu⟩
    obtain ⟨v⟩ := ‹Nonempty V›
    have hp : p ≠ [] := fun he => by simpa [he] using hu v
    have hp' : IsSpanningPathCollection G [p] := by
      simp [IsSpanningPathCollection, hp, hchain, hn, hu]
    have hh := (H [p] hp').1
    exact ⟨[p], hp', by simp at hh; omega⟩
