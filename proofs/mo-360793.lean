import OMAStatements.S_mo_360793

open OMA.S_mo_360793

private lemma checked_result (P : Presentation) {q r : Equation}
    (h : checked P q = some r) : q = r ∧ Parallel P q := by
  by_cases hp : Parallel P q
  · exact ⟨by simpa [checked, hp] using h, hp⟩
  · simp [checked, hp] at h

private lemma replay_sound (P : Presentation) (t : Certificate) {q : Equation}
    (h : replay P t = some q) : Derives P q := by
  induction t generalizing q with
  | given r =>
      by_cases hr : r ∈ P.equations
      · have hc : checked P r = some q := by simpa [replay, hr] using h
        obtain ⟨rfl, hp⟩ := checked_result P hc
        exact Derives.given hr hp
      · simp [replay, hr] at h
  | coherence l =>
      by_cases hl : l.admissible P = true
      · have hc : checked P l.equation = some q := by simpa [replay, hl] using h
        obtain ⟨rfl, hp⟩ := checked_result P hc
        exact Derives.coherence l hl hp
      · simp [replay, hl] at h
  | refl f =>
      obtain ⟨rfl, hp⟩ := checked_result P (by simpa [replay] using h)
      exact Derives.refl f hp
  | flip t ih =>
      cases ht : replay P t with
      | none => simp [replay, ht, Option.bind] at h
      | some r =>
          obtain ⟨a, b⟩ := r
          have hr : (b, a) = q := by simpa [replay, ht, Option.bind] using h
          subst q
          exact Derives.flip (ih ht)
  | chain t u iht ihu =>
      cases ht : replay P t with
      | none => simp [replay, ht, Option.bind] at h
      | some r =>
          obtain ⟨a, b⟩ := r
          cases hu : replay P u with
          | none => simp [replay, ht, hu, Option.bind] at h
          | some s =>
              obtain ⟨c, d⟩ := s
              by_cases he : b = c
              · subst c
                have hr : (a, d) = q := by simpa [replay, ht, hu, Option.bind] using h
                subst q
                exact Derives.chain (iht ht) (ihu hu)
              · simp [replay, ht, hu, he, Option.bind] at h
  | tensor t u iht ihu =>
      cases ht : replay P t with
      | none => simp [replay, ht, Option.bind] at h
      | some r =>
          obtain ⟨a, b⟩ := r
          cases hu : replay P u with
          | none => simp [replay, ht, hu, Option.bind] at h
          | some s =>
              obtain ⟨c, d⟩ := s
              have hc : checked P (Diagram.par a c, Diagram.par b d) = some q := by
                simpa [replay, ht, hu, Option.bind] using h
              obtain ⟨rfl, hp⟩ := checked_result P hc
              exact Derives.tensor (iht ht) (ihu hu) hp
  | compose t u iht ihu =>
      cases ht : replay P t with
      | none => simp [replay, ht, Option.bind] at h
      | some r =>
          obtain ⟨a, b⟩ := r
          cases hu : replay P u with
          | none => simp [replay, ht, hu, Option.bind] at h
          | some s =>
              obtain ⟨c, d⟩ := s
              have hc : checked P (Diagram.seq a c, Diagram.seq b d) = some q := by
                simpa [replay, ht, hu, Option.bind] using h
              obtain ⟨rfl, hp⟩ := checked_result P hc
              exact Derives.compose (iht ht) (ihu hu) hp

private lemma replay_complete (P : Presentation) {q : Equation} (h : Derives P q) :
    ∃ t, replay P t = some q := by
  induction h with
  | @given q hq hp =>
      exact ⟨Certificate.given q, by simp [replay, hq, checked, hp]⟩
  | coherence l hl hp =>
      exact ⟨Certificate.coherence l, by simp [replay, hl, checked, hp]⟩
  | refl f hp =>
      exact ⟨Certificate.refl f, by simp [replay, checked, hp]⟩
  | flip _ ih =>
      obtain ⟨t, ht⟩ := ih
      exact ⟨Certificate.flip t, by simp [replay, ht, Option.bind]⟩
  | chain _ _ iht ihu =>
      obtain ⟨t, ht⟩ := iht
      obtain ⟨u, hu⟩ := ihu
      exact ⟨Certificate.chain t u, by simp [replay, ht, hu, Option.bind]⟩
  | tensor _ _ hp iht ihu =>
      obtain ⟨t, ht⟩ := iht
      obtain ⟨u, hu⟩ := ihu
      exact ⟨Certificate.tensor t u, by simp [replay, ht, hu, Option.bind, checked, hp]⟩
  | compose _ _ hp iht ihu =>
      obtain ⟨t, ht⟩ := iht
      obtain ⟨u, hu⟩ := ihu
      exact ⟨Certificate.compose t u, by simp [replay, ht, hu, Option.bind, checked, hp]⟩

private lemma probe_sound (P : Presentation) (q : Equation) (n : Nat) (t : Certificate)
    (h : probe P q n = some t) : replay P t = some q := by
  cases hd : (Encodable.decode n : Option Certificate) with
  | none => simp [probe, hd, Option.bind] at h
  | some u =>
      by_cases hr : replay P u = some q
      · have hut : u = t := by simpa [probe, hd, hr, Option.bind] using h
        exact hut ▸ hr
      · simp [probe, hd, hr, Option.bind] at h

private lemma search_sound (P : Presentation) (q : Equation) (fuel : Nat) (t : Certificate)
    (h : search P q fuel = some t) : replay P t = some q := by
  induction fuel with
  | zero => simp [search] at h
  | succ n ih =>
      cases hp : probe P q n with
      | none => exact ih (by simpa [search, hp] using h)
      | some u =>
          have hut : u = t := by simpa [search, hp] using h
          subst t
          exact probe_sound P q n u hp

theorem OMA.solution : type_of% @OMA.S_mo_360793.main := by
  intro P q
  constructor
  · intro fuel t h
    have hr := search_sound P q fuel t h
    exact ⟨hr, replay_sound P t hr⟩
  · constructor
    · intro h
      obtain ⟨t, ht⟩ := replay_complete P h
      refine ⟨Encodable.encode t + 1, t, ?_⟩
      have hp : probe P q (Encodable.encode t) = some t := by
        simp [probe, Encodable.encodek, ht, Option.bind]
      simp [search, hp]
    · rintro ⟨fuel, t, ht⟩
      exact replay_sound P t (search_sound P q fuel t ht)
