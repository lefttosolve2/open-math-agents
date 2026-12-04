import OMAStatements.S_mo_313721
import Mathlib

open OMA.S_mo_313721

theorem OMA.lemA {V : Type*} (paths : List (List V)) (h : ∀ p ∈ paths, p ≠ []) :
    edgeCount paths + paths.length = paths.flatten.length := by
  induction paths with
  | nil => simp [edgeCount]
  | cons p ps ih =>
    have hp : p ≠ [] := h p (by simp)
    have ih' := ih (fun q hq => h q (by simp [hq]))
    have hl : 0 < p.length := List.length_pos_iff.mpr hp
    simp only [edgeCount, List.map_cons, List.sum_cons, List.length_cons,
      List.flatten_cons, List.length_append] at ih' ⊢
    omega

theorem OMA.lemB {V : Type*} [Fintype V] (l : List V) (hn : l.Nodup) (hc : ∀ v : V, v ∈ l) :
    l.length = Fintype.card V := by
  classical
  rw [← List.toFinset_card_of_nodup hn]
  have : l.toFinset = Finset.univ := Finset.eq_univ_iff_forall.mpr (fun v => List.mem_toFinset.mpr (hc v))
  rw [this, Finset.card_univ]

theorem OMA.solution : type_of% @OMA.S_mo_313721.main := by
  intro V _ _ G
  have key : ∀ paths, IsSpanningPathCollection G paths →
      edgeCount paths + paths.length = Fintype.card V ∧ 1 ≤ paths.length := by
    intro paths hP
    obtain ⟨h1, h2, h3⟩ := hP
    have hA := OMA.lemA paths (fun p hp => (h1 p hp).1)
    have hB := OMA.lemB _ h2 h3
    refine ⟨by omega, ?_⟩
    obtain ⟨v⟩ := (inferInstance : Nonempty V)
    have hv := h3 v
    rcases paths with _ | ⟨q, qs⟩
    · simp at hv
    · simp
  refine ⟨fun paths hP => ?_, ⟨?_, ?_⟩⟩
  · have := key paths hP
    omega
  · rintro ⟨paths, hP, he⟩
    have hk := key paths hP
    have hpos : 0 < Fintype.card V := Fintype.card_pos
    have hlen : paths.length = 1 := by omega
    obtain ⟨p, rfl⟩ := List.length_eq_one_iff.mp hlen
    obtain ⟨h1, h2, h3⟩ := hP
    refine ⟨p, (h1 p (by simp)).2, ?_, ?_⟩
    · simpa using h2
    · intro v; simpa using h3 v
  · rintro ⟨p, hc, hn, hall⟩
    obtain ⟨v⟩ := (inferInstance : Nonempty V)
    have hne : p ≠ [] := by
      intro h; have := hall v; simp [h] at this
    refine ⟨[p], ⟨?_, by simpa using hn, by simpa using hall⟩, ?_⟩
    · intro q hq
      simp at hq
      subst hq
      exact ⟨hne, hc⟩
    · have := OMA.lemB p hn hall
      simp [edgeCount, this]
