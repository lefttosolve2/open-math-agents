import OMAStatements.S_mo_186131
import Mathlib

/-!
Given an f-factor H, match every end (u,v) of an edge of H with a core vertex of u, through a
bijection between the H-neighbours of u and the f(u) active cores of u; every other active edge end
is matched with the opposite end of its edge, and inactive vertices are fixed.
Conversely, given a perfect matching, keep the edges whose end at u is matched with a core: the
matching is symmetric on unused edges, so this graph is simple, and the core indices give a
bijection between the kept edges at u and the f(u) active cores of u.
-/

open OMA.S_mo_186131 in
theorem OMA.solution : type_of% @OMA.S_mo_186131.main := by
  intro n G f hG
  obtain ⟨hGsym, hGirr⟩ := hG
  constructor
  · rintro ⟨H, ⟨hHsym, _⟩, hHG, hdeg⟩
    have hfle : ∀ u, f u ≤ n := by
      intro u
      rw [← hdeg u]
      exact (Finset.card_filter_le _ _).trans (by rw [Finset.card_univ, Fintype.card_fin])
    obtain ⟨s, hs⟩ : ∃ s : Fin n → Finset (Fin n), ∀ u v, v ∈ s u ↔ H u v = true :=
      ⟨fun u => Finset.univ.filter (fun v => H u v = true), fun u v => by simp⟩
    have hsc : ∀ u, (s u).card = f u := by
      intro u
      rw [← hdeg u]
      congr 1
      ext v
      rw [hs, Finset.mem_filter]
      exact ⟨fun h => ⟨Finset.mem_univ _, h⟩, fun h => h.2⟩
    have e : ∀ u, s u ≃ Fin (f u) := fun u =>
      Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hsc u)
    obtain ⟨mate, S1, S2, S3, S4, S5⟩ : ∃ mate : Vertex n → Vertex n,
        (∀ u v, H u v = true → ∃ i : Fin n, i.val < f u ∧ mate (u, v, false) = (u, i, true) ∧
          mate (u, i, true) = (u, v, false)) ∧
        (∀ u v, H u v = false → G u v = true → mate (u, v, false) = (v, u, false)) ∧
        (∀ u v, H u v = false → G u v = false → mate (u, v, false) = (u, v, false)) ∧
        (∀ u (i : Fin n), i.val < f u → ∃ v, H u v = true ∧ mate (u, i, true) = (u, v, false) ∧
          mate (u, v, false) = (u, i, true)) ∧
        (∀ u (i : Fin n), ¬ i.val < f u → mate (u, i, true) = (u, i, true)) := by
      refine ⟨fun a => match a with
        | (u, v, false) =>
          if h : H u v = true then
            (u, ⟨(e u ⟨v, (hs u v).2 h⟩).val, lt_of_lt_of_le (Fin.is_lt _) (hfle u)⟩, true)
          else if G u v = true then (v, u, false) else (u, v, false)
        | (u, i, true) =>
          if h : i.val < f u then (u, ((e u).symm ⟨i.val, h⟩).val, false) else (u, i, true),
        ?_, ?_, ?_, ?_, ?_⟩
      · intro u v h
        refine ⟨⟨(e u ⟨v, (hs u v).2 h⟩).val, lt_of_lt_of_le (Fin.is_lt _) (hfle u)⟩,
          (e u _).is_lt, ?_, ?_⟩
        · simp [h]
        · simp [(e u _).is_lt]
      · intro u v h1 h2
        simp [h1, h2]
      · intro u v h1 h2
        simp [h1, h2]
      · intro u i h
        have hH := (hs u _).1 ((e u).symm ⟨i.val, h⟩).2
        refine ⟨((e u).symm ⟨i.val, h⟩).val, hH, ?_, ?_⟩
        · simp [h]
        · simp [hH]
      · intro u i h
        simp [h]
    refine ⟨hfle, mate, ?_, ?_⟩
    · rintro ⟨u, v, b⟩
      cases b
      · cases hH : H u v
        · cases hg : G u v
          · rw [S3 u v hH hg, S3 u v hH hg]
          · rw [S2 u v hH hg, S2 v u (by rw [hHsym]; exact hH) (by rw [hGsym]; exact hg)]
        · obtain ⟨i, _, h1, h2⟩ := S1 u v hH
          rw [h1, h2]
      · by_cases h : v.val < f u
        · obtain ⟨w, _, h1, h2⟩ := S4 u v h
          rw [h1, h2]
        · rw [S5 u v h, S5 u v h]
    · rintro ⟨u, v, b⟩
      cases b
      · cases hg : G u v
        · have hH : H u v = false := by
            cases h : H u v
            · rfl
            · exact absurd (hHG u v h) (by simp [hg])
          rw [if_neg (show ¬ active n G f (u, v, false) = true by simp [active, hg])]
          exact S3 u v hH hg
        · rw [if_pos (show active n G f (u, v, false) = true from hg)]
          cases hH : H u v
          · rw [S2 u v hH hg]
            simp [gadgetAdj, active, hg, hGsym v u]
          · obtain ⟨i, hi, h1, _⟩ := S1 u v hH
            rw [h1]
            simp [gadgetAdj, active, hg, hi]
      · by_cases h : v.val < f u
        · rw [if_pos (show active n G f (u, v, true) = true by simp [active, h])]
          obtain ⟨w, hw, h1, _⟩ := S4 u v h
          rw [h1]
          simp [gadgetAdj, active, h, hHG u w hw]
        · rw [if_neg (show ¬ active n G f (u, v, true) = true by simp [active, h])]
          exact S5 u v h
  · rintro ⟨hle, mate, hinv, hadj⟩
    have hA : ∀ u v w z, G u v = true → mate (u, v, false) = (w, z, false) → w = v ∧ z = u := by
      intro u v w z hg hm
      have h1 := hadj (u, v, false)
      rw [if_pos (show active n G f (u, v, false) = true from hg), hm] at h1
      have h2 : (G u v && G w z && decide (u = z ∧ v = w)) = true := h1
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      exact ⟨h2.2.2.symm, h2.2.1.symm⟩
    have hB : ∀ u v w (i : Fin n), G u v = true → mate (u, v, false) = (w, i, true) →
        w = u ∧ i.val < f u := by
      intro u v w i hg hm
      have h1 := hadj (u, v, false)
      rw [if_pos (show active n G f (u, v, false) = true from hg), hm] at h1
      have h2 : (G u v && decide (i.val < f w) && decide (u = w)) = true := h1
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      obtain ⟨⟨_, hi⟩, rfl⟩ := h2
      exact ⟨rfl, hi⟩
    have hC : ∀ u (i : Fin n) w z b, i.val < f u → mate (u, i, true) = (w, z, b) →
        b = false ∧ w = u ∧ G u z = true := by
      intro u i w z b hi hm
      have h1 := hadj (u, i, true)
      rw [if_pos (show active n G f (u, i, true) = true by simp [active, hi]), hm] at h1
      cases b
      · have h2 : (decide (i.val < f u) && G w z && decide (u = w)) = true := h1
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
        obtain ⟨⟨_, hg⟩, rfl⟩ := h2
        exact ⟨rfl, rfl, hg⟩
      · have h2 : (decide (i.val < f u) && decide (z.val < f w) && false) = true := h1
        simp at h2
    obtain ⟨H, hHdef⟩ : ∃ H : Graph n, ∀ u v, H u v = (G u v && (mate (u, v, false)).2.2) :=
      ⟨_, fun _ _ => rfl⟩
    have hHt : ∀ u v, H u v = true ↔ G u v = true ∧ (mate (u, v, false)).2.2 = true := by
      intro u v
      rw [hHdef, Bool.and_eq_true]
    have himp : ∀ u v, H u v = true → H v u = true := by
      intro u v h
      rw [hHt] at h ⊢
      obtain ⟨hg, hb⟩ := h
      have hg' : G v u = true := by rw [hGsym]; exact hg
      refine ⟨hg', ?_⟩
      rcases hm : mate (v, u, false) with ⟨w, z, b⟩
      cases b
      · exfalso
        obtain ⟨rfl, rfl⟩ := hA v u w z hg' hm
        have h3 := congrArg mate hm
        rw [hinv] at h3
        rw [← h3] at hb
        simp at hb
      · rfl
    have hB' : ∀ u v, H u v = true →
        mate (u, v, false) = (u, (mate (u, v, false)).2.1, true) ∧
          (mate (u, v, false)).2.1.val < f u := by
      intro u v hv
      obtain ⟨hg, hb⟩ := (hHt u v).1 hv
      revert hb
      rcases hm : mate (u, v, false) with ⟨w, i, b⟩
      intro hb
      dsimp only at hb ⊢
      subst hb
      obtain ⟨rfl, hi⟩ := hB u v w i hg hm
      exact ⟨rfl, hi⟩
    refine ⟨H, ⟨?_, ?_⟩, ?_, ?_⟩
    · intro u v
      by_cases h : H u v = true
      · rw [h, himp u v h]
      · by_cases h' : H v u = true
        · exact absurd (himp v u h') h
        · rw [Bool.not_eq_true] at h h'
          rw [h, h']
    · intro u
      rw [hHdef, hGirr, Bool.false_and]
    · intro u v h
      exact ((hHt u v).1 h).1
    · intro u
      rw [← Finset.card_range (f u)]
      apply Finset.card_bij (fun v _ => ((mate (u, v, false)).2.1 : ℕ))
      · intro v hv
        exact Finset.mem_range.2 (hB' u v (Finset.mem_filter.1 hv).2).2
      · intro v1 hv1 v2 hv2 heq
        have e1 := hB' u v1 (Finset.mem_filter.1 hv1).2
        have e2 := hB' u v2 (Finset.mem_filter.1 hv2).2
        have heq' : (mate (u, v1, false)).2.1 = (mate (u, v2, false)).2.1 := Fin.ext heq
        have h3 : mate (u, v1, false) = mate (u, v2, false) := by
          rw [e1.1, e2.1, heq']
        have h4 := congrArg mate h3
        rw [hinv, hinv] at h4
        simp only [Prod.mk.injEq] at h4
        exact h4.2.1
      · intro k hk
        rw [Finset.mem_range] at hk
        have hkn : k < n := lt_of_lt_of_le hk (hle u)
        rcases hm : mate (u, ⟨k, hkn⟩, true) with ⟨w, z, b⟩
        obtain ⟨rfl, hw, hg⟩ := hC u ⟨k, hkn⟩ w z b hk hm
        rw [hw] at hm
        have h2 : mate (u, z, false) = (u, ⟨k, hkn⟩, true) := by rw [← hm, hinv]
        refine ⟨z, Finset.mem_filter.2 ⟨Finset.mem_univ _, (hHt u z).2 ⟨hg, by rw [h2]⟩⟩, ?_⟩
        show ((mate (u, z, false)).2.1 : ℕ) = k
        rw [h2]
