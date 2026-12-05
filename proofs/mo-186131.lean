import OMAStatements.S_mo_186131
import Mathlib

namespace OMA.P186131

open OMA.S_mo_186131

lemma card_slots (n k : Nat) (h : k ≤ n) :
    (Finset.univ.filter (fun i : Fin n => i.val < k)).card = k := by
  rw [Fin.card_filter_val_lt]
  exact Nat.min_eq_right h

/-- From an f-factor (with chosen bijections between selected neighbours and slots)
to a perfect matching of the gadget. -/
lemma fwd_aux (n : Nat) (G : Graph n) (f : Fin n → Nat) (hG : simple n G) (H : Graph n)
    (hH : simple n H) (hsub : ∀ u v, H u v = true → G u v = true)
    (e : ∀ u, {v : Fin n // H u v = true} ≃ {i : Fin n // i.val < f u}) :
    gadgetHasMatching n G f := by
  obtain ⟨hGs, hGi⟩ := hG
  obtain ⟨hHs, hHi⟩ := hH
  have hex : ∃ mate : Vertex n → Vertex n,
      (∀ u v (h : H u v = true), mate (u, v, false) = (u, (e u ⟨v, h⟩).1, true)) ∧
      (∀ u v, ¬ H u v = true → G u v = true → mate (u, v, false) = (v, u, false)) ∧
      (∀ u v, ¬ H u v = true → ¬ G u v = true → mate (u, v, false) = (u, v, false)) ∧
      (∀ u i (h : i.val < f u),
        mate (u, i, true) = (u, ((e u).symm ⟨i, h⟩).1, false)) ∧
      (∀ u i, ¬ i.val < f u → mate (u, i, true) = (u, i, true)) := by
    refine ⟨fun a => if a.2.2 = true then
        (if h : a.2.1.val < f a.1 then (a.1, ((e a.1).symm ⟨a.2.1, h⟩).1, false) else a)
      else
        (if h : H a.1 a.2.1 = true then (a.1, (e a.1 ⟨a.2.1, h⟩).1, true)
         else if G a.1 a.2.1 = true then (a.2.1, a.1, false) else a), ?_, ?_, ?_, ?_, ?_⟩
    · intro u v h
      simp [h]
    · intro u v h hg
      simp [h, hg]
    · intro u v h hg
      simp [h, hg]
    · intro u i h
      simp [h]
    · intro u i h
      simp [h]
  obtain ⟨mate, m1, m2, m3, m4, m5⟩ := hex
  refine ⟨mate, ?_, ?_⟩
  · rintro ⟨u, v, b⟩
    cases b
    · by_cases h : H u v = true
      · have h' : ((e u ⟨v, h⟩).1 : Fin n).val < f u := (e u ⟨v, h⟩).2
        rw [m1 u v h, m4 u _ h']
        simp
      · by_cases hg : G u v = true
        · have h2 : ¬ H v u = true := by rw [hHs v u]; exact h
          have hg2 : G v u = true := by rw [hGs v u]; exact hg
          rw [m2 u v h hg, m2 v u h2 hg2]
        · rw [m3 u v h hg, m3 u v h hg]
    · by_cases h : v.val < f u
      · have h' : H u (((e u).symm ⟨v, h⟩).1 : Fin n) = true := ((e u).symm ⟨v, h⟩).2
        rw [m4 u v h, m1 u _ h']
        simp
      · rw [m5 u v h, m5 u v h]
  · rintro ⟨u, v, b⟩
    cases b
    · by_cases h : H u v = true
      · have h' : ((e u ⟨v, h⟩).1 : Fin n).val < f u := (e u ⟨v, h⟩).2
        have hg := hsub u v h
        rw [m1 u v h]
        simp [active, gadgetAdj, h', hg]
      · by_cases hg : G u v = true
        · have hg2 : G v u = true := by rw [hGs v u]; exact hg
          rw [m2 u v h hg]
          simp [active, gadgetAdj, hg, hg2]
        · rw [m3 u v h hg]
          simp [active, hg]
    · by_cases h : v.val < f u
      · have h' : H u (((e u).symm ⟨v, h⟩).1 : Fin n) = true := ((e u).symm ⟨v, h⟩).2
        have hg := hsub u _ h'
        rw [m4 u v h]
        simp [active, gadgetAdj, h, hg]
      · rw [m5 u v h]
        simp [active, h]

lemma fwd (n : Nat) (G : Graph n) (f : Fin n → Nat) (hG : simple n G)
    (h : hasFactor n G f) : (∀ u, f u ≤ n) ∧ gadgetHasMatching n G f := by
  obtain ⟨H, hH, hsub, hdeg⟩ := h
  have hf : ∀ u, f u ≤ n := by
    intro u
    rw [← hdeg u]
    calc (Finset.univ.filter (fun v => H u v = true)).card
        ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
      _ = n := by simp
  refine ⟨hf, ?_⟩
  have hc : ∀ u, Fintype.card {v : Fin n // H u v = true}
      = Fintype.card {i : Fin n // i.val < f u} := by
    intro u
    rw [Fintype.card_subtype, Fintype.card_subtype, hdeg u, card_slots n (f u) (hf u)]
  exact fwd_aux n G f hG H hH hsub (fun u => Fintype.equivOfCardEq (hc u))

lemma bwd (n : Nat) (G : Graph n) (f : Fin n → Nat) (hG : simple n G)
    (hf : ∀ u, f u ≤ n) (h : gadgetHasMatching n G f) : hasFactor n G f := by
  obtain ⟨hGs, hGi⟩ := hG
  obtain ⟨mate, hinv, hm⟩ := h
  have F1 : ∀ u v, G u v = true → mate (u, v, false) = (v, u, false) ∨
      ∃ i : Fin n, i.val < f u ∧ mate (u, v, false) = (u, i, true) := by
    intro u v hg
    have key := hm (u, v, false)
    rcases hmm : mate (u, v, false) with ⟨w, z, b⟩
    rw [hmm] at key
    cases b
    · left
      simp [active, gadgetAdj, hg] at key
      obtain ⟨_, h1, h2⟩ := key
      subst h1 h2
      rfl
    · right
      simp [active, gadgetAdj, hg] at key
      obtain ⟨hlt, h1⟩ := key
      subst h1
      exact ⟨z, hlt, rfl⟩
  have F2 : ∀ u (i : Fin n), i.val < f u →
      ∃ v, G u v = true ∧ mate (u, i, true) = (u, v, false) := by
    intro u i hi
    have key := hm (u, i, true)
    rcases hmm : mate (u, i, true) with ⟨w, z, b⟩
    rw [hmm] at key
    cases b
    · simp [active, gadgetAdj, hi] at key
      obtain ⟨hg, h1⟩ := key
      subst h1
      exact ⟨z, hg, rfl⟩
    · simp [active, gadgetAdj, hi] at key
  have F3 : ∀ u v, G u v = true → (mate (u, v, false)).2.2 = true →
      ∃ i : Fin n, i.val < f u ∧ mate (u, v, false) = (u, i, true) := by
    intro u v hg hb
    rcases F1 u v hg with h1 | h1
    · rw [h1] at hb
      simp at hb
    · exact h1
  refine ⟨fun u v => G u v && (mate (u, v, false)).2.2, ⟨?_, ?_⟩, ?_, ?_⟩
  · have key : ∀ u v, (G u v && (mate (u, v, false)).2.2) = true →
        (G v u && (mate (v, u, false)).2.2) = true := by
      intro u v h
      rw [Bool.and_eq_true] at h
      obtain ⟨hg, hb⟩ := h
      have hg2 : G v u = true := by rw [hGs v u]; exact hg
      rcases F1 v u hg2 with h1 | ⟨i, hi, h1⟩
      · have h3 := hinv (v, u, false)
        rw [h1] at h3
        rw [h3] at hb
        simp at hb
      · rw [h1, hg2]
        rfl
    intro u v
    rw [Bool.eq_iff_iff]
    exact ⟨key u v, key v u⟩
  · intro u
    simp [hGi u]
  · intro u v h
    rw [Bool.and_eq_true] at h
    exact h.1
  · intro u
    rw [← card_slots n (f u) (hf u)]
    refine Finset.card_bij (fun v _ => (mate (u, v, false)).2.1) ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true] at hv ⊢
      obtain ⟨i, hi, h1⟩ := F3 u v hv.1 hv.2
      rw [h1]
      exact hi
    · intro v1 hv1 v2 hv2 heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true] at hv1 hv2
      obtain ⟨i1, hi1, h1⟩ := F3 u v1 hv1.1 hv1.2
      obtain ⟨i2, hi2, h2⟩ := F3 u v2 hv2.1 hv2.2
      rw [h1, h2] at heq
      have heq' : i1 = i2 := heq
      subst heq'
      have h3 := hinv (u, v1, false)
      rw [h1, ← h2, hinv] at h3
      have h4 := congrArg (fun a : Vertex n => a.2.1) h3
      exact h4.symm
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      obtain ⟨v, hg, h1⟩ := F2 u i hi
      have h2 : mate (u, v, false) = (u, i, true) := by rw [← h1, hinv]
      refine ⟨v, ?_, ?_⟩
      · simp [hg, h2]
      · rw [h2]

end OMA.P186131

theorem OMA.solution : type_of% @OMA.S_mo_186131.main := by
  intro n G f hG
  constructor
  · intro h
    exact OMA.P186131.fwd n G f hG h
  · rintro ⟨hf, h⟩
    exact OMA.P186131.bwd n G f hG hf h
