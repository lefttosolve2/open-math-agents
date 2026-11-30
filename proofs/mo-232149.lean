import OMAStatements.S_mo_232149
import Mathlib

open OMA.S_mo_232149 in
theorem OMA.solution : type_of% @OMA.S_mo_232149.main := by
  intro V G S p q hp hq hpq
  classical
  constructor
  · rintro ⟨f, g, hf, hg, hdiff⟩
    -- outside S, f and g agree
    have hfg : ∀ x, x ∉ S → f x = g x := by
      intro x hx
      by_contra hne
      have := (hdiff x (f x)).mp (Or.inl ⟨rfl, Ne.symm hne⟩)
      exact hx this.1
    have hout : ∀ x, x ∉ S → f x ∉ S := by
      intro x hx hfx
      set s := f x with hs
      have h1 : f s = x := hf.1 x
      have h2 : g s = x := by
        have : g x = s := (hfg x hx).symm.trans rfl |>.symm ▸ rfl
        have hgx : g x = s := by rw [← hfg x hx]
        rw [← hgx]; exact hg.1 x
      have := (hdiff s (p s)).mpr ⟨hfx, Or.inl rfl⟩
      rcases this with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact hb (h2.trans (h1.symm.trans ha))
      · exact hb (h1.trans (h2.symm.trans ha))
    refine ⟨fun x => if x ∈ S then x else f x, ⟨?_, ?_, ?_⟩⟩
    · intro x
      by_cases hx : x ∈ S
      · simp [hx]
      · have := hout x hx
        simp [hx, this, hf.1 x]
    · intro x hx
      have hx' : x ∉ S := hx
      simp only [hx', if_false]
      exact ⟨hout x hx', (hf.2.1 x (Set.mem_univ x)).2⟩
    · intro x hx
      have hx' : x ∈ S := by simpa using hx
      simp [hx']
  · rintro ⟨r, hr⟩
    refine ⟨fun x => if x ∈ S then p x else r x, fun x => if x ∈ S then q x else r x,
      ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro x
      by_cases hx : x ∈ S
      · have := (hp.2.1 x hx).1
        simp [hx, this, hp.1 x]
      · have hr1 : r x ∉ S := (hr.2.1 x hx).1
        simp [hx, hr1, hr.1 x]
    · intro x _
      by_cases hx : x ∈ S
      · simp only [hx, if_true]; exact ⟨Set.mem_univ _, (hp.2.1 x hx).2⟩
      · simp only [hx, if_false]; exact ⟨Set.mem_univ _, (hr.2.1 x hx).2⟩
    · intro x hx; exact absurd (Set.mem_univ x) hx
    · intro x
      by_cases hx : x ∈ S
      · have := (hq.2.1 x hx).1
        simp [hx, this, hq.1 x]
      · have hr1 : r x ∉ S := (hr.2.1 x hx).1
        simp [hx, hr1, hr.1 x]
    · intro x _
      by_cases hx : x ∈ S
      · simp only [hx, if_true]; exact ⟨Set.mem_univ _, (hq.2.1 x hx).2⟩
      · simp only [hx, if_false]; exact ⟨Set.mem_univ _, (hr.2.1 x hx).2⟩
    · intro x hx; exact absurd (Set.mem_univ x) hx
    · intro x y
      unfold differenceEdges alternatingEdges
      by_cases hx : x ∈ S
      · simp only [hx, if_true, true_and]
        have hne := hpq x hx
        constructor
        · rintro (⟨h1, -⟩ | ⟨h1, -⟩)
          · exact Or.inl h1
          · exact Or.inr h1
        · rintro (h1 | h1)
          · exact Or.inl ⟨h1, fun h2 => hne (h1.trans h2.symm)⟩
          · exact Or.inr ⟨h1, fun h2 => hne (h2.trans h1.symm)⟩
      · simp [hx]
