import OMAStatements.S_mse_279386
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_279386.main := by
  intro S _ f
  classical
  constructor
  · intro hf
    refine ⟨⟨id, rfl, fun g hg => ?_⟩, ⟨id, rfl, fun h hh => ?_⟩⟩
    · funext x
      exact hf.1 (congrFun hg x)
    · funext x
      obtain ⟨y, rfl⟩ := hf.2 x
      exact congrFun hh y
  · rintro ⟨⟨g, hg, hgu⟩, ⟨h, hh, hhu⟩⟩
    have hid1 : g = id := (hgu id rfl).symm
    have hid2 : h = id := (hhu id rfl).symm
    constructor
    · intro a b hab
      by_contra hne
      have h1 := hgu (Function.update id a b) (by
        funext x
        by_cases hx : x = a
        · subst hx
          simp only [Function.comp_apply, Function.update_self]
          exact hab.symm
        · simp only [Function.comp_apply, Function.update_of_ne hx, id_eq])
      rw [hid1] at h1
      have h2 := congrFun h1 a
      simp only [Function.update_self, id_eq] at h2
      exact hne h2.symm
    · intro c
      by_contra hc
      push_neg at hc
      obtain ⟨s⟩ := ‹Nonempty S›
      have h1 := hhu (Function.update id c (f s)) (by
        funext x
        simp only [Function.comp_apply, Function.update_of_ne (hc x), id_eq])
      rw [hid2] at h1
      have h2 := congrFun h1 c
      simp only [Function.update_self, id_eq] at h2
      exact hc s h2
