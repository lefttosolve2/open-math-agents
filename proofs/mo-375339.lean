import OMAStatements.S_mo_375339
import Mathlib

open OMA.S_mo_375339 in
theorem OMA.solution : type_of% @OMA.S_mo_375339.main := by
  refine ⟨?_, ?_⟩
  · intro a b c d e f hdet
    constructor
    · intro him
      have key : ∀ x : ℝ, (a * x + b * x ^ 2 + e) ^ 2 = c * x + d * x ^ 2 + f := by
        intro x
        have : aff a b c d e f (x, x ^ 2) ∈ OMA.S_mo_375339.P := by
          rw [← him]; exact ⟨(x, x ^ 2), rfl, rfl⟩
        simpa [aff, OMA.S_mo_375339.P] using this.symm
      have h0 := key 0
      have h1 := key 1
      have h2 := key (-1)
      have h3 := key 2
      have h4 := key (-2)
      have hb : b ^ 2 = 0 := by nlinarith
      have hb' : b = 0 := by simpa using hb
      subst hb'
      have hd : d = a ^ 2 := by nlinarith
      have hc : c = 2 * a * e := by nlinarith
      have hf : f = e ^ 2 := by nlinarith
      subst hd hc hf
      have ha : a ≠ 0 := by
        intro h; apply hdet; subst h; ring
      refine ⟨a, e, ha, ?_⟩
      funext p
      simp [aff, tau]
    · rintro ⟨s, t, hs, h⟩
      rw [h]
      ext ⟨u, v⟩
      constructor
      · rintro ⟨⟨x, y⟩, hxy, hp⟩
        simp only [OMA.S_mo_375339.P, Set.mem_ofPred_eq] at hxy
        simp only [tau, Prod.mk.injEq] at hp
        simp only [OMA.S_mo_375339.P, Set.mem_ofPred_eq]
        rw [← hp.1, ← hp.2, hxy]; ring
      · intro hv
        simp only [OMA.S_mo_375339.P, Set.mem_ofPred_eq] at hv
        refine ⟨((u - t) / s, ((u - t) / s) ^ 2), by simp [OMA.S_mo_375339.P], ?_⟩
        simp only [tau, Prod.mk.injEq]
        constructor
        · field_simp; ring
        · rw [hv]; field_simp; ring
  · intro s t s' t'
    funext p
    simp [tau]
    constructor <;> ring
