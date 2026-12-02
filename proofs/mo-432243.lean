import OMAStatements.S_mo_432243
import Mathlib

open CategoryTheory Limits

theorem OMA.solution : type_of% @OMA.S_mo_432243.main := by
  intro I _ _ F c hc v w hvw
  classical
  set T : Finset c.pt := v.support ∪ w.support with hT
  have hsep : ∀ s t : c.pt, s ≠ t → ∃ U : Set c.pt, IsClopen U ∧ s ∈ U ∧ t ∉ U := by
    intro s t hst
    obtain ⟨U, hU, hsU, htU⟩ := exists_isClopen_of_totally_separated hst
    exact ⟨U, hU, hsU, htU⟩
  let U : c.pt → c.pt → Set c.pt := fun s t =>
    if h : s ≠ t then (hsep s t h).choose else Set.univ
  have hUc : ∀ s t, IsClopen (U s t) := by
    intro s t
    by_cases h : s ≠ t
    · simp only [U, dif_pos h]; exact (hsep s t h).choose_spec.1
    · simp only [U, dif_neg h]; exact isClopen_univ
  have hUm : ∀ s t, s ≠ t → s ∈ U s t ∧ t ∉ U s t := by
    intro s t h
    simp only [U, dif_pos h]; exact (hsep s t h).choose_spec.2
  let f : LocallyConstant c.pt ((T × T) → Fin 2) :=
    LocallyConstant.unflip (fun p : T × T => LocallyConstant.ofIsClopen (hUc p.1.1 p.2.1))
  obtain ⟨j, g, hfg⟩ := Profinite.exists_locallyConstant c hc f
  have hinj : Set.InjOn (c.π.app j) (T : Set c.pt) := by
    intro s hs t ht hst
    by_contra hne
    have h1 : f s = f t := by
      rw [hfg]
      simp only [LocallyConstant.coe_comap_apply]
      exact congrArg g hst
    have h2 := congrFun h1 (⟨s, hs⟩, ⟨t, ht⟩)
    have hm := hUm s t hne
    change (if s ∈ U s t then (0 : Fin 2) else 1) = (if t ∈ U s t then (0 : Fin 2) else 1) at h2
    rw [if_pos hm.1, if_neg hm.2] at h2
    exact absurd h2 (by decide)
  have hj := congrFun (congrArg Subtype.val hvw) j
  simp only [OMA.S_mo_432243.iota] at hj
  ext a
  by_cases ha : a ∈ T
  · have e1 := Finsupp.mapDomain_apply' (T : Set c.pt) v (by intro x hx; simp [hT] at hx ⊢; tauto) hinj ha
    have e2 := Finsupp.mapDomain_apply' (T : Set c.pt) w (by intro x hx; simp [hT] at hx ⊢; tauto) hinj ha
    rw [← e1, ← e2, hj]
  · simp only [hT, Finset.mem_union, Finsupp.mem_support_iff, not_or, not_not] at ha
    rw [ha.1, ha.2]
