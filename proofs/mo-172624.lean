import OMAStatements.S_mo_172624

-- Problem: Computing tangent spaces of resolutions to Slodowy slices
-- Upstream: formal-conjectures statements/mo-172624.lean:0 (declaration OMA.S_mo_172624.main)
-- Credit: @LocalSymmetry (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_mo_172624

theorem OMA.solution : type_of% @OMA.S_mo_172624.main := by
  intro n V _ _ e f x _ hcomm hxV A B C
  constructor
  · have hcomm_iff : (∀ p, act (x - e) B (act f 0 p) = act f 0 (act (x - e) B p)) ↔
        B * f = f * B := by
      constructor
      · intro h
        apply LinearMap.ext
        intro v
        have h2 := congrArg Prod.snd (h (v, 0))
        simp only [act, LinearMap.zero_apply, add_zero, map_zero, zero_add] at h2
        exact h2
      · intro hBf p
        rcases p with ⟨v, w⟩
        apply Prod.ext
        · change ((x - e) * f) v = (f * (x - e)) v
          rw [hcomm]
        · simp only [act, LinearMap.zero_apply, add_zero, map_add]
          have h1 : (x - e) (f w) = f ((x - e) w) := by
            change ((x - e) * f) w = (f * (x - e)) w
            rw [hcomm]
          have h2 : B (f v) = f (B v) := by
            change (B * f) v = (f * B) v
            rw [hBf]
          rw [h1, h2]
    have hflag_iff : (∀ (i : Fin n) p, p ∈ liftLevel (V i.succ) A →
          act x B p ∈ liftLevel (V i.castSucc) A) ↔
        ∀ (i : Fin n) v, v ∈ V i.succ → (B - (A * x - x * A)) v ∈ V i.castSucc := by
      constructor
      · intro h i v hv
        have hp : (v, A v) ∈ liftLevel (V i.succ) A := ⟨hv, by rw [sub_self]; exact (V i.succ).zero_mem⟩
        have hact := (h i (v, A v) hp).2
        have heq : (B - (A * x - x * A)) v = (x (A v) + B v) - A (x v) := by
          simp only [LinearMap.sub_apply, Module.End.mul_apply]
          abel
        rw [heq]
        exact hact
      · intro h i p hp
        rcases p with ⟨v, w⟩
        rcases hp with ⟨hv, hw⟩
        refine ⟨hxV i v hv, ?_⟩
        have h1 : x (w - A v) ∈ V i.castSucc := hxV i (w - A v) hw
        have h2 : (B - (A * x - x * A)) v ∈ V i.castSucc := h i v hv
        have hsum : x (w - A v) + (B - (A * x - x * A)) v ∈ V i.castSucc :=
          (V i.castSucc).add_mem h1 h2
        have heq : (x w + B v) - A (x v) = x (w - A v) + (B - (A * x - x * A)) v := by
          simp only [map_sub, LinearMap.sub_apply, Module.End.mul_apply]
          abel
        change (x w + B v) - A (x v) ∈ V i.castSucc
        rw [heq]
        exact hsum
    simp only [hcomm_iff, hflag_iff]
  · constructor
    · intro h i v hv
      have hp : (v, A v) ∈ liftLevel (V i) A := ⟨hv, by rw [sub_self]; exact (V i).zero_mem⟩
      rw [h i] at hp
      exact hp.2
    · intro h i
      ext p
      rcases p with ⟨v, w⟩
      simp only [liftLevel, Set.mem_setOf_eq]
      constructor
      · rintro ⟨hv, hw⟩
        refine ⟨hv, ?_⟩
        have h1 : (A - C) v ∈ V i := h i v hv
        have hsum : (w - A v) + (A - C) v ∈ V i := (V i).add_mem hw h1
        have heq : w - C v = (w - A v) + (A - C) v := by
          simp only [LinearMap.sub_apply]
          abel
        rw [heq]
        exact hsum
      · rintro ⟨hv, hw⟩
        refine ⟨hv, ?_⟩
        have h1 : (A - C) v ∈ V i := h i v hv
        have hsub : (w - C v) - (A - C) v ∈ V i := (V i).sub_mem hw h1
        have heq : w - A v = (w - C v) - (A - C) v := by
          simp only [LinearMap.sub_apply]
          abel
        rw [heq]
        exact hsub
