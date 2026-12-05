import OMAStatements.S_arxiv_1807_02627
import Mathlib

/-!
Eckmann-Hilton style argument. For a strict composition with `b = ∂⁺ x = ∂⁻ y`, the units give
`x ∘ b = x`, `b ∘ y = y`, `b ∘ b = b`; additivity gives `(x + b) ∘ (y + b)` both equal to
`x + y` and to `(x ∘ y) + b`, so `x ∘ y = x + y - b`. Conversely this formula satisfies every
axiom by the globular identities, and additive maps commuting with boundaries preserve it.
-/

open OMA.S_arxiv_1807_02627 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1807_02627.main := by
  intro A B _ _ G H
  have fG : ∀ c : Composition G, Strict G c → ∀ i p,
      c i p = p.1.1 + p.1.2 - G.boundary true i p.1.1 := by
    intro c hc i p
    obtain ⟨⟨x, y⟩, hm⟩ := p
    have hm' : G.boundary true i x = G.boundary false i y := hm
    have h1 := hc.rightUnit i x
    have h2 := hc.leftUnit i y
    rw [← hm'] at h2
    have h3 := hc.leftUnit i (G.boundary true i x)
    rw [G.above false true (le_refl i) x] at h3
    have h4 := hc.add _ _ _ _ _ _ _ h1 h2
    have h5 := hc.add i x y (c i ⟨(x, y), hm⟩) _ _ _ ⟨hm, rfl⟩ h3
    rw [add_comm (G.boundary true i x) y] at h4
    obtain ⟨_, e4⟩ := h4
    obtain ⟨_, e5⟩ := h5
    exact eq_sub_of_add_eq (e5.symm.trans e4)
  have fH : ∀ c : Composition H, Strict H c → ∀ i p,
      c i p = p.1.1 + p.1.2 - H.boundary true i p.1.1 := by
    intro c hc i p
    obtain ⟨⟨x, y⟩, hm⟩ := p
    have hm' : H.boundary true i x = H.boundary false i y := hm
    have h1 := hc.rightUnit i x
    have h2 := hc.leftUnit i y
    rw [← hm'] at h2
    have h3 := hc.leftUnit i (H.boundary true i x)
    rw [H.above false true (le_refl i) x] at h3
    have h4 := hc.add _ _ _ _ _ _ _ h1 h2
    have h5 := hc.add i x y (c i ⟨(x, y), hm⟩) _ _ _ ⟨hm, rfl⟩ h3
    rw [add_comm (H.boundary true i x) y] at h4
    obtain ⟨_, e4⟩ := h4
    obtain ⟨_, e5⟩ := h5
    exact eq_sub_of_add_eq (e5.symm.trans e4)
  obtain ⟨c0, hc0⟩ : ∃ c0 : Composition G, ∀ i x y z, Composes G c0 i x y z ↔
      G.boundary true i x = G.boundary false i y ∧ z = x + y - G.boundary true i x :=
    ⟨fun i p => p.1.1 + p.1.2 - G.boundary true i p.1.1, fun _ _ _ _ =>
      ⟨fun ⟨h, e⟩ => ⟨h, e.symm⟩, fun ⟨h, e⟩ => ⟨h, e.symm⟩⟩⟩
  have strict0 : Strict G c0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i x
      rw [hc0]
      exact ⟨G.above true false (le_refl i) x, by rw [G.above true false (le_refl i) x]; abel⟩
    · intro i x
      rw [hc0]
      exact ⟨(G.above false true (le_refl i) x).symm, by abel⟩
    · intro i x y z hz
      rw [hc0] at hz
      obtain ⟨hm, rfl⟩ := hz
      rw [map_sub, map_add, G.above false true (le_refl i) x, ← hm]
      abel
    · intro i x y z hz
      rw [hc0] at hz
      obtain ⟨hm, rfl⟩ := hz
      rw [map_sub, map_add, G.above true true (le_refl i) x]
      abel
    · intro ε i j x y z hij hz
      rw [hc0] at hz ⊢
      obtain ⟨hm, rfl⟩ := hz
      refine ⟨by rw [G.below true ε hij x, G.below false ε hij y]; exact hm, ?_⟩
      rw [map_sub, map_add, G.above ε true hij.le x, G.below true ε hij x]
    · intro i x y z u v h1 h2
      rw [hc0] at h1 h2
      obtain ⟨m1, rfl⟩ := h1
      obtain ⟨m2, rfl⟩ := h2
      rw [map_sub, map_add, G.above false true (le_refl i) y, ← m1, add_sub_cancel_right] at m2
      refine ⟨x + y - G.boundary true i x, (hc0 _ _ _ _).2 ⟨m2, rfl⟩, (hc0 _ _ _ _).2 ⟨?_, ?_⟩⟩
      · rw [map_sub, map_add, G.above true true (le_refl i) x, ← m1]
        abel
      · rw [map_sub, map_add, G.above true true (le_refl i) x]
        abel
    · intro i j x y z w a b d hij h1 h2 h3
      rw [hc0] at h1 h2 h3
      obtain ⟨m1, rfl⟩ := h1
      obtain ⟨m2, rfl⟩ := h2
      obtain ⟨m3, rfl⟩ := h3
      have hxy : G.boundary true i x = G.boundary true i y := by
        rw [← G.below true true hij x, m1, G.below true false hij y]
      have hzw : G.boundary false i z = G.boundary false i w := by
        rw [← G.below false true hij z, m2, G.below false false hij w]
      simp only [map_sub, map_add] at m3
      rw [G.below true true hij x, G.below false true hij z, hxy, hzw, add_sub_cancel_right,
        add_sub_cancel_right] at m3
      have m3' : G.boundary true i x = G.boundary false i z := by
        rw [hxy, hzw]
        exact m3
      refine ⟨x + z - G.boundary true i x, y + w - G.boundary true i y,
        (hc0 _ _ _ _).2 ⟨m3', rfl⟩, (hc0 _ _ _ _).2 ⟨m3, rfl⟩, (hc0 _ _ _ _).2 ⟨?_, ?_⟩⟩
      · simp only [map_sub, map_add]
        rw [G.above true true hij.le x, G.above false true hij.le y, m1, m2, hxy]
      · simp only [map_sub, map_add]
        rw [G.below true true hij x, G.above true true hij.le x, ← hxy]
        abel
    · intro i x y z x' y' z' h1 h2
      rw [hc0] at h1 h2 ⊢
      obtain ⟨m1, rfl⟩ := h1
      obtain ⟨m2, rfl⟩ := h2
      exact ⟨by rw [map_add, map_add, m1, m2], by rw [map_add]; abel⟩
  refine ⟨⟨c0, strict0, fun c hc => ?_⟩, fun c hc => fG c hc, ?_⟩
  · funext i p
    rw [fG c hc, fG c0 strict0]
  · intro c d hc hd f hf i x y z hz
    obtain ⟨hm, rfl⟩ := hz
    have e : G.boundary true i x = G.boundary false i y := hm
    have hm' : H.boundary true i (f x) = H.boundary false i (f y) := by
      rw [← hf, ← hf, e]
    refine ⟨hm', ?_⟩
    rw [fH d hd, fG c hc]
    show f x + f y - H.boundary true i (f x) = f (x + y - G.boundary true i x)
    rw [map_sub, map_add, hf]
