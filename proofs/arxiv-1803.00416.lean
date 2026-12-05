import OMAStatements.S_arxiv_1803_00416

-- Problem: Embeddability and quasi-isometric classification of partially commutative groups
-- Upstream: formal-conjectures statements/arxiv-1803.00416.lean:0 (declaration OMA.S_arxiv_1803_00416.main)
-- Credit: @joe-salamy-2 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_arxiv_1803_00416

theorem OMA.solution : type_of% @OMA.S_arxiv_1803_00416.main := by
  intro V W G H φ
  classical
  have key : ∀ {X M : Type} [Group M] (K : SimpleGraph X) (f : X → M) (a b : X),
      K.Adj a b → Commute (f a) (f b) →
      FreeGroup.lift f (FreeGroup.of a * FreeGroup.of b *
        (FreeGroup.of b * FreeGroup.of a)⁻¹) = 1 := by
    intro X M _ K f a b hab hc
    simp only [FreeGroup.lift_apply_of, map_mul, map_inv]
    have hc' : f a * f b = f b * f a := hc
    rw [hc']
    simp
  have hcomm : ∀ {X : Type} (K : SimpleGraph X) {a b : X},
      K.Adj a b → Commute (generator K a) (generator K b) := by
    intro X K a b hab
    have h := PresentedGroup.one_of_mem (rels := relations K)
      (x := FreeGroup.of a * FreeGroup.of b * (FreeGroup.of b * FreeGroup.of a)⁻¹)
      ⟨a, b, hab, rfl⟩
    simp only [PresentedGroup.of, PresentedGroup.mk, map_mul, map_inv] at h
    exact eq_of_mul_inv_eq_one h
  let Φ : ArtinGroup G →* ArtinGroup H :=
    PresentedGroup.toGroup (f := fun v => generator H (φ v))
      (by
        rintro r ⟨u, v, huv, rfl⟩
        exact key G (fun v => generator H (φ v)) u v huv
          (hcomm H ((φ.map_rel_iff).mpr huv)))
  let s : W → ArtinGroup G :=
    fun w => if h : ∃ v, φ v = w then generator G h.choose else 1
  have hs : ∀ v, s (φ v) = generator G v := by
    intro v
    have h : ∃ u, φ u = φ v := ⟨v, rfl⟩
    have hch : h.choose = v := φ.inj' h.choose_spec
    simp only [s, dif_pos h, hch]
  let Ψ : ArtinGroup H →* ArtinGroup G :=
    PresentedGroup.toGroup (f := s)
      (by
        rintro r ⟨a, b, hab, rfl⟩
        refine key H s a b hab ?_
        by_cases ha : ∃ v, φ v = a
        · obtain ⟨u, rfl⟩ := ha
          by_cases hb : ∃ v, φ v = b
          · obtain ⟨v, rfl⟩ := hb
            rw [hs u, hs v]
            exact hcomm G ((φ.map_rel_iff).mp hab)
          · rw [hs u, show s b = 1 from by simp only [s, dif_neg hb]]
            simp
        · rw [show s a = 1 from by simp only [s, dif_neg ha]]
          simp)
  have hΦ : ∀ v, Φ (PresentedGroup.of v) = generator H (φ v) := by
    intro v
    dsimp only [Φ]
    exact PresentedGroup.toGroup.of _
  have hΦ' : ∀ v, Φ (generator G v) = generator H (φ v) := fun v => hΦ v
  have hΨ : ∀ w, Ψ (PresentedGroup.of w) = s w := by
    intro w
    dsimp only [Ψ]
    exact PresentedGroup.toGroup.of _
  have hret : Ψ.comp Φ = MonoidHom.id (ArtinGroup G) := by
    apply PresentedGroup.ext
    intro v
    show Ψ (Φ (PresentedGroup.of v)) = PresentedGroup.of v
    rw [hΦ v]
    change Ψ (PresentedGroup.of (φ v)) = PresentedGroup.of v
    rw [hΨ (φ v)]
    exact hs v
  have hinj : Function.Injective Φ := by
    intro x y hxy
    have h2 : (Ψ.comp Φ) x = (Ψ.comp Φ) y := congrArg Ψ hxy
    rw [hret] at h2
    simpa using h2
  let vmap : ExtensionVertex G → ExtensionVertex H := fun a =>
    ⟨Φ a.1, by
      obtain ⟨v, g, h⟩ := a.2
      rw [h]
      exact ⟨φ v, Φ g, by
        simp only [map_mul, map_inv]
        rw [hΦ' v]⟩⟩
  have hvmap : Function.Injective vmap := by
    intro a b hab
    exact Subtype.ext (hinj (congrArg Subtype.val hab))
  refine ⟨⟨⟨vmap, hvmap⟩, ?_⟩⟩
  intro a b
  show (vmap a ≠ vmap b ∧ Commute (Φ a.1) (Φ b.1)) ↔ (a ≠ b ∧ Commute a.1 b.1)
  have hne : (vmap a ≠ vmap b) ↔ (a ≠ b) :=
    ⟨fun h hab => h (congrArg vmap hab), fun h hab => h (hvmap hab)⟩
  have hcm : Commute (Φ a.1) (Φ b.1) ↔ Commute a.1 b.1 := by
    constructor
    · intro h
      have h2 : Ψ (Φ a.1) * Ψ (Φ b.1) = Ψ (Φ b.1) * Ψ (Φ a.1) := by
        have hh : Φ a.1 * Φ b.1 = Φ b.1 * Φ a.1 := h
        simpa only [map_mul] using congrArg Ψ hh
      have h3 : ∀ x : ArtinGroup G, (Ψ.comp Φ) x = x := fun x => by rw [hret]; rfl
      have e : (Ψ.comp Φ) a.1 * (Ψ.comp Φ) b.1 = (Ψ.comp Φ) b.1 * (Ψ.comp Φ) a.1 := h2
      have h4 : a.1 * b.1 = b.1 * a.1 := by simpa [h3] using e
      exact h4
    · intro h
      show Φ a.1 * Φ b.1 = Φ b.1 * Φ a.1
      have h' : a.1 * b.1 = b.1 * a.1 := h
      rw [← map_mul, h', map_mul]
  exact and_congr hne hcm
