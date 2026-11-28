import OMAStatements.S_arxiv_1910_05120
import Mathlib

-- Problem: main results of arXiv 1910.05120 on the principle of reflection, as formalized.
-- Proof: the cut-elimination main step forces every premise context of a solvable equation to be
-- the conclusion context and any two rules to share their active sets, so a solvable equation is a
-- single non-context-changing rule, and conversely. Seven such connectives are listed at arity 3.

namespace OMA.P_arxiv_1910_05120
open OMA.S_arxiv_1910_05120

theorem rule_ext {n : ℕ} {F G : VisibleRule n} (h1 : F.premises = G.premises)
    (h2 : F.conclCtx = G.conclCtx) : F = G := by
  obtain ⟨p1, c1, _, _, _⟩ := F
  obtain ⟨p2, c2, _, _, _⟩ := G
  dsimp only at h1 h2
  subst h1
  subst h2
  rfl

theorem mem_refl {n : ℕ} (E : Finset (VisibleRule n)) (r : VisibleRule n) :
    r ∈ explicitReflectionRules E ↔ ∃ G ∈ E, ∃ p, ∃ hp : p ∈ G.premises,
      r = explicitReflectionRule p.2 (G.active_nonempty p hp) := by
  unfold explicitReflectionRules
  simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨G, hG, p, hp, rfl⟩
    exact ⟨G, hG, p, hp, rfl⟩
  · rintro ⟨G, hG, p, hp, rfl⟩
    exact ⟨G, hG, p, hp, rfl⟩

theorem lemA {n : ℕ} (E : Finset (VisibleRule n))
    (hms : MainStepCutElim (explicitReflectionRules E) E) :
    ∀ F ∈ E, ∀ G ∈ E, ∀ p ∈ G.premises, ∃ pR ∈ F.premises, pR.2 = p.2 ∧ pR.1 = F.conclCtx := by
  intro F hF G hG p hp
  have hr : explicitReflectionRule p.2 (G.active_nonempty p hp) ∈ explicitReflectionRules E :=
    (mem_refl E _).mpr ⟨G, hG, p, hp, rfl⟩
  obtain ⟨pR, hpR, pL, hpL, h1, h2, -⟩ := hms F hF _ hr
  have hpL' : pL = ({0}, p.2) := Finset.mem_singleton.mp hpL
  exact ⟨pR, hpR, by rw [h1, hpL'], h2⟩

theorem part1 {n : ℕ} (E : Finset (VisibleRule n)) (hc : IsContextChanging E) :
    ¬ IsSolvableDefEq E := by
  rintro ⟨-, -, hms⟩
  obtain ⟨F, hF, p, hp, hne⟩ := hc
  obtain ⟨pR, hpR, h1, h2⟩ := lemA E hms F hF F hF p hp
  apply hne
  rw [← F.active_ctx_det pR hpR p hp h1]
  exact h2

theorem lemB {n : ℕ} (E : Finset (VisibleRule n))
    (hms : MainStepCutElim (explicitReflectionRules E) E) :
    ∀ F ∈ E, ∀ G ∈ E, F.activeSets = G.activeSets := by
  have key : ∀ F ∈ E, ∀ G ∈ E, G.activeSets ⊆ F.activeSets := by
    intro F hF G hG x hx
    unfold VisibleRule.activeSets at hx ⊢
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨pR, hpR, h1, -⟩ := lemA E hms F hF G hG p hp
    exact Finset.mem_image.mpr ⟨pR, hpR, h1⟩
  intro F hF G hG
  exact Finset.Subset.antisymm (key G hG F hF) (key F hF G hG)

theorem lemS {n : ℕ} (F : VisibleRule n) (hnc : ¬ F.IsContextChanging) :
    IsSolvableDefEq ({F} : Finset (VisibleRule n)) := by
  refine ⟨Finset.singleton_nonempty _, ?_, ?_⟩
  · intro F1 h1 F2 h2 _
    rw [Finset.mem_singleton.mp h1, Finset.mem_singleton.mp h2]
  · intro rR hrR rL hrL
    rw [Finset.mem_singleton.mp hrR]
    obtain ⟨G, hG, p, hp, rfl⟩ := (mem_refl _ _).mp hrL
    rw [Finset.mem_singleton.mp hG] at hp
    refine ⟨p, hp, ({0}, p.2), Finset.mem_singleton.mpr rfl, rfl, ?_, rfl⟩
    by_contra hne
    exact hnc ⟨p, hp, hne⟩

theorem lemSingle {n : ℕ} (E : Finset (VisibleRule n)) (hs : IsSolvableDefEq E) :
    ∃ F, ¬ F.IsContextChanging ∧ E = {F} := by
  obtain ⟨F, hF⟩ := hs.1
  refine ⟨F, fun hc => part1 E ⟨F, hF, hc⟩ hs, ?_⟩
  rw [Finset.eq_singleton_iff_unique_mem]
  exact ⟨hF, fun G hG => hs.2.1 G hG F hF (lemB E hs.2.2 G hG F hF)⟩

end OMA.P_arxiv_1910_05120

open OMA.S_arxiv_1910_05120 OMA.P_arxiv_1910_05120 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1910_05120.main := by
  refine ⟨fun n E => part1 E, ?_, ?_, ?_, ?_⟩
  · intro n E hcard hs
    obtain ⟨F, hF, G, hG, hne⟩ := Finset.one_lt_card.mp hcard
    exact hne (hs.2.1 F hF G hG (lemB E hs.2.2 F hF G hG))
  · intro n L R
    constructor
    · rintro (⟨hs, hL⟩ | ⟨hs, hR⟩)
      · obtain ⟨F, hnc, hE⟩ := lemSingle R hs
        exact Or.inl ⟨F, hnc, hE, by rw [hL, hE]⟩
      · obtain ⟨F, hnc, hE⟩ := lemSingle L hs
        exact Or.inr ⟨F, hnc, hE, by rw [hR, hE]⟩
    · rintro (⟨F, hnc, rfl, rfl⟩ | ⟨F, hnc, rfl, rfl⟩)
      · exact Or.inl ⟨lemS F hnc, rfl⟩
      · exact Or.inr ⟨lemS F hnc, rfl⟩
  · intro n L R hirr hL
    constructor
    · rintro ⟨hs, rfl⟩
      refine ⟨hs.2.2, ?_⟩
      obtain ⟨F, hnc, hE⟩ := lemSingle R hs
      have hF : F ∈ R := by rw [hE]; exact Finset.mem_singleton_self _
      refine ⟨F, hF, hnc, fun p hp => ?_⟩
      exact ⟨explicitReflectionRule p.2 (F.active_nonempty p hp),
        (mem_refl R _).mpr ⟨F, hF, p, hp, rfl⟩, rfl⟩
    · rintro ⟨hms, F, hF, hnc, hdoi⟩
      have claim : ∀ G ∈ R, F.activeSets ⊆ G.activeSets := by
        intro G hG x hx
        unfold VisibleRule.activeSets at hx ⊢
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨r, hr, hrp⟩ := hdoi p hp
        obtain ⟨pR, hpR, pL, hpL, h1, -, -⟩ := hms G hG r hr
        rw [hrp] at hpL
        have hpL' : pL = (r.conclCtx, p.2) := Finset.mem_singleton.mp hpL
        exact Finset.mem_image.mpr ⟨pR, hpR, by rw [h1, hpL']⟩
      have hR : R = {F} := by
        rw [Finset.eq_singleton_iff_unique_mem]
        exact ⟨hF, fun G hG => (hirr F hF G hG (claim G hG)).symm⟩
      subst hR
      refine ⟨lemS F hnc, ?_⟩
      ext r
      rw [mem_refl]
      constructor
      · intro hr
        obtain ⟨acts, h, rfl⟩ := hL r hr
        obtain ⟨pR, hpR, pL, hpL, h1, -, -⟩ := hms F hF _ hr
        have hpL' : pL = ({0}, acts) := Finset.mem_singleton.mp hpL
        have hacts : acts = pR.2 := by rw [h1, hpL']
        subst hacts
        exact ⟨F, hF, pR, hpR, rfl⟩
      · rintro ⟨G, hG, p, hp, rfl⟩
        rw [Finset.mem_singleton.mp hG] at hp
        obtain ⟨r', hr', hrp⟩ := hdoi p hp
        obtain ⟨acts, h, rfl⟩ := hL r' hr'
        have h3 : (({0}, acts) : Finset ℕ × Multiset (Fin n)) = ({0}, p.2) :=
          Finset.singleton_injective hrp
        have hacts : acts = p.2 := (Prod.mk.inj h3).2
        subst hacts
        exact hr'
  · have key : ∀ j : ℕ, ∃ F : VisibleRule 3,
        F.premises = {(∅, Multiset.replicate (j + 1) 0)} ∧ F.conclCtx = ∅ := by
      intro j
      refine ⟨⟨{(∅, Multiset.replicate (j + 1) 0)}, ∅, Finset.singleton_nonempty _, ?_, ?_⟩,
        rfl, rfl⟩
      · intro p hp
        rw [Finset.mem_singleton.mp hp]
        simp [Multiset.replicate_succ]
      · intro p₁ hp₁ p₂ hp₂ _
        rw [Finset.mem_singleton.mp hp₁, Finset.mem_singleton.mp hp₂]
    choose Fj hprem hctx using key
    have hinj : Function.Injective (fun j : Fin 7 =>
        ((explicitReflectionRules {Fj j.val}, {Fj j.val}) :
          Finset (VisibleRule 3) × Finset (VisibleRule 3))) := by
      intro i j hij
      have h1 : ({Fj i.val} : Finset (VisibleRule 3)) = {Fj j.val} := (Prod.mk.inj hij).2
      have h2 : Fj i.val = Fj j.val := Finset.singleton_injective h1
      have h3 := congrArg VisibleRule.premises h2
      rw [hprem, hprem] at h3
      have h4 := (Prod.mk.inj (Finset.singleton_injective h3)).2
      have h5 := congrArg Multiset.card h4
      simp only [Multiset.card_replicate] at h5
      exact Fin.ext (by omega)
    refine ⟨Finset.univ.image (fun j : Fin 7 =>
        ((explicitReflectionRules {Fj j.val}, {Fj j.val}) :
          Finset (VisibleRule 3) × Finset (VisibleRule 3))), ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ hinj]
      simp
    · intro p hp
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hp
      refine Or.inl ⟨lemS _ ?_, rfl⟩
      rintro ⟨q, hq, hne⟩
      rw [hprem] at hq
      rw [Finset.mem_singleton.mp hq, hctx] at hne
      exact hne rfl
